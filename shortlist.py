"""Compile a small modular support list into an approximate identity.

This reference implementation enumerates full tables and coefficient
residues. It is a proof check for small alphabets. The mathematical bound
charges only the number of separated products in each bank.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product


@dataclass(frozen=True)
class Plan:
    shifts: tuple
    coeffs: tuple
    size: int
    hashes: tuple


@dataclass(frozen=True)
class Term:
    signs: tuple
    left: dict
    right: dict


def labels(d, k):
    if min(d, k) < 1:
        raise ValueError("positive alphabet and field count required")
    return tuple(product(range(d), repeat=k))


def translate(x, t, d):
    return tuple((u+v) % d for u, v in zip(x, t))


def choose(x, y, signs):
    return tuple(u if s == 1 else v for u, v, s in zip(x, y, signs))


def split_hash(x, signs, hashes, size):
    return sum(s*row[i] for i, s, row in zip(x, signs, hashes)) % size


def table(d, k, terms):
    """Integer scores in grid units, before the modular readout."""
    points = labels(d, k)
    if any(len(t.signs) != k or set(t.signs)-{-1, 1} for t in terms):
        raise ValueError("invalid signs")
    result = {}
    for x, y in product(points, repeat=2):
        score = Q(0)
        for t in terms:
            a = choose(x, y, t.signs)
            b = choose(y, x, t.signs)
            score += Q(t.left.get(a, 0))*Q(t.right.get(b, 0))
        if score.denominator != 1:
            raise ValueError("the total score must be integral in grid units")
        result[x, y] = int(score)
    return result


def expand(d, k, terms, plan):
    """Produce actual local factors including all zero channels."""
    points = labels(d, k)
    out = []
    for term in terms:
        keys = {x: split_hash(x, term.signs, plan.hashes, plan.size)
                for x in points}
        for t, c in zip(plan.shifts, plan.coeffs):
            for j in range(plan.size):
                l, r = {}, {}
                for x in points:
                    if keys[x] == j:
                        z = translate(x, t, d)
                        l[x] = c*term.left.get(z, 0)
                        r[x] = term.right.get(z, 0)
                out.append(Term(term.signs, l, r))
    return out


def shifted_score(raw, d, x, y, shifts, coeffs):
    return sum(c*raw[translate(x, t, d), translate(y, t, d)]
               for t, c in zip(shifts, coeffs))


def gate(d, k, wrong, size):
    """Settle each off-diagonal pair at its last differing table cell."""
    groups = {(i, j): [] for i in range(k) for j in range(d)}
    for x, y in wrong:
        i = max(j for j in range(k) if x[j] != y[j])
        groups[i, max(x[i], y[i])].append((x, y))
    hashes = [[0]*d for _ in range(k)]
    signs = (1,)*k
    for (i, j), pairs in groups.items():
        blocked = {}
        for x, y in pairs:
            key_x = split_hash(x, signs, hashes, size)
            key_y = split_hash(y, signs, hashes, size)
            # All later cells cancel. Exactly one residue is bad here.
            bad = ((key_y-key_x) if x[i] == j else (key_x-key_y)) % size
            blocked[bad] = blocked.get(bad, 0)+1
        hashes[i][j] = min(range(min(size, len(blocked)+1)),
                           key=lambda h: blocked.get(h, 0))
    return tuple(map(tuple, hashes))


def stats(raw, points, bits):
    if bits < 1:
        raise ValueError("at least one bit required")
    mod = 1 << bits
    hits = {x for x in points if raw[x, x] % mod}
    false = sum(bool(raw[x, y] % mod) for x, y in product(points, repeat=2) if x != y)
    return hits, false


def compile_list(raw, d, k, bits):
    points = labels(d, k)
    hits, _ = stats(raw, points, bits)
    if not hits:
        raise ValueError("positive recall required")
    mod, unit, n = 1 << bits, 1 << (bits-1), len(points)

    # Step 1. Every shift acts on both ends of each field.
    images = {t: {x for x in points if translate(x, t, d) in hits}
              for t in points}
    shifts, covered = [], set()
    while 2*len(covered) < n:
        t = max(points, key=lambda z: len(images[z]-covered))
        shifts.append(t)
        covered.update(images[t])

    # Step 2. Group diagonal entries by their last nonzero coefficient.
    rows = {x: [raw[translate(x, t, d), translate(x, t, d)] % mod
                for t in shifts] for x in covered}
    groups = [[] for _ in shifts]
    for row in rows.values():
        groups[max(i for i, a in enumerate(row) if a)].append(row)
    coeffs = []
    for i, group in enumerate(groups):
        terms = [(sum(c*a for c, a in zip(coeffs, row)), row[i]) for row in group]

        def cost(v):
            return sum(((z+v*a) % mod - unit)**2 for z, a in terms)

        coeffs.append(min(range(mod), key=cost))
    shifts, coeffs = tuple(shifts), tuple(coeffs)

    # Step 3. Use the actual number of remaining wrong entries.
    wrong = [(x, y) for x, y in product(points, repeat=2)
             if x != y and shifted_score(raw, d, x, y, shifts, coeffs) % mod]
    size = 32*len(wrong)//n+1
    hashes = gate(d, k, wrong, size)
    return Plan(shifts, coeffs, size, hashes)


def apply_plan(raw, d, k, plan):
    points = labels(d, k)
    keys = {x: split_hash(x, (1,)*k, plan.hashes, plan.size) for x in points}
    return {(x, y): (shifted_score(raw, d, x, y, plan.shifts, plan.coeffs)
                     if keys[x] == keys[y] else 0)
            for x, y in product(points, repeat=2)}


def relative_square(raw, bits):
    unit = 1 << (bits-1)
    n = sum(x == y for x, y in raw)
    total = sum((z % (2*unit) - unit*(x == y))**2 for (x, y), z in raw.items())
    return Q(total, n*unit**2)


def verify(raw, d, k, bits, plan):
    points = labels(d, k)
    hits, false = stats(raw, points, bits)
    n, m = len(points), len(hits)
    if (not m or plan.size < 1 or len(plan.coeffs) != len(plan.shifts) or
            not all(t in points for t in plan.shifts) or
            not all(isinstance(c, int) and 0 <= c < 1 << bits for c in plan.coeffs) or
            len(plan.hashes) != k or any(len(row) != d for row in plan.hashes) or
            not all(isinstance(c, int) and 0 <= c < plan.size
                    for row in plan.hashes for c in row)):
        return False
    return (len(plan.shifts)*plan.size*m*m <= 128*n*(m+false) and
            relative_square(apply_plan(raw, d, k, plan), bits) <= Q(7, 8))


def example():
    x, y, z, w = (0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 1)
    # The first two fractions cancel only after summing the banks.
    return [Term((1, 1, -1), {x: Q(3, 2)}, {x: 1}),
            Term((1, -1, 1), {x: Q(5, 2)}, {x: 1}),
            Term((1, -1, -1), {y: 2}, {y: 1}),
            Term((1, -1, 1), {z: -1}, {w: 1})]


if __name__ == "__main__":
    terms = example()
    raw = table(2, 3, terms)
    plan = compile_list(raw, 2, 3, 3)
    compiled = expand(2, 3, terms, plan)
    out = table(2, 3, compiled)
    if not verify(raw, 2, 3, 3, plan) or out != apply_plan(raw, 2, 3, plan):
        raise ArithmeticError("compiled table mismatch")
    print(plan)
    print("product counts:", len(terms), len(compiled))
    print("squared relative errors:", relative_square(raw, 3), relative_square(out, 3))
    print("verified raw scores:", len(out))

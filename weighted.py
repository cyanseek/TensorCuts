"""Exact arithmetic for the weighted and one-bit retrieval reductions.

The input maps (query, address) pairs to a decoded score. All coefficients
in the compiled plan are integral. The same plan can be run on raw scores.
Only tiny complete tables are intended here.
"""

from dataclasses import dataclass
from fractions import Fraction as Q

from shortlist import Term, labels, split_hash, table, translate


@dataclass(frozen=True)
class Copy:
    shift: tuple
    sign: tuple
    coefficient: int


@dataclass(frozen=True)
class Weighted:
    size: int
    hashes: tuple
    copies: tuple


def measurements(u):
    trace = sum(Q(v) for (x, y), v in u.items() if x == y)
    diag = sum(Q(v)**2 for (x, y), v in u.items() if x == y)
    off = sum(Q(v)**2 for (x, y), v in u.items() if x != y)
    return Q(trace), Q(diag), Q(off)


def loss(u):
    n = sum(x == y for x, y in u)
    return sum((Q(v)-(x == y))**2 for (x, y), v in u.items())/n


def weighted_gate(d, k, cost, size):
    """Minimize the settled collision weight, one hash cell at a time."""
    groups = {(i, j): [] for i in range(k) for j in range(d)}
    for (x, y), w in cost.items():
        if x != y and w:
            i = max(j for j in range(k) if x[j] != y[j])
            groups[i, max(x[i], y[i])].append((x, y, w))
    h = [[0]*d for _ in range(k)]
    for (i, j), group in groups.items():
        bad = {}
        for x, y, w in group:
            a = split_hash(x, (1,)*k, h, size)
            b = split_hash(y, (1,)*k, h, size)
            z = ((b-a) if x[i] == j else (a-b)) % size
            bad[z] = bad.get(z, 0)+w
        h[i][j] = min(range(min(size, len(bad)+1)), key=lambda z: bad.get(z, 0))
    return tuple(map(tuple, h))


def signs(d, k, cost):
    """Make the signed, off-diagonal cross term nonpositive."""
    groups = {(i, j): [] for i in range(k) for j in range(d)}
    for (x, y), w in cost.items():
        if x != y and w:
            i = max(j for j in range(k) if x[j] != y[j])
            groups[i, max(x[i], y[i])].append((x, y, w))
    f = [[0]*d for _ in range(k)]
    for (i, j), group in groups.items():
        cross = sum(w*(-1)**(split_hash(x, (1,)*k, f, 2)+split_hash(y, (1,)*k, f, 2))
                    for x, y, w in group)
        f[i][j] = int(cross > 0)
    return tuple(map(tuple, f))


def filtered(u, h, size):
    return {(x, y): (v if split_hash(x, (1,)*len(x), h, size) ==
                     split_hash(y, (1,)*len(y), h, size) else 0)
            for (x, y), v in u.items()}


def shifted(u, shift, d):
    return {(x, y): u[translate(x, shift, d), translate(y, shift, d)]
            for x, y in u}


def add_copy(total, moved, f, coefficient):
    for (x, y), v in moved.items():
        b = split_hash(x, (1,)*len(x), f, 2)+split_hash(y, (1,)*len(y), f, 2)
        total[x, y] += coefficient * (-1)**b * v


def apply(u, d, plan):
    total = dict.fromkeys(u, Q(0))
    kept = filtered(u, plan.hashes, plan.size)
    for copy in plan.copies:
        add_copy(total, shifted(kept, copy.shift, d), copy.sign, copy.coefficient)
    return total


def build(u, d, k):
    w = labels(d, k)
    n = len(w)
    a, b, v = measurements(u)
    if not 0 < b <= a:
        raise ValueError("require positive trace at least the diagonal energy")
    c = a//b
    r = n//(2*c*a)+1
    size = (4*v)//b+1
    h = weighted_gate(d, k, {p: Q(x)**2 for p, x in u.items()}, size)
    kept = filtered(u, h, size)
    if size*measurements(kept)[2] > v:
        raise ArithmeticError("weighted collision failure")
    total = dict.fromkeys(u, Q(0))
    copies = []
    for _ in range(r):
        def diagonal_cross(t):
            return sum(total[x, x]*kept[translate(x, t, d), translate(x, t, d)]
                       for x in w)

        t = min(w, key=diagonal_cross)
        z = shifted(kept, t, d)
        f = signs(d, k, {p: total[p]*z[p] for p in total})
        add_copy(total, z, f, c)
        copies.append(Copy(t, f, c))
    plan = Weighted(size, h, tuple(copies))
    if not verify(u, d, k, plan):
        raise ArithmeticError("the weighted reduction failed")
    return plan


def verify(u, d, k, plan):
    a, b, v = measurements(u)
    w = labels(d, k)
    if not 0 < b <= a or not isinstance(plan.size, int) or plan.size < 1:
        return False

    def valid(h, size):
        return (len(h) == k and all(len(row) == d for row in h) and
                all(isinstance(x, int) and 0 <= x < size for row in h for x in row))

    if not valid(plan.hashes, plan.size):
        return False
    if any(copy.shift not in w or not isinstance(copy.coefficient, int) or
           not valid(copy.sign, 2) for copy in plan.copies):
        return False
    return (len(plan.copies)*plan.size*a*a <= 12*len(w)*(b+v) and
            loss(apply(u, d, plan)) <= Q(7, 8))


def expand(d, k, terms, plan):
    """Compile the actual factors. Hash after shifting, sign before shifting."""
    w = labels(d, k)
    out = []
    for term in terms:
        s = term.signs
        for copy in plan.copies:
            shift = {x: translate(x, copy.shift, d) for x in w}
            key = {x: split_hash(shift[x], s, plan.hashes, plan.size) for x in w}
            sg = {x: (-1)**split_hash(x, s, copy.sign, 2) for x in w}
            for j in range(plan.size):
                l = {x: copy.coefficient*sg[x]*term.left.get(shift[x], 0)
                     for x in w if key[x] == j}
                r = {x: sg[x]*term.right.get(shift[x], 0)
                     for x in w if key[x] == j}
                out.append(Term(s, l, r))
    return out


def example():
    # Three fields, one integer bit, three fractional bits. Each decoded
    # row is a probability distribution. Raw scores contain extra wraps.
    from shortlist import choose

    w = labels(2, 3)
    splits = ((1, 1, -1), (1, -1, 1), (1, -1, -1))
    terms = []
    for i, x in enumerate(w):
        correct = 5 if i < 2 else 0
        count, extra = divmod(8-correct, 7)
        for t in range(8):
            y = w[(i+t) % len(w)]
            score = correct if t == 0 else count+int(t <= extra)
            numerator = score+16*((i+t) % 3-1)
            s = splits[(i+2*t) % 3]
            if numerator:
                terms.append(Term(s, {choose(x, y, s): numerator}, {choose(y, x, s): 1}))
    raw = table(2, 3, terms)
    u = {p: Q(z % 16, 8) for p, z in raw.items()}
    return terms, raw, u


if __name__ == "__main__":
    terms, raw, u = example()
    plan = build(u, 2, 3)
    compiled = expand(2, 3, terms, plan)
    out = table(2, 3, compiled)
    v = apply(u, 2, plan)
    if out != apply(raw, 2, plan) or any((z-8*v[p]) % 16 for p, z in out.items()):
        raise ArithmeticError("factorization or modular correction changed")
    print("trace, diagonal energy, off-diagonal energy:", *measurements(u))
    print("copies, checksum values:", len(plan.copies), plan.size)
    print("product counts:", len(terms), len(compiled))
    print("relative squared errors:", loss(u), loss(v))
    print("verified raw scores and wraps:", len(out))

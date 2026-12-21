"""Finite amplification of squared-error gain for any dyadic word length.

For one integer bit the reference search enumerates a small coefficient
cube. The existence proof controls width, not compilation time.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product

from shortlist import labels, table, translate
from weighted import (Copy, Weighted, apply, build as build_weighted,
                      expand, filtered, loss, measurements, shifted, weighted_gate)


@dataclass(frozen=True)
class Certificate:
    plan: Weighted
    fractional: int
    integer: int
    scale: int
    readout: dict


def centered(u):
    return {p: (Q(z)+1) % 2-1 for p, z in u.items()}


def decode(u):
    return {(x, y): (z % 2 if x == y else z) for (x, y), z in u.items()}


def diagonal_mass(u):
    return sum(abs(Q(z)) for (x, y), z in u.items() if x == y)


def band(u, c):
    return {x for (x, y), z in u.items() if x == y and Q(1, 2) <= abs(c*z) <= 1}


def choose_band(u, b):
    choices = [(1 << j, band(u, 1 << j)) for j in range(b+1)]
    c, hits = max(choices, key=lambda t: Q(len(t[1]), t[0]))
    if not hits or c*diagonal_mass(u) > (b+1)*len(hits):
        raise ArithmeticError("bad scale")
    return c, hits


def shifts_for(hits, d, k):
    w = labels(d, k)
    covered = set()
    shifts = []
    images = {t: {x for x in w if translate(x, t, d) in hits} for t in w}
    while 2*len(covered) < len(w):
        t = max(w, key=lambda z: len(images[z] - covered))
        shifts.append(t)
        covered.update(images[t])
    return tuple(shifts)


def one_bit(u, d, k, b):
    u = centered(u)
    n = d**k
    c, hits = choose_band(u, b)
    shifts = shifts_for(hits, d, k)
    size = (16 * len(shifts) * c*c * measurements(u)[2])//n + 1
    h = weighted_gate(d, k, {p: z*z for p, z in u.items()}, size)
    kept = filtered(u, h, size)
    modules = [shifted(kept, t, d) for t in shifts]
    sign = ((0,)*d,)*k
    # Equal copies of 0 in the probabilistic proof count only once here.
    best = None
    for a in product((0, 1, -1), repeat=len(shifts)):
        v = decode({p: c*sum(z*f[p] for z, f in zip(a, modules)) for p in u})
        err = loss(v)
        if best is None or err < best[0]:
            best = (err, a, v)
        if err == 0:
            break
    err, a, v = best
    copies = tuple(Copy(t, sign, z*c) for t, z in zip(shifts, a))
    return Certificate(Weighted(size, h, copies), b, 1, c, v)


def compile_gain(u, d, k, b, q):
    w = labels(d, k)
    if b < 0 or q < 1 or set(u) != set(product(w, repeat=2)):
        raise ValueError("invalid precision or shape")
    if any((Q(v)*2**b).denominator != 1 for v in u.values()):
        raise ValueError("off-grid input")
    if loss(u) >= 1:
        raise ValueError("positive gain required")
    if q == 1:
        result = one_bit(u, d, k, b)
    else:
        half = {p: Q(z)/2 for p, z in u.items()}
        p = build_weighted(half, d, k)
        result = Certificate(p, b+1, q-1, 1, apply(half, d, p))
    if not verify(u, d, k, b, q, result):
        raise ArithmeticError("reduction rejected")
    return result


def verify(u, d, k, b, q, result):
    w = labels(d, k)
    n = len(w)
    p = result.plan
    if b < 0 or q < 1 or set(u) != set(product(w, repeat=2)) or set(result.readout) != set(u):
        return False
    if any((Q(z)*2**b).denominator != 1 for z in u.values()):
        return False
    if not isinstance(p.size, int) or p.size < 1:
        return False

    def valid(h, size):
        return (len(h) == k and all(len(row) == d for row in h) and
                all(isinstance(v, int) and 0 <= v < size for row in h for v in row))

    if not valid(p.hashes, p.size) or any(
            t.shift not in w or not isinstance(t.coefficient, int) or
            not valid(t.sign, 2) for t in p.copies):
        return False
    new_bits = (b, 1) if q == 1 else (b+1, q-1)
    if (result.fractional, result.integer) != new_bits:
        return False
    multiplier = p.size*len(p.copies)
    gain = 1-loss(u)
    if q == 1:
        c = result.scale
        if not isinstance(c, int) or c <= 0 or c & (c-1) or c > 2**b:
            return False
        v = centered(u)
        mass = diagonal_mass(v)
        if c*mass > (b+1)*len(band(v, c)):
            return False
        energy = sum(s*s for s in v.values())
        if multiplier*mass**2 > 64*(b+1)**2*n*energy:
            return False
        cap, threshold = 64*(b+1)**2, Q(15, 16)
    else:
        cap, threshold = 12, Q(7, 8)
    if not (0 < gain and multiplier*gain <= cap and loss(result.readout) <= threshold):
        return False
    direct = apply(u, d, p)
    for e, z in direct.items():
        raw = Q(z) / (1 if q == 1 else 2)
        y = Q(result.readout[e])
        if (y-raw) % (1 << new_bits[1]) or (y*(1 << new_bits[0])).denominator != 1:
            return False
    return True


def example():
    # The two tiny diagonal residues have opposite signs. They cancel
    # in the centered trace. The original readout chooses positive aliases.
    from shortlist import Term, choose

    w = labels(2, 3)
    nums = (1, -1, 0, 0, 0, 0, 0, 0)
    splits = ((1, 1, -1), (1, -1, 1), (1, -1, -1))
    terms = []
    for i, x in enumerate(w):
        for j, y in enumerate(w):
            score = nums[i] if i == j else int((i+1) % 8 == j)
            if score or i == 4 == j:
                s = splits[(i+2*j+i*j) % 3]
                z = score + 32*((i+j) % 3-1)
                if i == 4 == j:
                    z = 32
                terms.append(Term(s, {choose(x, y, s): z}, {choose(y, x, s): 1}))
    raw = table(2, 3, terms)
    u = {p: Q(z % 32, 16) for p, z in raw.items()}
    return terms, raw, u


if __name__ == "__main__":
    terms, raw, u = example()
    cert = compile_gain(u, 2, 3, 4, 1)
    compiled = expand(2, 3, terms, cert.plan)
    out = table(2, 3, compiled)
    if out != apply(raw, 2, cert.plan) or any(
            (out[p]-16*y) % 32 for p, y in cert.readout.items()):
        raise ArithmeticError("raw expansion or wrap mismatch")
    print("centered trace, absolute diagonal sum:",
          measurements(centered(u))[0], diagonal_mass(centered(u)))
    print("scale, copies, checksum size:", cert.scale, len(cert.plan.copies), cert.plan.size)
    print("product counts:", len(terms), len(compiled))
    print("relative squared errors:", loss(u), loss(cert.readout))
    print("checked grid and congruence on", len(out), "entries")

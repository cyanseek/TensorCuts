"""Exact certificates for scalar descent in two-cut score tables.

Each entry is a tuple of rational coordinates in one independent basis
whose first element is 1. All relations and readouts use exact arithmetic.
"""

from fractions import Fraction as F
from itertools import product
from math import lcm
from typing import NamedTuple

from bankbits import rank
from fold import entry, exterior


class Half(NamedTuple):
    constant: int
    coefficients: dict


class Projection(NamedTuple):
    weights: tuple

    def apply(self, x):
        if len(x) != len(self.weights):
            raise ValueError("wrong coordinate count")
        return sum(a*b for a, b in zip(x, self.weights))


def _input(rows, h, n):
    if h < 0 or n < 1 or not rows or not rows[0]:
        raise ValueError("need nonempty vectors, h >= 0 and n >= 1")
    if any(len(x) != len(rows[0]) for x in rows):
        raise ValueError("inconsistent coordinates")
    return [[(1 << h)*F(z) for z in x] for x in rows]


def verify(rows, h, n, certificate):
    """Check either outcome without replaying elimination."""
    a = _input(rows, h, n)
    width = len(a[0])
    if isinstance(certificate, Half):
        u, cs = certificate
        if not isinstance(u, int) or len(cs) > width:
            return False
        if any(not isinstance(i, int) or i < 0 or i >= len(a)
               or not isinstance(c, int) or c == 0 for i, c in cs.items()):
            return False
        values = [sum(c*a[i][j] for i, c in cs.items()) for j in range(width)]
        return values[0] + u == F(1, 2) and not any(values[1:])
    if isinstance(certificate, Projection):
        w = certificate.weights
        if len(w) != width or not all(isinstance(x, (F, int)) for x in w):
            return False
        return ((w[0]-1) % (1 << n) == 0 and
                all(certificate.apply(x).denominator == 1 for x in a))
    return False


def _order(x):
    # Exponent of 2 in a nonzero rational number.
    a, b = x.numerator, x.denominator
    return (a & -a).bit_length() - (b & -b).bit_length()


def _subtract(row, pivot, scale):
    values, coeffs = row
    p, history = pivot
    for i, x in history.items():
        coeffs[i] = coeffs.get(i, 0) - scale*x
        if not coeffs[i]:
            del coeffs[i]
    return [x - scale*y for x, y in zip(values, p)], coeffs


def certificate(rows, h, n):
    """Clear 2**h times each vector while fixing 1 modulo 2**n, or expose 1/2."""
    a = _input(rows, h, n)
    active = [(x, {i: F(1)}) for i, x in enumerate(a)]
    pivots = []
    for j in range(1, len(a[0])):
        candidates = [i for i, (x, _) in enumerate(active) if x[j]]
        if not candidates:
            continue
        k = min(candidates, key=lambda i: _order(active[i][0][j]))
        pivot = active.pop(k)
        p = pivot[0]
        pivots.append((j, p))
        for i, row in enumerate(active):
            if row[0][j]:
                active[i] = _subtract(row, pivot, row[0][j]/p[j])
    # All multipliers used for elimination have odd denominator.
    for x, history in active:
        r = x[0]
        if r.denominator % 2 == 0:
            d = lcm(*(z.denominator for z in history.values()))
            factor = d * (r.denominator // 2)
            coeffs = {i: int(c*factor) for i, c in history.items()}
            out = Half((1 - d*r.numerator)//2, coeffs)
            if not verify(rows, h, n, out):
                raise ArithmeticError("invalid half witness")
            return out
    # Kill the pivots. Every original row then has odd denominator.
    weights = [F(1)] + [F(0)]*(len(a[0]) - 1)
    for j, p in reversed(pivots):
        weights[j] = -sum(x*y for x, y in zip(weights, p))/p[j]
    f = Projection(tuple(weights))
    d = lcm(*(f.apply(x).denominator for x in a))
    multiple = d*pow(d, -1, 1 << n)
    out = Projection(tuple(multiple*x for x in weights))
    if not verify(rows, h, n, out):
        raise ArithmeticError("invalid projection")
    return out


def cover(edges):
    """Return a matching and an equally large row/column cover."""
    edges = set(edges)
    graph = {}
    for x, y in sorted(edges):
        graph.setdefault(x, []).append(y)
    mate = {}

    def augment(x, seen):
        for y in graph[x]:
            if y not in seen:
                seen.add(y)
                if y not in mate or augment(mate[y], seen):
                    mate[y] = x
                    return True
        return False

    for x in graph:
        augment(x, set())
    reachable = set(graph) - set(mate.values())
    todo = list(reachable)
    right = set()
    while todo:
        x = todo.pop()
        for y in graph[x]:
            if y not in right:
                right.add(y)
                if mate[y] not in reachable:
                    reachable.add(mate[y])
                    todo.append(mate[y])
    left = set(graph) - reachable
    pairs = {(x, y) for y, x in mate.items()}
    if (not pairs <= edges or len(set(mate.values())) != len(pairs)
            or any(i not in left and j not in right for i, j in edges)
            or len(left)+len(right) != len(pairs)):
        raise ArithmeticError("invalid cover")
    return pairs, left, right


def _quadratic_rank(v, size):
    """Rank over Q(sqrt(2)) via restriction of scalars to Q."""
    a = [[v[i, j][0] for j in range(size)] for i in range(size)]
    b = [[v[i, j][1] for j in range(size)] for i in range(size)]
    block = [x + [2*c for c in y] for x, y in zip(a, b)]
    block.extend(y + x for x, y in zip(a, b))
    r = rank(block)
    if r % 2:
        raise ArithmeticError("odd rational rank after scalar restriction")
    return r // 2


def demo():
    d, h, b, q = 4, 3, 3, 2
    m = 1 << q
    up, down = exterior(d, 2)
    a, bank2, repair, swapped = {}, {}, {}, {}
    perm = {}
    for i, j, k, l in product(range(d), repeat=4):
        x, y = (d*i+j, d*k+l), (d*i+l, d*k+j)
        perm[x] = y
        noise = F(i+1, 2**160) + F(1, 2*i+3)
        extra = (1 + int(k == l)) if (i, j) == (0, 0) else 0
        repair[x] = swapped[y] = (F(extra, 2**100), extra)
        a[x] = (entry(up, (i, j), (k, l)) + F(1, 8) + m*(i-k)
                + noise + repair[x][0], i+1+extra)
        bank2[y] = (entry(down, (i, l), (k, j)) - noise - repair[x][0],
                    -(i+1+extra))
        if (a[x][1]+bank2[y][1] or a[x][0]+bank2[y][0] !=
                int(i == k and j == l) + F(1, 8) + m*(i-k)):
            raise ArithmeticError("unexpected total")
    support = {x for x in a if any(repair[x])}
    covers = tuple(len(cover(edges)[0])
                   for edges in (support, {perm[x] for x in support}))
    half = certificate(list(a.values()), h, q+b)
    if not isinstance(half, Half):
        raise ArithmeticError("expected a relation before transfer")
    shifted = {x: tuple(u-v for u, v in zip(a[x], repair[x])) for x in a}
    other = {y: tuple(u+v for u, v in zip(bank2[y], swapped[y])) for y in bank2}
    f = certificate(list(shifted.values()), h, q+b)
    if not isinstance(f, Projection):
        raise ArithmeticError("expected a projection after transfer")
    first = {x: f.apply(shifted[x]) for x in shifted}
    second = {y: f.apply(other[y]) for y in other}
    changed, max_den = 0, 0
    for x, y in perm.items():
        raw = a[x][0] + bank2[y][0]
        new = first[x] + second[y]
        if raw % m != new % m:
            raise ArithmeticError("a readout changed")
        changed += int(raw != new)
        for value in first[x], second[y]:
            if ((1 << h)*value).denominator != 1:
                raise ArithmeticError("not on the requested grid")
            max_den = max(max_den, value.denominator)
    size = d*d
    before = tuple(_quadratic_rank(v, size) for v in (a, bank2))
    repairs = tuple(_quadratic_rank(v, size) for v in (repair, swapped))
    after = tuple(rank([[v[i, j] for j in range(size)] for i in range(size)])
                  for v in (first, second))
    if any(r > c or z > 2*(w+r)
           for w, r, c, z in zip(before, repairs, covers, after)):
        raise ArithmeticError("rank check failed")
    return dict(entries=len(a), grid_bits=h, half_sites=len(half.coefficients),
                exceptions=len(support), covers=covers, original_ranks=before,
                repair_ranks=repairs, projected_ranks=after,
                image_of_one=f.weights[0], max_denominator=max_den,
                changed_raw=changed, preserved_readouts=len(perm))


if __name__ == "__main__":
    for key, value in demo().items():
        print(key, value)

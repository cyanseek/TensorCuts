"""Fold same-cut products into a fixed-point modular register.

This example uses a *finite*, sparse exterior-algebra identity.  It does
not generate the asymptotically optimal integral crossing decomposition.
"""

from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations, islice, product
from typing import NamedTuple


class Layout(NamedTuple):
    q: int
    stride: int
    length: int

    @property
    def modulus(self):
        return 1 << self.q

    @property
    def radix(self):
        return 1 << self.stride

    @property
    def scale(self):
        return self.radix ** (self.length - 1)

    def bound(self, terms):
        return Fraction(terms * (self.modulus - 1) ** 2, self.radix - 1)

    def pack(self, values, reverse=False):
        """Pad on the right before reversing. Reduce each factor first."""
        if self.q < 1 or self.stride < self.q or not 1 <= self.length:
            raise ValueError("require 1 <= q <= stride and positive length")
        if len(values) > self.length:
            raise ValueError("too many digits")
        return sum((x % self.modulus) << (self.stride * (
            self.length - 1 - t if reverse else t)) for t, x in enumerate(values))

    def read(self, numerator):
        return Fraction(numerator % (self.modulus * self.scale), self.scale)


def layout(d, q, widths, caps):
    if d < 2 or q < 1 or not widths or len(widths) != len(caps):
        raise ValueError("invalid dimensions")
    if min(widths) < 0 or min(caps) <= 0:
        raise ValueError("invalid width or cap")
    size = max(1, max((r + c - 1) // c for r, c in zip(widths, caps)))
    budget = d**3 * sum(widths) * ((1 << q) - 1)**2
    return Layout(q, max(q, budget.bit_length()), size)


def exterior(d, weight=2):
    """Return signed sparse rows of the up and down incidence matrices.

    Rows of up are used at (i,j),(k,l). Rows of down at (i,l),(k,j).
    Column relabeling is shared by the two copies of each matrix.
    """
    if d < 2 or not 1 <= weight < d:
        raise ValueError("require 1 <= weight < d")
    labels = list(islice(combinations(range(d), weight), d))
    up, down = {}, {}
    for i, j in product(range(d), repeat=2):
        state = set(labels[j])
        sign = (-1) ** sum(t < i for t in state)
        rows = down if i in state else up
        rows[i, j] = (tuple(sorted(state ^ {i})), sign)
    return up, down


def entry(rows, x, y):
    if x not in rows or y not in rows:
        return 0
    a, u = rows[x]
    b, v = rows[y]
    return u * v if a == b else 0


def columns(rows):
    return sorted({c for c, _ in rows.values()})


def compile_rows(rows, spec):
    addresses = {c: divmod(t, spec.length) for t, c in enumerate(columns(rows))}
    out = {}
    for x, (c, sign) in rows.items():
        group, digit = addresses[c]
        digits = [0] * digit + [sign]
        out[x] = group, spec.pack(digits), spec.pack(digits, True)
    return out


def packed_entry(compiled, x, y):
    if x not in compiled or y not in compiled:
        return 0
    group_x, a, _ = compiled[x]
    group_y, _, b = compiled[y]
    return a * b if group_x == group_y else 0


def width_cap(d):
    """Floor of d^(6/5) by integer comparison."""
    lo, hi = 0, d*d
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**5 <= d**6:
            lo = mid
        else:
            hi = mid
    return lo


def verify(d=8, weight=2, q=2, cap=None):
    up, down = exterior(d, weight)
    cap = width_cap(d) if cap is None else cap
    widths = tuple(len(columns(b)) for b in (up, down))
    spec = layout(d, q, widths, (cap, cap))
    a, b = (compile_rows(bank, spec) for bank in (up, down))
    bound = spec.bound(sum(widths))
    worst = squared = nonzero = 0
    for i, j in product(range(d), repeat=2):
        row = 0
        for k, l in product(range(d), repeat=2):
            y = int(i == k and j == l)
            exact = entry(up, (i, j), (k, l)) + entry(down, (i, l), (k, j))
            if exact != y:
                raise ArithmeticError("the signed decomposition is incorrect")
            z = packed_entry(a, (i, j), (k, l)) + packed_entry(b, (i, l), (k, j))
            error = spec.read(z) - y
            if not 0 <= error <= bound:
                raise ArithmeticError("entry outside the predicted interval")
            row += error
            squared += error * error
            nonzero += int(error != 0)
        worst = max(worst, row)
    return dict(d=d, q=q, entries=d**4, cap=cap, widths=widths,
                folded=tuple((w + spec.length - 1) // spec.length for w in widths),
                length=spec.length, stride=spec.stride, bits=spec.stride*(spec.length-1),
                nonzero_errors=nonzero, max_row_l1=worst, row_bound=d*d*bound,
                relative_error_squared=squared / (d*d))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--d", type=int, default=8)
    parser.add_argument("--weight", type=int, default=2)
    parser.add_argument("--q", type=int, default=2)
    parser.add_argument("--cap", type=int)
    for k, v in verify(**vars(parser.parse_args())).items():
        print(k, v)

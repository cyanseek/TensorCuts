"""Exact rational checks of the two directions in BANKBITS.md.

Exhaustive examples only. In particular, the reference factorization routines
do not give a complexity guarantee for arbitrary real data.
"""

from fractions import Fraction as F
from itertools import product
from math import floor
from typing import NamedTuple

from fold import Layout, columns, compile_rows, exterior, packed_entry


def _transpose(a):
    return list(map(list, zip(*a)))


def _rref(a):
    """Return the row-reduced matrix and pivot columns."""
    b = [list(map(F, row)) for row in a]
    pivots = []
    for j in range(len(b[0])):
        r = len(pivots)
        i = next((i for i in range(r, len(b)) if b[i][j]), None)
        if i is None:
            continue
        b[i], b[r] = b[r], b[i]
        p = b[r][j]
        b[r] = [v / p for v in b[r]]
        for k, row in enumerate(b):
            if k != r and row[j]:
                b[k] = [x - row[j]*y for x, y in zip(row, b[r])]
        pivots.append(j)
        if len(pivots) == len(b):
            break
    return b, pivots


def rank(a):
    return len(_rref(a)[1])


def _bounded(a):
    # A one-column exchange with |c| > 1 strictly increases the
    # absolute determinant on these rows. Only finitely many bases exist.
    rows = _rref(_transpose(a))[1]
    if not rows:
        return [], []
    p = _rref(a)[1]
    while True:
        b, _ = _rref([[a[i][j] for j in p] + list(a[i]) for i in rows])
        right = [row[len(rows):] for row in b]
        swap = next(((i, j) for i, row in enumerate(right)
                     for j, x in enumerate(row) if abs(x) > 1), None)
        if swap is None:
            return [[row[j] for row in a] for j in p], right
        i, j = swap
        p[i] = j


def _bezout(a, b):
    u, v, x, y = 1, 0, 0, 1
    while b:
        q, r = divmod(a, b)
        a, b, u, v, x, y = b, r, x, y, u - q*x, v - q*y
    return (a, u, v) if a > 0 else (-a, -u, -v)


def _integer(a):
    """Factor an integer matrix using unimodular changes of columns."""
    left = _transpose(a)
    n = len(left)
    right = [[int(i == j) for j in range(n)] for i in range(n)]
    r = 0
    for i in range(len(a)):
        j = next((j for j in range(r, n) if left[j][i]), None)
        if j is None:
            continue
        for matrix in left, right:
            matrix[j], matrix[r] = matrix[r], matrix[j]
        for j in range(r + 1, n):
            if not left[j][i]:
                continue
            p, q = left[r][i], left[j][i]
            g, u, v = _bezout(p, q)
            p, q = p // g, q // g
            left[r], left[j] = (
                [u*x + v*y for x, y in zip(left[r], left[j])],
                [p*y - q*x for x, y in zip(left[r], left[j])])
            # Apply the inverse change to the rows of the right factor.
            right[r], right[j] = (
                [p*x + q*y for x, y in zip(right[r], right[j])],
                [u*y - v*x for x, y in zip(right[r], right[j])])
        r += 1
    return left[:r], right[:r]


def _entry(left, right, i, j):
    return sum((x[i]*y[j] for x, y in zip(left, right)), 0)


def _normal(a, modulus, bits, denominator):
    if denominator is None:
        if any(abs(x) > 2**bits for row in a for x in row):
            raise ValueError("magnitude budget exceeded")
        return _bounded(a)
    d = denominator
    if not isinstance(d, int) or not 1 <= d <= 2**bits:
        raise ValueError("invalid denominator")
    if any((x*d).denominator != 1 for row in a for x in row):
        raise ValueError("denominator does not clear the bank")
    left, right = _integer([[int(d*x) for x in row] for row in a])
    md = modulus*d
    return ([[modulus * (x % md) for x in row] for row in left],
            [[F(x % md, md) for x in row] for row in right])


class Coarse(NamedTuple):
    rank_in: int
    width: int
    numerator: list
    shifts: list
    scale: int
    bound: F

    def lift(self, i, j, modulus):
        return F(self.numerator[i][j], self.scale) - modulus*self.shifts[i][j]


def compile_bank(matrix, q, t, bits, denominator=None):
    """Use a magnitude cap by default or a common denominator when given."""
    if not 1 <= q <= t or bits < 0:
        raise ValueError("require 1 <= q <= t and nonnegative budget")
    if not matrix or not matrix[0] or any(len(row) != len(matrix[0]) for row in matrix):
        raise ValueError("require a nonempty rectangular matrix")
    a = [list(map(F, row)) for row in matrix]
    m, h, length = 1 << q, 1 << t, 4 + bits // t
    left, right = _normal(a, m, bits, denominator)
    r = rank(a)
    if len(left) != r or len(right) != r:
        raise ArithmeticError("incorrect factor count")
    digits, mates = [], []
    for x, y in zip(left, right):
        if any(h*abs(v) >= h**length for v in x) or any(abs(v) > 1 for v in y):
            raise ArithmeticError("normalization failed")
        for i in range(length):
            digits.append([(1 if v >= 0 else -1)*(floor(h*abs(v)) // h**i % h)
                           for v in x])
            mates.append([floor(h**(i + 1)*v) for v in y])
    bound = F(r*(length + 1), h)
    nums, shifts = [], []
    for i, row in enumerate(a):
        nums.append([])
        shifts.append([])
        for j, value in enumerate(row):
            approx = _entry(digits, mates, i, j)
            shift = (_entry(left, right, i, j) - value) / m
            if shift.denominator != 1 or (denominator is None and shift):
                raise ArithmeticError("failed to preserve the residue")
            if abs(F(approx, h*h) - m*shift - value) > bound:
                raise ArithmeticError("coarse readout exceeds its error budget")
            nums[-1].append(approx)
            shifts[-1].append(int(shift))
    if rank(nums) > len(digits):
        raise ArithmeticError("numerator rank exceeds width")
    return Coarse(r, len(digits), nums, shifts, h*h, bound)


def demo(d=4, weight=2, sizes=(3, 2), q=2, stride=60, t=12):
    """Pack signed retrieval terms at different lengths, then go back."""
    if len(sizes) != 2:
        raise ValueError("provide two group lengths")
    banks = exterior(d, weight)
    terms = sum(len(columns(bank)) for bank in banks)
    delta = Layout(q, stride, 1).bound(terms)
    if delta >= 1:
        raise ValueError("not enough headroom for the unsigned readout")
    address = list(product(range(d), repeat=2))
    m = 1 << q
    raw, compiled, budgets = [], [], []
    for bank, length in zip(banks, sizes):
        spec = Layout(q, stride, length)
        packed = compile_rows(bank, spec)
        a = [[F(packed_entry(packed, x, y), spec.scale) for y in address]
             for x in address]
        bits = stride*(length - 1)
        result = compile_bank(a, q, t, bits, spec.scale)
        if result.rank_in > (len(columns(bank)) + length - 1)//length:
            raise ArithmeticError("excess packed rank")
        raw.append(a)
        compiled.append(result)
        budgets.append(bits)
    total = sum(b.bound for b in compiled)
    packing_error = drift = changed = wraps = 0
    for i, j, k, l in product(range(d), repeat=4):
        indices = ((d*i+j, d*k+l), (d*i+l, d*k+j))
        x = sum(a[u][v] for a, (u, v) in zip(raw, indices))
        y = int(i == k and j == l)
        u = x % m
        if not 0 <= u - y <= delta:
            raise ArithmeticError("unsigned readout failed")
        v = u - x + sum(b.lift(*pair, m) for b, pair in zip(compiled, indices))
        if abs(u - v) > total or (v * (1 << (2*t))).denominator != 1:
            raise ArithmeticError("invalid combined lift")
        packing_error = max(packing_error, u-y)
        drift = max(drift, abs(u-v))
        changed += int(u != v)
        wraps += int(x != u)
    return dict(entries=d**4, terms=terms, bits=tuple(budgets), coarse_bits=2*t,
                packed_ranks=tuple(b.rank_in for b in compiled),
                expanded_widths=tuple(b.width for b in compiled),
                numerator_ranks=tuple(rank(b.numerator) for b in compiled),
                wraps=wraps, changed=changed, max_packing_error=packing_error,
                max_drift=drift, drift_bound=total)


if __name__ == "__main__":
    for key, value in demo().items():
        print(key, value)

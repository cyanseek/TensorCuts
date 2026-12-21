"""Finite checks for EXTREMAL.md. No floating point or field assumptions."""
from itertools import combinations_with_replacement, product
from math import isqrt
import unittest


def maximum(h):
    return h if h <= 6 else 2 + h*h//8


def first(h):
    return 1 if h <= 6 else h - 2*((h+2)//4) - 1


def tensor_ranks(n, copies, labels):
    """Measure both partial evaluations of a sparse symmetric tensor.

    The first two coordinates are the binary space. Each further input
    corresponds to one pair (output, number of ones). Its only nonzero
    product has exactly that many ones among the other n binary slots.
    For each cut the nonzero columns with identical supports are equal.
    Check that the distinct supports are disjoint, so the distinct nonzero
    columns are independent, also in characteristic two.
    """
    if n < 2 or len(set(labels)) != len(labels):
        raise ValueError
    rows = ({}, {})
    for i, (output, ones) in enumerate(labels, start=2):
        if not (0 <= output < copies and 0 <= ones <= n):
            raise ValueError
        term = (0,)*(n-ones) + (1,)*ones + (i,)
        for j, a in enumerate(term):
            rest = term[:j]+term[j+1:]
            for table, key, col in ((rows[0], (output, rest), a),
                                    (rows[1], (output, a), rest)):
                table.setdefault(col, set()).add(key)

    def count(table):
        supports = {frozenset(entries) for entries in table.values()}
        if sum(map(len, supports)) != len(set().union(*supports)):
            raise ArithmeticError("overlapping distinct supports")
        return len(supports)

    return tuple(map(count, rows))


def attainable(n, p, copies, s):
    labels = list(product(range(copies), range(p)))
    if not (3 <= p <= n+1 and p+copies-1 <= s-2 <= len(labels)):
        raise ValueError
    labels.sort(key=lambda pair: pair[0] != 0 and pair[1] != 1)
    return tensor_ranks(n, copies, labels[:s-2])


def budget(h):
    """Enumerate the two scalar bounds (1)-(3) without optimizing v."""
    for b in range(1, h):
        for p in range(1, h-b+1):
            e = h-b-p
            for c in range(1, b+1):
                t = b-c
                for q in range(1, (p if c > 1 else 1)+1):
                    if p == 1:  # m*r = b
                        yield h, (p, b, c, q, e)
                        continue
                    m = 1 if q == 1 else q*(1+t//2) + t % 2
                    r = c if not t else c+max(1, c-2)*(p-q)
                    yield m+min(h, r+e), (p, b, c, q, e)


def rank_mod_two(rows):
    pivots = {}
    for value in rows:
        while value:
            lead = value.bit_length()
            if lead not in pivots:
                pivots[lead] = value
                break
            value ^= pivots[lead]
    return len(pivots)


class TestExtremal(unittest.TestCase):
    def test_table(self):
        self.assertEqual([maximum(i) for i in range(5, 15)],
                         [5, 6, 8, 10, 12, 14, 17, 20, 23, 26])
        self.assertEqual([first(i) for i in range(5, 15)],
                         [1, 1, 2, 3, 4, 3, 4, 5, 6, 5])

    def test_integer_bounds(self):
        for h in range(2, 44):
            good = set()
            for upper, pars in budget(h):
                if upper > maximum(h):
                    self.fail((h, pars, upper))
                if upper == maximum(h) and h >= 7:
                    good.add(pars)
            if h >= 7:
                expected = {(h-2*j, 2*j, 2, h-2*j, 0)
                            for j in range(1, h//2+1)
                            if 2+j*(h-2*j) == maximum(h)}
                self.assertEqual(good, expected)
                self.assertEqual(min(p-1 for p, *_ in good), first(h))

    def test_every_optimal_split(self):
        for h in range(7, 65):
            for copies in range(1, h//2+1):
                p = h-2*copies
                if 2+p*copies == maximum(h):
                    for n in (p-1, p, p+2):
                        self.assertEqual(attainable(n, p, copies, maximum(h)),
                                         (maximum(h), h))

    def test_level_minimum(self):
        for s in range(8, 401):
            h = 1+isqrt(8*(s-2)-1)
            self.assertLess(maximum(h-1), s)
            self.assertGreaterEqual(maximum(h), s)
            copies = (h+2)//4
            p = h-2*copies
            self.assertEqual(attainable(p-1, p, copies, s), (s, h))

    def test_extra_output(self):
        # n=4, p=4, two copies, over F_2. The excluded binary tuple
        # (1,1,1,1) kills P. Its image modulo E tests exactly the last
        # two coefficients of Q. Nonzero ones increase H by one.
        labels = list(product(range(2), range(4)))
        for extra in range(64):
            cuts = ({}, {})
            for i, (out, count) in enumerate(labels):
                term = (0,)*(4-count) + (1,)*count + (i+2,)
                for j, a in enumerate(term):
                    rest = term[:j]+term[j+1:]
                    cuts[0][out, rest] = cuts[0].get((out, rest), 0) | (1 << a)
                    cuts[1][rest] = cuts[1].get(rest, 0) | (1 << (out*10+a))
            for j in range(5):
                rest = (0,)*(4-j) + (1,)*j
                for out, mask in enumerate((19, 41, extra)):
                    bits = (mask >> j) & 3
                    cuts[0][out, rest] = cuts[0].get((out, rest), 0) | bits
                    cuts[1][rest] = cuts[1].get(rest, 0) | (bits << (out*10))
            self.assertEqual(rank_mod_two(cuts[0].values()), 10)
            self.assertEqual(rank_mod_two(cuts[1].values()), 8+bool(extra >> 4))

    def test_binary_recurrence(self):
        for n in range(2, 25):
            for triple in range(1, 8):
                self.assertEqual(rank_mod_two(triple << j for j in range(n-1)), n-1)

    def test_all_binary_cubics_two_outputs(self):
        # All symmetric trilinear maps on a two-dimensional space over F_2
        # with values in F_2^2. Include maps with an input annihilator.
        for mask in range(256):
            def cut(i):
                left = list(combinations_with_replacement(range(2), i))
                right = list(combinations_with_replacement(range(2), 3-i))
                rows = []
                for out, tail in product(range(2), right):
                    rows.append(sum(((mask >> (4*out+sum(a)+sum(tail))) & 1) << j
                                    for j, a in enumerate(left)))
                return rank_mod_two(rows)
            self.assertLessEqual(cut(1), maximum(cut(2)))


if __name__ == "__main__":
    unittest.main()

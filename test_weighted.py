from dataclasses import replace
from fractions import Fraction as Q
from itertools import product
import unittest

from shortlist import labels, table
from weighted import apply, build, example, expand, loss, measurements, verify


class WeightedTests(unittest.TestCase):
    def check(self, u, d, k):
        p = build(u, d, k)
        v = apply(u, d, p)
        self.assertTrue(verify(u, d, k, p))
        n = d**k
        a, b, off = measurements(u)
        r, c = len(p.copies), p.copies[0].coefficient
        self.assertEqual(measurements(v)[0], r*c*a)
        self.assertLessEqual(4*off, p.size*b)
        self.assertLessEqual(r*p.size*a*a, 12*n*(b+off))
        self.assertLessEqual(loss(v), Q(7, 8))
        return p

    def test_all_probability_pairs(self):
        w = labels(2, 1)
        for a, b in product(range(17), repeat=2):
            if a+b:
                u = {(x, y): Q(z if x == y else 16-z, 16)
                     for x, z in zip(w, (a, b)) for y in w}
                self.check(u, 2, 1)

    def test_raw_factors_and_period(self):
        terms, raw, u = example()
        self.assertEqual(measurements(u), (Q(5, 4), Q(25, 32), Q(33, 32)))
        self.assertEqual(loss(u), Q(117, 128))
        self.assertTrue(all(sum(u[x, y] for y in labels(2, 3)) == 1
                            for x in labels(2, 3)))
        p = self.check(u, 2, 3)
        self.assertEqual((len(p.copies), p.size), (4, 6))
        self.assertTrue(any(sum(map(sum, c.sign)) for c in p.copies))
        v = apply(u, 2, p)
        self.assertEqual(loss(v), Q(9, 64))
        out = expand(2, 3, terms, p)
        self.assertEqual((len(terms), len(out)), (59, 1416))
        actual = table(2, 3, out)
        self.assertEqual(actual, apply(raw, 2, p))
        for key, z in actual.items():
            self.assertEqual((z-8*v[key]) % 16, 0)

    def test_inexact_average_or_tiny_values(self):
        for d, k in ((2, 2), (3, 2)):
            for scale in (2, 9, 101, 10**40):
                w = labels(d, k)
                u = {(x, y): Q(i+1 if x == y else i-j, scale*len(w))
                     for i, x in enumerate(w) for j, y in enumerate(w)}
                self.check(u, d, k)

    def test_signed_diagonal(self):
        w = labels(2, 2)
        t = (Q(-1, 8), Q(1, 4), Q(3, 4), Q(1, 2))
        u = {(x, y): (t[i] if x == y else Q((i+1)*j-2, 3))
             for i, x in enumerate(w) for j, y in enumerate(w)}
        self.check(u, 2, 2)

    def test_invalid(self):
        _, _, u = example()
        p = build(u, 2, 3)
        for q in (replace(p, size=0), replace(p, size=100000), replace(p, hashes=()),
                  replace(p, copies=()), replace(p, copies=(replace(p.copies[0], sign=()),))):
            self.assertFalse(verify(u, 2, 3, q))
        for z in (0, Q(3, 2), -1):
            with self.assertRaises(ValueError):
                build({((0,), (0,)): z}, 1, 1)


if __name__ == "__main__":
    unittest.main()

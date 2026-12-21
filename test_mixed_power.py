"""Deterministic tests of the mixed-power example and the finite bounds."""
from fractions import Fraction
from itertools import product
from math import comb
import unittest

from mixed_power import basis, bounds, check, multiply, ratio


class TestMixedPowers(unittest.TestCase):
    def test_small_counterexample(self):
        self.assertEqual(check(2, 2, 2), (17, 8, 7))

    def test_all_products(self):
        for n, r, t in product(range(2, 6), (1, 2), (1, 2, 3)):
            with self.subTest(n=n, r=r, t=t):
                self.assertEqual(check(n, r, t)[0], (1+t)*comb(n+r, r)-1)

    def test_contraction(self):
        # Multiplicities are subtracted without factorials.
        self.assertEqual(multiply(3, (0, (1, 1)), (2, (0, 1, 1))), (2, (0,)))
        self.assertEqual(multiply(3, (1, (1,)), (0, (1,))), (1, ()))
        self.assertIsNone(multiply(3, (0, (1, 1)), (2, (0, 0, 1))))
        self.assertIsNone(multiply(3, (0, (0, 0)), (0, (0, 1))))

    def test_grading(self):
        for n in range(2, 6):
            full, v = basis(n, 3, 2)

            def degree(x):
                return n+1-len(x[1]) if x[0] else len(x[1])

            self.assertEqual({x for x in full if degree(x) == 1}, set(v))
            for x, y in product(full, v):
                z = multiply(n, x, y)
                if z is not None:
                    self.assertEqual(degree(z), degree(x)+degree(y))

    def test_ratio(self):
        for n, a in product(range(2, 9), range(65)):
            brute = max(Fraction(min(a, comb(c+n-1, n)), c) for c in range(1, 66))
            self.assertEqual(ratio(n, a), brute)

    def test_bounds(self):
        for n, h in product(range(2, 7), range(201)):
            lower, upper = bounds(n, h)
            self.assertLessEqual(h, lower)
            self.assertLessEqual(lower, upper)
        self.assertGreaterEqual(bounds(2, 7)[0], 8)

    def test_optimal_proportions(self):
        for n in range(2, 8):
            for r in (4, 16, 64):
                a = comb(r+n-1, n)
                t = n*a//((n-1)*r)
                h = a+r*t
                self.assertLessEqual(0, n*h - (2*n-1)*r*t)
                self.assertLess(n*h - (2*n-1)*r*t, (n-1)*r)
                self.assertLessEqual(r+t*a, h + r*t*ratio(n, a))


if __name__ == "__main__":
    unittest.main()

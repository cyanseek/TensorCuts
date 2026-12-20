"""Deterministic arithmetic tests for fold.py."""

from fractions import Fraction
from itertools import product
import unittest

from fold import Layout, layout, verify, width_cap


class TestFold(unittest.TestCase):
    def test_dense_signed_groups(self):
        for q in (1, 2, 3):
            for length in (1, 2, 3):
                spec = layout(2, q, (length,), (1,))
                values = list(product((-8, -1, 0, 2, 9), repeat=length))
                for a, b in product(values, repeat=2):
                    numerator = spec.pack(a) * spec.pack(b, True)
                    integer = sum(x*y for x, y in zip(a, b)) % spec.modulus
                    tail = sum(Fraction((a[i] % spec.modulus) * (b[j] % spec.modulus),
                                        spec.radix**(j-i))
                               for j in range(length) for i in range(j))
                    self.assertEqual(spec.read(numerator), integer + tail)
                    self.assertLessEqual(tail, spec.bound(length))

    def test_arbitrary_heights_and_mixed_groups(self):
        spec = layout(5, 2, (5, 2), (2, 1))
        n = 2**10000
        groups = [([1, -1, 2+n], [3, 3, 1]), ([17-n, 0], [-2, 88]), ([1, 0], [1, 1])]
        self.assertEqual(spec.length, 3)
        self.assertEqual(sum(sum(x*y for x, y in zip(a, b)) for a, b in groups) % 4, 1)
        z = sum(spec.pack(a)*spec.pack(b, True) for a, b in groups)
        self.assertTrue(0 < spec.read(z) - 1 <= spec.bound(7))

    def test_stride_matters(self):
        # The dot product is zero. The fractional tail exceeds one.
        spec = Layout(2, 2, 2)
        z = spec.pack([3, 0])*spec.pack([0, 3], True)
        self.assertEqual(spec.read(z), Fraction(9, 4))

    def test_negative_tail_without_reduction(self):
        spec = Layout(2, 8, 2)
        self.assertEqual(spec.read(-1), 4 - Fraction(1, 256))
        z = spec.pack([-1, 0])*spec.pack([0, 1], True)
        self.assertEqual(spec.read(z), Fraction(3, 256))

    def test_finite_crossing(self):
        for d in range(2, 8):
            for weight in range(1, d):
                for q in (1, 2):
                    r = verify(d, weight, q, 2)
                    self.assertLessEqual(max(r["folded"]), 2)
                    self.assertLessEqual(r["max_row_l1"], r["row_bound"])
                    self.assertLessEqual(r["row_bound"], Fraction(1, d))
                    self.assertLessEqual(r["relative_error_squared"], Fraction(1, d**4))
        r = verify()
        self.assertEqual(r["nonzero_errors"], 128)
        self.assertEqual(r["widths"], (26, 8))
        self.assertEqual(r["folded"], (9, 3))
        self.assertEqual(r["max_row_l1"], Fraction(3145743, 68719476736))

    def test_floor_and_layout(self):
        for d in (2, 4, 8, 32, 2**100, 10**100):
            w = width_cap(d)
            self.assertTrue(w**5 <= d**6 < (w+1)**5)
        self.assertEqual(layout(2, 1, (0, 0), (1, 1)).scale, 1)
        with self.assertRaises(ValueError):
            layout(2, 1, (2, 2), (1, 0))
        with self.assertRaises(ValueError):
            Layout(2, 1, 2).pack([1])
        with self.assertRaises(ValueError):
            Layout(2, 4, 1).pack([1, 2])


if __name__ == "__main__":
    unittest.main()

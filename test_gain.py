"""Independent finite checks for the certificates in gain.py."""

from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import product
import unittest

from gain import best_block, bit_price, gain_cap, log_two_interval, screened_cap


class GainTests(unittest.TestCase):
    def test_interval(self):
        with localcontext() as ctx:
            ctx.prec = 110
            # An independent high-precision cross-check of the rational bounds.
            value = Fraction(Decimal(2).ln())
            previous = Fraction(1)
            for n in (1, 2, 3, 8, 16, 32, 64):
                lo, hi = log_two_interval(n)
                self.assertLess(lo, value)
                self.assertLess(value, hi)
                self.assertLess(hi, previous)
                previous = hi
                for b, q in product((0, 1, 1000), (1, 2, 16, 999)):
                    exact_to_110_digits = 4*(b+q)*value/(1+4*(q-1)*value)
                    self.assertGreaterEqual(bit_price(b, q, n), exact_to_110_digits)
                    self.assertLessEqual(bit_price(b, q, n), 3*Fraction(q+b, q))

    def test_all_choices(self):
        for d, m, v in product(range(1, 21), range(36), range(11)):
            t = best_block(d, m, v)
            self.assertTrue(1 <= t <= d)
            self.assertTrue(all((m + v*t*t)*s <= (m + v*s*s)*t
                                for s in range(1, d+1)))

    def test_unbalanced(self):
        t, bound = gain_cap(2**16, 2**16, 4, 1, 1, 2)
        self.assertEqual(t, 128)
        self.assertEqual((1 - bound)*10**6 // 1, 826713)
        self.assertGreater(bit_price(1, 1)*2*(2**16+4)/2**16, 1)

    def test_single_bank(self):
        for d in (1, 3, 256):
            self.assertEqual(gain_cap(d, 0, 0, 1, 1)[1], 0)
            self.assertEqual(gain_cap(d, 1, 0, 1, 1)[1],
                             screened_cap(d, d*d, 1, 1, 1, 1))
            self.assertEqual(gain_cap(d, d*d, 0, 1, 1), (d, 1))

    def test_input(self):
        for args in ((0, 1, 1, 0, 1), (4, -1, 1, 0, 1),
                     (4, 1, 1, -1, 1), (4, 1, 1, 0, 0),
                     (4, 1, 1, 0, 1, Fraction(2, 3)), (4, 1, 1, 0, 1, 1.5)):
            with self.assertRaises(ValueError):
                gain_cap(*args)
        with self.assertRaises(ValueError):
            screened_cap(3, 10, 1, 1, 0, 1)
        with self.assertRaises(ValueError):
            log_two_interval(0)

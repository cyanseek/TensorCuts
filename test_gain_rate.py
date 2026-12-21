from dataclasses import replace
from fractions import Fraction as Q
from itertools import product
import unittest

from finite_rate import gain_bits, verify as verify_bits
from gain_rate import (band, centered, choose_band, compile_gain, diagonal_mass,
                       example, verify)
from shortlist import labels, table
from weighted import apply, expand, loss, measurements


class GainTests(unittest.TestCase):
    def test_canceling_diagonal(self):
        terms, raw, u = example()
        v = centered(u)
        self.assertEqual(measurements(v)[0], 0)
        self.assertEqual(diagonal_mass(v), Q(1, 8))
        self.assertEqual(loss(u), Q(997, 1024))
        self.assertEqual(len({t.signs for t in terms}), 3)
        cert = compile_gain(u, 2, 3, 4, 1)
        self.assertEqual(loss(cert.readout), Q(5, 8))
        self.assertEqual(cert.scale, 8)
        self.assertEqual((len(cert.plan.copies), cert.plan.size), (2, 9))
        out = expand(2, 3, terms, cert.plan)
        self.assertEqual(len(out), 198)
        calculated = table(2, 3, out)
        self.assertEqual(calculated, apply(raw, 2, cert.plan))
        for p, z in calculated.items():
            self.assertEqual((z-16*cert.readout[p]) % 32, 0)

    def test_all_two_address_three_bit_words(self):
        w = labels(2, 1)
        pairs = tuple(product(w, repeat=2))
        count = 0
        for a in product(range(8), repeat=4):
            u = {p: Q(v if p[0] == p[1] or v < 4 else v-8, 4)
                 for p, v in zip(pairs, a)}
            if loss(u) < 1:
                cert = compile_gain(u, 2, 1, 2, 1)
                self.assertTrue(verify(u, 2, 1, 2, 1, cert))
                count += 1
        self.assertEqual(count, 3389)

    def test_many_scales(self):
        for bits in (0, 1, 6, 32, 120):
            for j in range(bits+1):
                n = 1 << bits
                a = Q(1, 1 << j)
                v = {((0,), (0,)): -a}
                c, hits = choose_band(v, bits)
                self.assertEqual(hits, {(0,)})
                self.assertGreaterEqual(c*a, Q(1, 2))
                self.assertLessEqual(c*a, 1)
                self.assertEqual(len(band(v, c)), 1)
                u = {p: z % 2 for p, z in v.items()}
                cert = compile_gain(u, 1, 1, bits, 1)
                self.assertTrue(verify(u, 1, 1, bits, 1, cert))
                self.assertEqual((cert.fractional, cert.integer), (bits, 1))
                self.assertEqual((a*n).denominator, 1)

    def test_wide_bit_reduction(self):
        w = labels(2, 2)
        for q in (2, 3, 8, 64):
            for b in (1, 3, 8):
                u = {(x, y): (Q(3, 2) if x == y else Q(i-j, 1 << (b+2)))
                     for i, x in enumerate(w) for j, y in enumerate(w)}
                u = {p: Q(round(z*(1 << b)), 1 << b) for p, z in u.items()}
                cert = compile_gain(u, 2, 2, b, q)
                self.assertTrue(verify(u, 2, 2, b, q, cert))
                self.assertEqual((cert.fractional, cert.integer), (b+1, q-1))
                self.assertLessEqual(loss(cert.readout), Q(7, 8))

    def test_geometric_gain_arithmetic(self):
        self.assertEqual(gain_bits(10000), 462)
        self.assertTrue(verify_bits(10000, 462))
        self.assertFalse(verify_bits(10000, 463))
        self.assertIsNone(gain_bits(4096))
        for n in range(1, 100000, 93):
            m = gain_bits(n)
            if m:
                self.assertTrue(verify_bits(n, m))
                self.assertFalse(verify_bits(n, m+1))
            else:
                self.assertFalse(verify_bits(n, 1))

    def test_aliases_and_damage(self):
        _, _, u = example()
        cert = compile_gain(u, 2, 3, 4, 1)
        broken = dict(cert.readout)
        p = next(iter(broken))
        broken[p] += Q(1, 16)
        for change in ({"scale": 3}, {"integer": 0}, {"fractional": 5},
                       {"plan": replace(cert.plan, size=0)}, {"readout": broken}):
            self.assertFalse(verify(u, 2, 3, 4, 1, replace(cert, **change)))
        for z in (0, 2, Q(1, 3)):
            with self.assertRaises(ValueError):
                compile_gain({((0,), (0,)): z}, 1, 1, 4, 1)
        with self.assertRaises(ValueError):
            compile_gain(u, 2, 3, 4, 0)


if __name__ == "__main__":
    unittest.main()

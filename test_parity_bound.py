import unittest

from parity_bound import (character, coordinates, even_word, exponent_bracket,
                          product_block, sign)


class ParityBoundTests(unittest.TestCase):
    def test_embedding_and_parity(self):
        for m in range(5):
            words = range(4**m)
            pairs = [coordinates(m, z) for z in words]
            self.assertEqual(len(set(pairs)), len(words))
            for a, (x, y) in enumerate(pairs):
                self.assertEqual(even_word(m, a).bit_count() % 2, 0)
                for b, (u, v) in enumerate(pairs):
                    self.assertEqual(sign(m, a, b), character(x, v)*character(y, u))

    def test_direct_blocks_and_observed_energy(self):
        # An asymmetric table with nonzero errors. All entries are doubled.
        for m in range(1, 4):
            n, d = 4**m, 2**m
            energy = trace = expected = 0
            for a in range(n):
                for b in range(n):
                    weight = 1 + 2*a - 3*b if a != b else 1
                    keep = sign(m, a, b) == 1
                    if keep:
                        expected += weight**2
                    for i in range(d):
                        for j in range(d):
                            u = product_block(m, a, b, i, j)
                            v = product_block(m, a, b, i, j, True)
                            self.assertEqual(u, v if keep else -v)
                            t = weight * (u + v)
                            energy += t*t
                            if a == b:
                                self.assertEqual(t, 2 * int(i == j))
                                trace += t if i == j else 0
                            elif not keep:
                                self.assertEqual(t, 0)
            self.assertEqual(trace, 2*n*d)
            self.assertEqual(energy, 4*d*expected)

    def test_capacity_witness(self):
        for m in (1, 2, 3):
            n = 4**m
            rows = [[sign(m, a, b) for b in range(n)] for a in range(n)]
            for a in range(n):
                for b in range(n):
                    self.assertEqual(sum(x*y for x, y in zip(rows[a], rows[b])),
                                     n * int(a == b))
            independent = [i for i in range(n) if coordinates(m, i)[0] == 0]
            self.assertEqual(len(independent), 2**m)
            self.assertTrue(all(rows[a][b] == 1 for a in independent for b in independent))

    def test_invalid_label(self):
        for z in (-1, 16):
            with self.assertRaises(ValueError):
                coordinates(2, z)

    def test_exponent(self):
        lo, hi, scale = exponent_bracket()
        self.assertEqual((lo, hi), (618033988749, 618033988750))
        self.assertLess((2*lo+scale)**2, 5*scale**2)
        self.assertGreater((2*hi+scale)**2, 5*scale**2)

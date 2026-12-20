"""Independent finite-image checks and malformed certificate tests."""

from copy import deepcopy
from itertools import product
import unittest

from induced import make_bank
from screen import certificate, parity_mask, parity_rank, verify


def image_size(a, modulus):
    return len({tuple(sum(x*y for x, y in zip(row, v)) % modulus for row in a)
                for v in product(range(modulus), repeat=len(a))})


class TestScreen(unittest.TestCase):
    def test_small(self):
        # One extra bit doubles each active cyclic image factor.
        for flat in product(range(-2, 3), repeat=4):
            a = [list(flat[:2]), list(flat[2:])]
            last = 1
            for bits in (1, 2, 3):
                k = verify(a, bits, certificate(a, bits))
                size = image_size(a, 1 << bits)
                self.assertEqual(size, last * 2**k)
                last = size
        for flat in product((0, 1), repeat=9):
            a = [list(flat[i:i+3]) for i in range(0, 9, 3)]
            k = verify(a, 2, certificate(a, 2))
            self.assertEqual(image_size(a, 4), image_size(a, 2)*2**k)

    def test_boolean_formula(self):
        for n in range(6):
            a = parity_mask(n)
            for h in range(1, n+3):
                self.assertEqual(verify(a, h, certificate(a, h)), parity_rank(n, h))
        self.assertEqual([parity_rank(6, h) for h in range(1, 7)],
                         [6, 21, 41, 56, 62, 63])
        self.assertEqual(parity_rank(128, 2), 8256)

    def test_dense_shell(self):
        d, e = make_bank([1]*6, 4, 5)
        a = [[int((i, j) in e) for j in range(d)] for i in range(d)]
        for h in (1, 2):
            self.assertEqual(verify(a, h, certificate(a, h)), d)

    def test_certificate_integrity(self):
        a = [[1, 0], [0, 2]]
        proof = certificate(a, 2)
        self.assertEqual(verify(a, 2, proof), 2)
        self.assertEqual(verify(a, 1, certificate(a, 1)), 1)
        for name in ("L", "R", "P", "Q", "diag"):
            p = deepcopy(proof)
            if name == "diag":
                p[name][1] = 0
            else:
                p[name][0][0] += 1
            with self.assertRaises(ValueError):
                verify(a, 2, p)
        with self.assertRaises(ValueError):
            verify([[0, 1], [1, 0]], 2, proof)
        for invalid in ([], [[1, 2]], [[False]], [[1.0]]):
            with self.assertRaises(ValueError):
                certificate(invalid, 2)
        with self.assertRaises(ValueError):
            certificate([[0]], 0)


if __name__ == "__main__":
    unittest.main()

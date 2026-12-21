"""Exhaust all binary four-linear forms with four two-dimensional spaces."""
from itertools import product
import unittest


def rank(rows):
    basis = {}
    for x in rows:
        while x:
            pivot = x.bit_length()
            if pivot not in basis:
                basis[pivot] = x
                break
            x ^= basis[pivot]
    return len(basis)


def ranks(bits):
    """Decode entries in order a,b,c,d, with d varying fastest."""
    ac = [0]*4
    bc = [0]*4
    # For each of the four fixed c,d pairs store two images in B*.
    cols = [[0, 0] for _ in range(4)]
    for a, b, c, d in product(range(2), repeat=4):
        if bits & 1:
            ac[2*a+c] |= 1 << (2*b+d)
            bc[2*b+c] |= 1 << (2*a+d)
            cols[2*c+d][a] |= 1 << b
        bits >>= 1
    # The five subspaces of a binary plane are zero, three lines and the plane.
    image_dim = rank(v for pair in cols for v in pair)
    covers_line = all(any(v for v in vector) for vector in (
        [x for x, y in cols], [y for x, y in cols], [x ^ y for x, y in cols]))
    nu = min(image_dim, 1+int(covers_line))
    return rank(ac), rank(bc), nu


class TestLayers(unittest.TestCase):
    def test_all_binary_forms(self):
        full = equal = 0
        for bits in range(65536):
            r, t, nu = ranks(bits)
            if nu*nu > r*t:
                self.fail((bits, r, t, nu))
            full += nu == 2
            equal += nu == 2 and r*t == 4
        self.assertGreater(full, 0)
        self.assertGreater(equal, 0)

    def test_diagonal(self):
        self.assertEqual(ranks((1 << 15) | 1), (2, 2, 2))
        self.assertEqual(ranks(0), (0, 0, 0))
        self.assertEqual(ranks(1), (1, 1, 1))


if __name__ == "__main__":
    unittest.main()

"""Cross-check the folded bank by enumerating all four labels."""

from fractions import Fraction
from itertools import product
import unittest

from fold import Layout
from fold_induced import compressed
from induced import make_bank, score


class TestFoldInduced(unittest.TestCase):
    def test_dense_readout(self):
        for bits, lo, hi in [([1]*4, 2, 3), ([1, 2], 1, 4)]:
            d, edges = make_bank(bits, lo, hi)
            for cap, q, sparse in [(3, 1, True), (2, 2, False), (15, 3, True)]:
                got = compressed(bits, lo, hi, cap, q, sparse)
                spec = Layout(q, got["stride"], 1 + got["bits"]//got["stride"])
                worst = loss = 0
                for i, j in product(range(d), repeat=2):
                    row = 0
                    for k, l in product(range(d), repeat=2):
                        a, b = edges.get((i, l)), edges.get((k, j))
                        raw = 0
                        if a is not None and b is not None:
                            g, u = divmod(a, spec.length)
                            h, v = divmod(b, spec.length)
                            if g == h:
                                raw = spec.radix**(u+spec.length-1-v)
                        val = spec.read(raw)
                        row += abs(val - score(edges, i, j, k, l))
                        if (i, j) in edges:
                            loss += (val - int((i, j) == (k, l)))**2
                    worst = max(worst, row)
                self.assertEqual(got["supported_loss"], loss / len(edges))
                self.assertEqual(got["max_row_tail"], worst)
                self.assertLessEqual(got["width"], cap)

    def test_sparse_and_dense(self):
        a, b = compressed(), compressed(sparse=True)
        self.assertEqual(a["bits"], 208)
        self.assertEqual(b["bits"], 88)
        self.assertEqual(b["max_row_tail"], Fraction(885479885081172510721,
                                                    151115727451828646838272))
        self.assertTrue(0 < a["supported_loss"] <= b["supported_loss"] < Fraction(1, 10**6))
        self.assertEqual(a["fractional_hits"], 50432)
        self.assertEqual(b["products"], 114688)
        self.assertEqual(compressed(cap=144, sparse=True)["supported_loss"], 0)


if __name__ == "__main__":
    unittest.main()

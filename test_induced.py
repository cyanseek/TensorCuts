"""Check torus distances and the two possible populations independently."""

from collections import Counter
from fractions import Fraction
from itertools import product
import unittest

from induced import check, lift, make_bank, score, squared


class TestInduced(unittest.TestCase):
    def test_small_tori(self):
        for bits in ([1], [2], [3], [1, 1, 1], [1, 2], [2, 2], [1, 1, 2]):
            sides = [2**b for b in bits]
            labels = list(product(*(range(c) for c in sides)))
            dist = {}
            for i, x in enumerate(labels):
                for j, y in enumerate(labels):
                    want = sum(min(abs(a-b), c-abs(a-b))**2
                               for a, b, c in zip(x, y, sides))
                    self.assertEqual(squared(x, lift(x, y, sides)), want)
                    dist[i, j] = want
            for lo in sorted(set(dist.values())):
                for hi in sorted(set(dist.values())):
                    if hi < lo:
                        continue
                    d, bank = make_bank(bits, lo, hi)
                    self.assertEqual(set(bank), {e for e in dist if lo <= dist[e] <= hi})
                    stats = check(d, bank)
                    self.assertEqual(stats["supported_loss"], 0)
                    self.assertEqual(sum(Counter(bank.values()).values()), stats["supported"])

    def test_full_four_index_enumeration(self):
        for bits, lo, hi in [([2, 2], 1, 4), ([1, 1, 1, 1], 2, 3),
                             ([2, 1], 0, 5), ([3], 16, 16)]:
            d, bank = make_bank(bits, lo, hi)
            stats = check(d, bank)
            loss = hits = 0
            for i, j, k, l in product(range(d), repeat=4):
                v = score(bank, i, j, k, l)
                y = int((i, j) == (k, l))
                hits += v
                loss += (v-y)**2
                if (i, j) in bank:
                    self.assertEqual(v, y)
            self.assertEqual(stats["nonzero_scores"], hits)
            self.assertEqual(stats["uniform_loss"], Fraction(loss, d*d))
            self.assertEqual(stats["full_support_loss"], Fraction(loss, d**4))

    def test_default(self):
        r = check(*make_bank([1]*6, 4, 5))
        self.assertEqual((r["d"], r["degree"], r["colors"]), (64, 21, 144))
        self.assertLess(144**5, 64**6)
        self.assertEqual(r["outside_false_positives"], 12480)
        self.assertEqual(r["uniform_loss"], Fraction(119, 32))
        self.assertEqual(r["full_support_loss"], Fraction(119, 131072))

    def test_induced_condition_matters(self):
        # A matching of the two diagonal edges alone cannot be a color
        # of the complete square when the two other edges are present.
        with self.assertRaises(ArithmeticError):
            check(2, {(i, j): int(i == j) for i, j in product(range(2), repeat=2)})
        with self.assertRaises(ValueError):
            check(3, {(0, 1): 0})
        with self.assertRaises(ValueError):
            make_bank([1, 2], 100, 101)


if __name__ == "__main__":
    unittest.main()

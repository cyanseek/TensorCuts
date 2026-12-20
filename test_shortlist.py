from collections import Counter
from dataclasses import replace
from fractions import Fraction as Q
from itertools import product
import unittest

from shortlist import (Term, apply_plan, choose, compile_list, example, expand, gate,
                       labels, relative_square, split_hash, stats, table, verify)


class ShortlistTests(unittest.TestCase):
    def check(self, raw, d, k, bits):
        plan = compile_list(raw, d, k, bits)
        self.assertTrue(verify(raw, d, k, bits, plan))
        n = d**k
        hit, false = stats(raw, labels(d, k), bits)
        self.assertLessEqual(len(plan.shifts), n//len(hit)+1)
        self.assertLessEqual(plan.size, 32*len(plan.shifts)*false//n+1)
        out = apply_plan(raw, d, k, plan)
        good, bad = stats(out, labels(d, k), bits)
        unit = 1 << (bits-1)
        gain = sum(unit**2-(out[x, x] % (2*unit)-unit)**2 for x in good)
        self.assertGreaterEqual(4*gain, n*unit**2)
        self.assertLessEqual(32*bad, n)
        return plan

    def test_all_two_address_words(self):
        pairs = tuple(product(labels(2, 1), repeat=2))
        counted = 0
        for values in product(range(8), repeat=4):
            if values[0] or values[-1]:
                self.check(dict(zip(pairs, values)), 2, 1, 3)
                counted += 1
        self.assertEqual(counted, 4032)

    def test_all_binary_four_address_tables(self):
        pairs = tuple(product(labels(2, 2), repeat=2))
        counted = 0
        for mask in range(1 << 16):
            if mask & 0x8421:
                raw = {p: (mask >> i) & 1 for i, p in enumerate(pairs)}
                self.check(raw, 2, 2, 1)
                counted += 1
        self.assertEqual(counted, 61440)

    def test_small_real_banks(self):
        terms = example()
        raw = table(2, 3, terms)
        self.assertEqual(relative_square(raw, 3), Q(149, 128))
        plan = self.check(raw, 2, 3, 3)
        out = expand(2, 3, terms, plan)
        actual = table(2, 3, out)
        self.assertEqual(actual, apply_plan(raw, 2, 3, plan))
        self.assertEqual(relative_square(actual, 3), Q(9, 16))
        counts = Counter(t.signs for t in terms)
        multiplier = plan.size*len(plan.shifts)
        self.assertEqual(multiplier, 18)
        self.assertEqual(Counter(t.signs for t in out),
                         {s: m*multiplier for s, m in counts.items()})
        self.assertEqual(len(actual), 64)

    def test_collision_gate(self):
        words = labels(3, 3)
        wrong = [(x, y) for x, y in product(words, repeat=2) if x != y]
        for size in (1, 2, 3, 4, 6, 7, 16):
            h = gate(3, 3, wrong, size)
            ordinary = {x: split_hash(x, (1,)*3, h, size) for x in words}
            collisions = sum(ordinary[x] == ordinary[y] for x, y in wrong)
            self.assertLessEqual(size*collisions, len(wrong))
            for signs in product((-1, 1), repeat=3):
                keys = {x: split_hash(x, signs, h, size) for x in words}
                for x, y in product(words, repeat=2):
                    self.assertEqual(ordinary[x] == ordinary[y],
                                     keys[choose(x, y, signs)] == keys[choose(y, x, signs)])

    def test_large_uneven_rows(self):
        for bits in (1, 3, 6, 9):
            words = labels(6, 2)
            raw = {(x, y): (x[0]-y[1]+3 if x[1] in (0, 3) else -(1 << bits))
                   for x, y in product(words, repeat=2)}
            self.check(raw, 6, 2, bits)

    def test_disallowed_and_invalid(self):
        raw = table(2, 3, example())
        plan = compile_list(raw, 2, 3, 3)
        for bad in (replace(plan, size=0), replace(plan, coeffs=(0, 0)),
                    replace(plan, hashes=((0, 1),)), replace(plan, size=100000)):
            self.assertFalse(verify(raw, 2, 3, 3, bad))
        for score in (0, -8, 16):
            with self.assertRaises(ValueError):
                compile_list({(x, y): score for x, y in raw}, 2, 3, 3)
        with self.assertRaises(ValueError):
            table(1, 1, [Term((1,), {(0,): Q(1, 3)}, {(0,): 1})])
        with self.assertRaises(ValueError):
            table(1, 1, [Term((0,), {}, {})])
        with self.assertRaises(ValueError):
            compile_list(raw, 2, 3, 0)


if __name__ == "__main__":
    unittest.main()

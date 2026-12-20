"""Cross-check the classification against a graph calculation and all scores."""

from itertools import product
import unittest

from first_saving import edges, first_saving, verify


def peel(mask, b, q):
    """Repeatedly remove vertices with no arc to a remaining vertex."""
    remaining = set(edges(mask))
    t = 0
    while remaining and t*b < q:
        removed = {p for p in remaining
                   if all(mask[p[0]][z[1]] == "1" for z in remaining)}
        if not removed:
            break
        remaining -= removed
        t += 1
    return bool(remaining)


class FirstSavingTests(unittest.TestCase):
    def test_exhaustive(self):
        for bits in product("01", repeat=9):
            mask = ["".join(bits[j:j+3]) for j in range(0, 9, 3)]
            for b, q in ((0, 1), (1, 1), (1, 2), (1, 3), (2, 3)):
                plan = first_saving(mask, b, q)
                self.assertEqual(plan.width < len(edges(mask)), peel(mask, b, q))
                self.assertTrue(verify(mask, b, q, plan))

    def test_rectangular_repeated_empty(self):
        mask = ["10101", "00000", "10000", "10101", "10100", "10000"]
        for b, q in ((1, 2), (1, 3), (5, 10), (5, 11), (0, 1)):
            plan = first_saving(mask, b, q)
            self.assertEqual(plan.width, len(edges(mask)) - (2*b >= q))
            self.assertTrue(verify(mask, b, q, plan))
        self.assertTrue(verify(["000"], 0, 2, first_saving(["000"], 0, 2)))

    def test_long_chain(self):
        d = 16
        mask = ["0"*i + "1"*(d-i) for i in range(d)]
        plan = first_saving(mask, 3, 45)
        self.assertEqual(plan.width, 135)
        self.assertEqual(plan.raw_scaled(0, d-1, d-1, 0), -(1 << 48))
        self.assertTrue(verify(mask, 3, 45, plan))
        forced = first_saving(mask, 3, 46)
        self.assertEqual(forced.width, 136)
        self.assertTrue(verify(mask, 3, 46, forced))

    def test_two_by_two(self):
        mask = ["11", "01"]
        plan = first_saving(mask, 1, 1)
        self.assertEqual(plan.width, 2)
        self.assertEqual(plan.raw_scaled(1, 0, 0, 1), -1)
        self.assertEqual(plan.raw_scaled(0, 1, 1, 0), -4)
        self.assertTrue(verify(mask, 1, 1, plan))
        forced = first_saving(mask, 0, 1)
        self.assertEqual(forced.width, 3)
        self.assertTrue(verify(mask, 0, 1, forced))

    def test_bad_certificates(self):
        mask = ["11", "01"]
        plan = first_saving(mask, 0, 1)
        plan.levels[(1, 1)] = 0
        self.assertFalse(verify(mask, 0, 1, plan))
        plan = first_saving(mask, 1, 1)
        plan.left[(0, 0)][0] += 1
        self.assertFalse(verify(mask, 1, 1, plan))
        plan = first_saving(mask, 1, 1)
        plan.width = 1
        self.assertFalse(verify(mask, 1, 1, plan))

    def test_inputs(self):
        for mask, b, q in (([], 0, 1), ([""], 1, 1), (["1", "11"], 0, 1),
                           (["12"], 3, 1), (["1"], -1, 1), (["1"], 0, 0)):
            with self.assertRaises(ValueError):
                first_saving(mask, b, q)

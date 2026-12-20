from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement, permutations, product
import unittest

from coupled import Result, capacity, decide, pairings, verify


def tenths(*values):
    return tuple(Q(i, 10) for i in values)


class ProjectionTests(unittest.TestCase):
    def check(self, values, expected=None):
        answer = decide(values)
        self.assertTrue(verify(values, answer), (values, answer))
        if expected is not None:
            self.assertEqual(answer.kind, expected, values)
        return answer

    def test_repeated_cap(self):
        for a, c, d in product((Q(i, 4) for i in range(13)), repeat=3):
            want = "crossing" if max(0, a*a-1)+capacity(c, d) >= 4 else "separation"
            self.check((a, a, c, d), want)
            self.check((a, c, d, a), want)

    def test_lower_bound_one(self):
        grid = (Q(i, 5) for i in range(5, 16))
        for t in combinations_with_replacement(grid, 4):
            self.check(t, "crossing" if sum(a*a for a in t) >= 12 else "separation")

    def test_all_renamings(self):
        for values, kind in ((tenths(26, 17, 14, 6), "open"),
                             (tenths(22, 22, 13, 5), "separation"),
                             (tenths(22, 22, 14, 5), "crossing")):
            for x in permutations(values):
                self.check(x, kind)

    def test_method_gap(self):
        values = tenths(26, 17, 14, 6)
        a, b, c, _ = values
        self.assertEqual(10*a*a+9*b*b+7*c*c, Q(10733, 100))
        self.assertEqual([x+y for _, x, y in pairings(values)], [Q(797, 200)]*3)
        answer = self.check(values, "open")
        self.assertEqual(answer.witness, (Q(43, 170), Q(157, 70), Q(35639, 4900)))
        self.assertFalse(verify(values, answer._replace(witness=(0, 0, 0))))
        self.assertFalse(verify((3, 3, 0, 0), answer))

    def test_unordered_grid(self):
        counts = Counter()
        for t in combinations_with_replacement((Q(i, 10) for i in range(31)), 4):
            counts[self.check(t).kind] += 1
        self.assertEqual(counts, {"crossing": 25031, "separation": 21324, "open": 21})

    def test_degenerate_and_near_boundary(self):
        for x in ((3, 0, 0, 0), (0, 2, 2, 2), (3, 3, 3, 3)):
            self.check(x, "crossing")
        for n in (1, 10, 40):
            eps = Q(1, 10**n)
            for x in ((3-eps, 0, 0, 0), (0, 2-eps, 2-eps, 2-eps),
                      (Q(11, 5), Q(11, 5), Q(7, 5)-eps, Q(1, 2))):
                self.check(x, "separation")
        self.check((0, 0, 0, 0), "separation")

    def test_tampering(self):
        for x in ((0, 1, 2), (0, -1, 0, 2)):
            with self.assertRaises(ValueError):
                decide(x)
        values = tenths(22, 22, 13, 5)
        for kind, w in (("crossing", (4, 0)), ("separation", (2, 2, 3, 3)),
                        ("separation", (0, 4, 0, 0)), ("open", (0, 0, 1)),
                        ("other", ())):
            self.assertFalse(verify(values, Result(kind, (0, 1, 2, 3), w)))
        self.assertFalse(verify(values, Result("crossing", (1, 1, 2, 2), (3, 1))))


if __name__ == "__main__":
    unittest.main()

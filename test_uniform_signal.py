"""Independent grid enumerations for uniform public signals."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
import unittest

from uniform_signal import uniform_optimum, uniform_plan, threshold_plan


def rows(n, total):
    if n == 1:
        yield (total,)
        return
    for a in range(total+1):
        for rest in rows(n-1, total-a):
            yield (a,)+rest


def policies(n, r, den):
    """Enumerate all matrices with equal row sums and positive column sums."""
    for mat in product(list(rows(n, den)), repeat=r):
        cols = tuple(map(sum, zip(*mat)))
        if min(cols) > 0:
            yield cols, mat


def diag_num(players, i):
    result = 0
    for h in range(len(players[0])):
        term = 1
        for mat in players:
            term *= mat[h][i]
        result += term
    return result


class TestFair(unittest.TestCase):
    def test_formula_and_realization(self):
        for n in range(1, 26):
            for r in (*range(1, 30), 2**80):
                plan = uniform_plan(n, r)
                self.assertEqual(plan.diagonal(1), (F(1, n),)*n)
                for d in (2, 3, 5):
                    self.assertEqual(min(plan.diagonal(d)), uniform_optimum(n, r, d))
        self.assertEqual(5*uniform_optimum(5, 8, 3), F(563, 800))
        self.assertEqual(3*uniform_optimum(3, 2, 3), F(7, 36))
        self.assertEqual(3*uniform_optimum(3, 3, 3), 1)
        self.assertEqual(3*uniform_optimum(3, 4, 3), F(7, 9))

    def test_asymmetric_finite_grids(self):
        # Exhaustive over *all* policies on each grid, one independent
        # matrix per agent. The chosen denominators include an optimizer.
        total = 0
        for n, r, den, d in ((3, 2, 6, 2), (3, 2, 6, 3), (3, 4, 3, 2),
                             (2, 3, 2, 4), (4, 3, 4, 2), (2, 4, 2, 3)):
            matrices = [mat for cols, mat in policies(n, r, den) if len(set(cols)) == 1]
            best = max(min(diag_num(joint, i) for i in range(n))
                       for joint in product(matrices, repeat=d))
            self.assertEqual(F(best, r*den**d), uniform_optimum(n, r, d))
            total += len(matrices)**d
        self.assertEqual(total, 360930)

    def test_nonuniform_threshold_oracle(self):
        # All 3-column matrices on each grid. A grid-aligned feasible
        # threshold has a realization on that grid by the packet proof.
        tests = 0
        for r, den in ((2, 4), (2, 6), (3, 4), (3, 5), (4, 3)):
            possible = defaultdict(set)
            for cols, mat in policies(3, r, den):
                for d in (2, 3):
                    powers = tuple(sum(row[i]**d for row in mat) for i in range(3))
                    possible[cols, d].add(powers)
            for (cols, d), scores in possible.items():
                parts = [divmod(c, den) for c in cols]
                limit = min((x//2 for s, x in parts if x), default=0)
                for t in range(limit+1):
                    goal = tuple(s*den**d + ((x-t)**d + t**d if x else 0)
                                 for s, x in parts)
                    feasible = any(all(a >= b for a, b in zip(actual, goal)) for actual in scores)
                    status, plan = threshold_plan(cols, r, F(t, den))
                    self.assertEqual(status, "feasible" if feasible else "infeasible")
                    if feasible:
                        self.assertEqual(den % plan.denominator, 0)
                        self.assertTrue(plan.report(d)["target_met"])
                    tests += 1
        self.assertEqual(tests, 732)

    def test_tickets_and_carry(self):
        for n, r in ((7, 6), (5, 8), (9, 16), (2, 8), (1, 3), (13, 4)):
            plan = uniform_plan(n, r)
            m = plan.denominator
            tickets = Counter(plan.draw(h, t) for h in range(r) for t in range(m))
            self.assertEqual(tickets, Counter({i: m*r//n for i in range(n)}))
            for row in plan.partial:
                self.assertEqual(len({i for i, x in row}), len(row))
        # Several consecutive underfull rows relay a single incoming excess.
        self.assertTrue(any(len(row) >= 2 for row in uniform_plan(7, 6).partial))

    def test_general_weights_and_search_status(self):
        weights = [18, 17, 5]
        self.assertEqual(threshold_plan(weights, 4, F(9, 100))[0], "infeasible")
        status, u = threshold_plan(weights, 4, F(1, 10))
        self.assertEqual(status, "feasible")
        self.assertEqual(u.diagonal(1), (F(18, 40), F(17, 40), F(5, 40)))
        self.assertEqual(u.denominator, 10)
        self.assertEqual(u.diagonal(3), (F(189, 500), F(1217, 4000), F(13, 800)))
        self.assertTrue(u.report(3, True)["target_met"])
        hard = [8, 7, 6, 5, 4]
        self.assertEqual(threshold_plan(hard, 2, 0, 0)[0], "inconclusive")
        self.assertEqual(threshold_plan(hard, 2, 0)[0], "feasible")
        self.assertEqual(threshold_plan([2, 1, 1], 4, 0)[1].diagonal(7),
                         (F(1, 2), F(1, 4), F(1, 4)))

    def test_invalid(self):
        u = uniform_plan(3, 2)
        for f, args in ((uniform_plan, (1, 0)), (uniform_optimum, (3, 2, 1)),
                        (threshold_plan, ([], 2)), (threshold_plan, ([1, 0], 2)),
                        (threshold_plan, ([1, 2], 2, F(1, 4))),
                        (threshold_plan, ([1, 2], 2, 0.1)), (u.row, (2,)),
                        (u.draw, (0, u.denominator)), (u.draw, (-1, 0))):
            with self.assertRaises(ValueError):
                f(*args)


if __name__ == "__main__":
    unittest.main()

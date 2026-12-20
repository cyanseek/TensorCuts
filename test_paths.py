"""Cross-check width certificates and reject deliberately damaged paths."""

from copy import deepcopy
from unittest import TestCase

from causal import certificate, design, path_data, triangular
from verify_paths import check
from first_saving import verify


class PathTests(TestCase):
    def test_all_finite_bounds(self):
        self.assertEqual(check(), (528, 172, 2008, 0))

    def test_rescaling(self):
        for b in (1, 2, 7):
            bound, plan = design(25, b, 6*b)
            self.assertEqual((bound, plan.width), (307, 307))
            self.assertTrue(verify(triangular(25), b, 6*b, plan))
        self.assertEqual(design(25, 1, 6, formula_only=True)[1].width, 308)

    def test_broken_paths(self):
        original = path_data()["25,6"]
        for invalid in range(5):
            paths = deepcopy(original)
            if invalid == 0:
                paths.pop()
            elif invalid == 1:
                paths[0].pop()
            elif invalid == 2:
                paths[1] = paths[0]
            elif invalid == 3:
                paths[0][1] = paths[0][0]
            else:
                paths[0][-1] = 26
            with self.assertRaises(ValueError):
                certificate(25, 6, 307, {"25,6": paths})

    def test_above_diagonal(self):
        for d in range(1, 33):
            low, plan = design(d, 2, 2*(d+8))
            self.assertEqual(low, d*(d+1)//2)
            self.assertEqual(plan.width, low)

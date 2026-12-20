"""Small independent oracles. No Lean or external Python packages needed."""
from itertools import product
from math import gcd, prod
import unittest

from check import analyze, audit, peel


def reference(inputs, registers, taps, common=False):
    """Enumerate boxes directly. Compute each projected subgroup using gcd."""
    best = 0
    for strides in product(*(range(b+1) for b in inputs)):
        active = [i for i, t in enumerate(strides) if t < inputs[i]]
        if common and len({strides[i] for i in active}) > 1:
            continue
        sizes = [2**w // gcd(2**w, *(row[i] * 2**strides[i] for i in active))
                 for w, row in zip(registers, taps)]
        deficit = sum(b-t for b, t in zip(inputs, strides)) - (prod(sizes).bit_length()-1)
        best = max(best, deficit)
    return best


def count_states(inputs, registers, taps):
    def encode(x):
        return tuple(sum(a*b for a, b in zip(row, x)) % 2**w
                     for w, row in zip(registers, taps))
    return len({encode(x) for x in product(*(range(2**b) for b in inputs))})


class TestCuts(unittest.TestCase):
    def test_two_by_two(self):
        checked = 0
        for a, b, c, d in product([-2, -1, 0, 1, 4], repeat=4):
            for inputs in ([1, 2], [2, 2], [3, 1]):
                for registers in ([1, 3], [2, 2], [3, 2]):
                    args = inputs, registers, [[a, b], [c, d]]
                    gap = audit(*args)["deficit_bits"]
                    self.assertEqual(gap, reference(*args))
                    if gap > 0:
                        self.assertLess(count_states(*args), 2**sum(inputs))
                    checked += 1
        self.assertEqual(checked, 5625)

    def test_mixed_beats_every_common_stride(self):
        for b in range(1, 9):
            args = [2*b, 2*b], [b, 3*b], [[0, 1], [2**b, 1]]
            self.assertEqual(reference(*args, common=True), 0)
            self.assertEqual(audit(*args)["deficit_bits"], b)
        self.assertEqual(count_states([2, 2], [1, 3], [[0, 1], [2, 1]]), 8)
        self.assertEqual(count_states([2, 2], [2, 3], [[0, 1], [2, 1]]), 16)

    def test_inconclusive_is_not_a_construction(self):
        args = [2, 2], [2, 2], [[1, 1], [1, 1]]
        self.assertEqual(analyze(*args)["result"], "inconclusive")
        self.assertEqual(count_states(*args), 4)

    def test_peeling_and_strict_boundary(self):
        args = [2, 2], [1, 3], [[0, 1], [2, 1]], [4, 4]
        r = analyze(*args, [[0, 1], [2, 0]])
        self.assertEqual(r["result"], "impossible")
        self.assertEqual(r["peeling_order"], [0, 1])
        self.assertEqual(analyze(*args, [[0, 2], [3, 0]])["result"], "inconclusive")
        self.assertIsNone(peel([1], [0], [1], [[-1]]))

    def test_large_box_and_asymmetric_bank(self):
        args = [2] * 128, [1, 3] * 64, [
            [0] * (2*k) + row + [0] * (126 - 2*k)
            for k in range(64) for row in ([0, 1], [2, 1])]
        self.assertEqual(audit(*args)["deficit_bits"], 64)
        self.assertEqual(audit([3, 2, 1], [1], [[0, 0, 0]])["deficit_bits"], 6)

    def test_malformed(self):
        for args in [([1], [0], [[0]]), ([1], [1], [[1, 2]]),
                     ([True], [1], [[0]]), ([1], [1], [[0.5]])]:
            with self.assertRaises(ValueError):
                audit(*args)


if __name__ == "__main__":
    unittest.main()

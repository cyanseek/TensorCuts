"""Finite-array checks independent of the proofs in RETRIEVAL.md."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import permutations, product
from math import exp, log, sqrt
import unittest

from retrieval import attention, attention_error, attention_weights, benchmark


def slices(words, memory):
    out = defaultdict(list)
    for word in words:
        out[memory(word)].append(word)
    return list(out.values())


def check_uniform_projection(fibers, t, widths, n):
    """Look for one assignment valid for every reachable state.

    For each state enumerate the tuples of uncovered bits. Every tuple
    must occur and have exactly the same number of preimages.
    """
    available = tuple(sorted(widths, reverse=True)[:n])
    available += (0,)*(n-len(available))
    states = 1 << (n*t-sum(available))
    for d in set(permutations(available)):
        for group in fibers:
            mult = Counter(tuple(x >> w for x, w in zip(word, d)) for word in group)
            if len(mult) != states or len(set(mult.values())) != 1:
                break
        else:
            return d
    return None


def best_score(fibers, positions):
    """Mode count for an arbitrary decoder of the requested bits."""
    return sum(max(Counter(tuple((word[i] >> j) & 1 for i, j in positions)
                           for word in group).values()) for group in fibers)


class TestRetrieval(unittest.TestCase):
    def test_exact_softmax(self):
        for n, bits, c in ((1, 2, 2), (3, 2, 2), (5, 5, 3), (8, 8, 8), (17, 4, 5)):
            dim = max(1, (n-1).bit_length())
            keys = [tuple(1 if (i >> j) & 1 else -1 for j in range(dim)) for i in range(n)]
            max_err = F(0)
            for i in range(n):
                exact = attention_weights(n, i, c)
                query = [c*log(2)*sqrt(dim)*v for v in keys[i]]
                logits = [sum(a*b for a, b in zip(query, k))/sqrt(dim) for k in keys]
                ws = [exp(z-max(logits)) for z in logits]
                for u, v in zip(ws, exact):
                    self.assertAlmostEqual(u/sum(ws), float(v), places=14)
                values = [2**bits-1]*n
                values[i] = 0
                err = attention(values, i, c)
                max_err = max(err, max_err)
                self.assertEqual(err, (2**bits-1)*(1-exact[i]))
            self.assertEqual(attention_error(n, bits, c), max_err)
        for values in product(range(8), repeat=3):
            for i in range(3):
                self.assertEqual(round(attention(values, i, 3)), values[i])

    def test_all_small_linear_memories(self):
        cases = 0
        for n, t, widths in ((3, 2, (2, 1)), (3, 2, (2, 2)), (2, 3, (3, 2))):
            words = list(product(range(1 << t), repeat=n))
            row_sets = [list(product(range(1 << e), repeat=n)) for e in widths]
            tables = [{row: [sum(x*c for x, c in zip(word, row)) % (1 << e)
                             for word in words] for row in rows}
                      for rows, e in zip(row_sets, widths)]
            for a, b in product(*tables):
                groups = defaultdict(list)
                for y, word in zip(zip(tables[0][a], tables[1][b]), words):
                    groups[y].append(word)
                matched = check_uniform_projection(groups.values(), t, widths, n)
                self.assertIsNotNone(matched)
                cases += 1
        self.assertEqual(cases, 5632)

    def test_quadratic_cache_all_low_slices(self):
        # Widths 4 and 3, low width 2, three high words of two bits.
        words = list(product(range(4), repeat=3))
        for a in words:
            def memory(u):
                x, y, z = [v+4*w for v, w in zip(a, u)]
                return ((x*y+3*z*z+7*z+2) % 16, (x*x+y*z+x*y+5*x) % 8)
            fibers = slices(words, memory)
            assigned = check_uniform_projection(fibers, 2, (2, 1), 3)
            self.assertIsNotNone(assigned)
            # Compare the mode count for every nonempty request.
            for mask in range(1, 64):
                positions = [(k//2, k % 2) for k in range(6) if (mask >> k) & 1]
                missed = sum(j >= assigned[i] for i, j in positions)
                self.assertLessEqual(best_score(fibers, positions) << missed, len(words))

    def test_sharpness_and_side_bit(self):
        result = benchmark(8, 8, 4, [8]*4)
        self.assertEqual(result["addressed_word_success"], F(17, 32))
        self.assertEqual(result["addressed_msb_success"], F(3, 4))
        self.assertEqual(result["addressed_word_mse"], F(85, 8))
        self.assertEqual(result["full_table_success"], F(1, 65536))
        self.assertEqual(result["extra_arbitrary_bits_for_perfect_retrieval"], 16)
        self.assertEqual(result["addressed_msb_success_with_one_side_bit"], F(27, 32))
        self.assertLess(result["worst_attention_error"], F(12, 1000))
        for r in range(6):
            bits = list(range(1 << r))
            # A one-bit message selects one of two predictions. Optimize
            # both freely and encode each input with the nearer one.
            errors = min(sum(min((x ^ a).bit_count(), (x ^ b).bit_count()) for x in bits)
                         for a, b in product(bits, repeat=2))
            self.assertEqual(benchmark(7, 4, 2, [4]*(7-r))[
                "addressed_msb_success_with_one_side_bit"], 1-F(errors, 7*len(bits)))

    def test_direct_storage_optima(self):
        for widths in ((), (4,), (4, 4), (4, 3, 2), (4, 4, 4, 4), (3, 2, 1)):
            words = list(product(range(4), repeat=3))
            assigned = [max(0, w-2) for w in sorted(widths, reverse=True)[:3]]
            fibers = slices(words, lambda u: tuple(x % (1 << w) for x, w in zip(u, assigned)))
            exact = sum(best_score(fibers, [(i, 0), (i, 1)]) for i in range(3))
            msb = sum(best_score(fibers, [(i, 1)]) for i in range(3))
            mse = F(0)
            for group in fibers:
                for i in range(3):
                    mean = F(sum(w[i] for w in group), len(group))
                    mse += sum((w[i]-mean)**2 for w in group)
            b = benchmark(3, 4, 2, widths)
            self.assertEqual(b["addressed_word_success"], F(exact, 3*len(words)))
            self.assertEqual(b["addressed_msb_success"], F(msb, 3*len(words)))
            self.assertEqual(b["addressed_word_mse"], mse/(3*len(words)))
            self.assertEqual(b["full_table_success"], F(len(fibers), len(words)))

    def test_outside_the_model(self):
        # A single extra bit above the Taylor cutoff admits a majority gate.
        for low in (1, 2, 3):
            words = list(product(range(1 << (low+1)), repeat=3))
            def majority(u):
                x, y, z = (v << low for v in u)
                return (x*y+x*z+y*z) % (1 << (2*low+1))
            score = sum(((majority(u) >> (2*low)) == (u[i] & 1))
                        for u in words for i in range(3))
            self.assertEqual(F(score, 3*len(words)), F(3, 4))
        # Right shift before packing stores two high nibbles in one byte.
        for x, y in product(range(256), repeat=2):
            packed = (x >> 4) | ((y >> 4) << 4)
            self.assertEqual((packed & 15, packed >> 4), (x >> 4, y >> 4))

    def test_reject_unsupported_claims(self):
        for args in ((2, 3, 2, [3]), (2, 8, 4, [9]), (2, 8, 4, [8], 1),
                     (0, 8, 4, [8]), (4, 8, 9, [8])):
            with self.assertRaises(ValueError):
                benchmark(*args)


if __name__ == "__main__":
    unittest.main()

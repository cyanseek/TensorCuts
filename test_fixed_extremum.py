"""Independent checks of the two ranks, exact optimization and certificate."""
from itertools import combinations_with_replacement
from math import comb
import unittest

from fixed_extremum import attainable, solve, verify


def binary_rank(vectors):
    basis = {}
    for bits in vectors:
        while bits:
            head = bits.bit_length()
            if head not in basis:
                basis[head] = bits
                break
            bits ^= basis[head]
    return len(basis)


def ranks(s, terms):
    """Compute the two matrix ranks over F_2 directly from symmetric tuples."""
    rows = {}
    cols = {}
    for out, term in terms:
        for i, x in enumerate(term):
            if i and term[i-1] == x:
                continue  # remove a value once, regardless of its multiplicity
            tail = term[:i]+term[i+1:]
            rows[out, tail] = rows.get((out, tail), 0) ^ (1 << x)
            cols[tail] = cols.get(tail, 0) ^ (1 << (s*out+x))
    return binary_rank(rows.values()), binary_rank(cols.values())


def lower_pair(n, h, s):
    """Build the restricted witness for h < s, including pure-form sums."""
    value, record = solve(n, h)
    if not h < s <= value:
        raise ValueError
    a, k, q, u, r = record
    sizes = [a]*k + [a-1]*u + ([r] if r else [])
    pools = {}
    for size in set(sizes):
        forms = list(combinations_with_replacement(range(size), n))
        if size == a:
            forms.sort(key=lambda x: (x[-1] == a-1, x != (a-1,)*n))
            forms = forms[:q]
        pools[size] = forms
    terms = []
    extra = s-a-q-(len(sizes)-1)
    index = a
    for output, size in enumerate(sizes):
        forms = pools[size]
        if output:
            for j in range(size):
                terms.append((output, (j,)*n+(index,)))
            index += 1
            take = min(len(forms)-1, extra)
            # Complement the sum of pure forms by omitting just (0,...,0).
            forms = [x for x in forms if x != (0,)*n][:take]
            extra -= take
        for form in forms:
            terms.append((output, form+(index,)))
            index += 1
    if extra or index != s:
        raise ArithmeticError("dimension")
    return ranks(s, terms)


def upper_pair(n, h, s):
    """Give each surviving top monomial its own output."""
    pure = [(i,)*(n+1) for i in range(s)]
    mixed = [(0,)+x for x in combinations_with_replacement(range(s), n)
             if x[0] != x[-1]]
    return ranks(s, enumerate(pure+mixed[:h-s]))


class TestFixed(unittest.TestCase):
    def test_certificate(self):
        expected = [(145604, 2489), (8377, 340), (2659, 161), (2545, 137),
                    (1892, 99), (1231, 96), (537, 96)]
        self.assertEqual([verify(n) for n in range(2, 9)], expected)

    def test_endpoints(self):
        for n in (2, 3, 4, 5, 6, 7, 8, 17, 64, 300):
            values = attainable(n, 255)
            for h, target in enumerate(values):
                value, record = solve(n, h)
                self.assertEqual(value, target, (n, h))
                if record:
                    a, k, q, u, r = record
                    self.assertLess(comb(n+a-2, n), q)
                    self.assertLessEqual(q, comb(n+a-1, n))
                    self.assertTrue(0 <= r < a-1)
                    self.assertEqual(h, q+a*k+(a-1)*u+r)
                    self.assertEqual(value, a+k*q+u*comb(n+a-2, n)+comb(n+r-1, n))

    def test_all_small_restrictions(self):
        for n in range(2, 8):
            for h in range(7, 28):
                for s in range(h+1, solve(n, h)[0]+1):
                    self.assertEqual(lower_pair(n, h, s), (s, h), (n, h, s))

    def test_lex_construction(self):
        for n in range(2, 6):
            for s in range(1, 6):
                for h in range(s, comb(s+n-1, n)+1):
                    self.assertEqual(upper_pair(n, h, s), (s, h), (n, h, s))

    def test_first_exponent(self):
        for h in range(7, 150):
            n = h-2*((h+2)//4)-1
            goal = h*h//8+2
            self.assertEqual(solve(n, h)[0], goal)
            self.assertEqual(solve(n+1, h)[0], goal)
            if n > 2:
                self.assertLess(solve(n-1, h)[0], goal)

    def test_examples(self):
        self.assertEqual(solve(2, 10000), (273106, (81, 82, 3321, 0, 37)))
        self.assertEqual([solve(n, 9)[0] for n in range(2, 6)], [11, 11, 12, 12])
        for n, h in [(1, 2), (2, -1)]:
            with self.assertRaises(ValueError):
                solve(n, h)


if __name__ == "__main__":
    unittest.main()

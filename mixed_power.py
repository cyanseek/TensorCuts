"""Mixed powers in a commutative algebra. Exact arithmetic throughout.

Labels (0, alpha) are monomials of positive degree at most n.
Labels (j, beta) with j>0 are vectors in the j-th dual module.
Both alpha and beta are sorted tuples of variable indices with repetition.
None is the zero product, distinct from every label.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import comb


def monomials(r, k):
    return combinations_with_replacement(range(r), k)


def basis(n, r, copies):
    """The full nonunital algebra, followed by the degree-one subspace."""
    if n < 2 or r < 1 or copies < 1:
        raise ValueError("need n >= 2 and positive r and copies")
    full = [(0, a) for k in range(1, n + 1) for a in monomials(r, k)]
    full.extend((j, b) for j in range(1, copies + 1)
                for k in range(n + 1) for b in monomials(r, k))
    first = [(j, b) for j, b in full if len(b) == (n if j else 1)]
    return full, first


def multiply(n, x, y):
    if x is None or y is None:
        return None
    j, a = x
    k, b = y
    if j:
        if k:
            return None
        return multiply(n, y, x)
    if k == 0:
        return (0, tuple(sorted(a + b))) if len(a) + len(b) <= n else None
    rest = list(b)
    for i in a:
        if i not in rest:
            return None
        rest.remove(i)
    return k, tuple(rest)


def check(n, r, copies, *, associative=True):
    """Compute V^n by multiplication and exhibit a unit minor on V.

    Every basis product is zero or one basis vector. Thus taking a set
    of the nonzero products computes a basis over every field.
    """
    full, v = basis(n, r, copies)
    elements = [None] + full
    table = {(a, b): multiply(n, a, b) for a, b in product(elements, repeat=2)}
    if not set(table.values()) <= set(elements):
        raise ArithmeticError("closure")
    if any(c != table[b, a] for (a, b), c in table.items()):
        raise ArithmeticError("commutativity")
    if associative:
        for a, b, c in product(full, repeat=3):
            if table[table[a, b], c] != table[a, table[b, c]]:
                raise ArithmeticError(("associativity", a, b, c))
    level = set(v)
    for _ in range(1, n):
        level = {table[a, b] for a in level for b in v} - {None}
    # Columns are elements of V. A row fixes an element of V^n and
    # an output coordinate. Select rows that read exactly one column.
    isolated = set()
    for a in level:
        freq = Counter(table[a, b] for b in v)
        isolated.update(b for b in v if table[a, b] is not None
                        and freq[table[a, b]] == 1)
    length = comb(r + n - 1, n)
    if isolated != set(v) or (len(v), len(level)) != (r + copies * length, length + copies * r):
        raise ArithmeticError("annihilator or dimension")
    return len(full), len(v), len(level)


def ratio(n, a):
    """Maximum of min(a, binom(c+n-1,n))/c over positive integer c."""
    if n < 2 or a < 0:
        raise ValueError
    c = 1
    while comb(c+n-1, n) < a:
        c += 1
    # The binomial divided by c is increasing, a/c is decreasing.
    return max(Fraction(a, c), Fraction(comb(c+n-2, n), c-1) if c > 1 else 0)


def bounds(n, h):
    """Lower and upper bounds at exactly h. Intended for moderate h."""
    if n < 2 or h < 0:
        raise ValueError
    lower = h  # direct sum of h one-dimensional examples
    r = 1
    while (a := comb(r+n-1, n)) + r <= h:
        copies, leftover = divmod(h-a, r)
        lower = max(lower, r + copies*a + leftover)
        r += 1
    upper = h + int(max((h-a)*ratio(n, a) for a in range(h+1)))
    return lower, upper


if __name__ == "__main__":
    for n, r, copies in [(2, 2, 2), (3, 2, 2), (4, 3, 2)]:
        print("n, r, copies", (n, r, copies), "algebra, V, V^n", check(n, r, copies))
    for h in (7, 100, 1000, 10000):
        print("n=2, h", h, "lower, upper", bounds(2, h))

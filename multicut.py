"""Exact finite tests for lookup with three pairs of terminals.

The small example evaluates a particular table. The larger bounds use
only rational comparisons applied to the price theorem in MULTICUT.md.
"""

from fractions import Fraction as Q
from itertools import combinations, count, product
from math import isqrt


def primes():
    for x in count(2):
        if all(x % t for t in range(2, isqrt(x) + 1)):
            yield x


def scores(d=2, k=3, omit_direct=False):
    """Use successive prime entries in the two factors of each product.

    Addresses alternate query and candidate coordinates. A bank selects
    one coordinate per pair and sends the other to the other factor.
    """
    if d < 1 or k < 1:
        raise ValueError("empty alphabet or no fields")
    source = primes()
    labels = tuple(product(range(d), repeat=k))
    table = dict.fromkeys(product(range(d), repeat=2*k), 0)
    for choices in product((0, 1), repeat=k-1):
        if omit_direct and not any(choices):
            continue
        first = (0,) + choices
        for _ in range(d):
            left = {a: next(source) for a in labels}
            right = {a: next(source) for a in labels}
            for t in table:
                u = tuple(t[2*i+b] for i, b in enumerate(first))
                v = tuple(t[2*i+1-b] for i, b in enumerate(first))
                table[t] += left[u] * right[v]
    return table


def determinant(rows):
    """Fraction-free elimination with row swaps."""
    a = [list(row) for row in rows]
    n = len(a)
    if any(len(row) != n for row in a):
        raise ValueError("non-square minor")
    if not n:
        return 1
    prev = sign = 1
    for i in range(n-1):
        pivot = next((j for j in range(i, n) if a[j][i]), None)
        if pivot is None:
            return 0
        if pivot != i:
            a[i], a[pivot] = a[pivot], a[i]
            sign *= -1
        for j in range(i+1, n):
            for h in range(i+1, n):
                val = a[i][i]*a[j][h] - a[j][i]*a[i][h]
                a[j][h], rem = divmod(val, prev)
                if rem:
                    raise ArithmeticError("inexact division")
        prev = a[i][i]
    return sign*a[-1][-1]


def check_minors(table, d=2, k=3):
    """Test every square minor on which the target determinant is nonzero."""
    if d < 1 or k < 1:
        raise ValueError("empty alphabet or no fields")
    rows_checked = [0]*(k+1)
    for mask in range(1, (1 << (2*k))-1, 2):
        # Pin the first terminal to the left to quotient by complementation.
        left = tuple((mask >> i) & 1 for i in range(2*k))
        split = [i for i in range(k) if left[2*i] != left[2*i+1]]
        groups = {}
        for a in product(range(d), repeat=k):
            tag = tuple(a[i] for i in split)
            groups.setdefault(tag, []).append(tuple(x for x in a for _ in range(2)))
        for n in range(1, len(groups)+1):
            for tags in combinations(groups, n):
                # A target minor of nonzero determinant picks one matched
                # row/column per selected block, up to permutations.
                for matches in product(*(groups[tag] for tag in tags)):
                    sub = [[table[tuple(u if b else v for b, u, v in zip(left, x, y))]
                            for y in matches] for x in matches]
                    if not determinant(sub):
                        raise ArithmeticError(("lost target minor", mask, tags, matches))
                    rows_checked[len(split)] += 1
    return tuple(rows_checked)


def binary_misses(table):
    return sum(value % 2 != int(t[::2] == t[1::2]) for t, value in table.items())


def price_bound(n, b=0, q=1):
    """For four widths <= 2^(3n/2), compare a price bound with error 1/16."""
    if n < 1 or b < 0 or q < 1:
        raise ValueError("require n, q positive and b nonnegative")
    # The internal points are +/- (s1,s2,s3)/16. Each outer length
    # is sqrt(227)/16. A central link has length 2 sqrt(3)/16.
    p, r = Q(15067, 1000), Q(17321, 10000)
    if not (p*p > 227 and r*r > 3):
        raise ArithmeticError("incorrect upper square roots")
    saving = 6 - (6*p + 3*r)/16
    if not (saving > Q(1, 40) and 3**5 < 2**8 and Q(19, 16)**4 < 2):
        raise ArithmeticError("failed price or entropy comparison")
    # Selector cost <= 6. Threshold comparison uses only the rational 1/40.
    gap = Q(n, 40) - 12
    theta = Q(q, b+q) - Q(1, 4)
    return dict(bits=n, width_exponent=Q(3, 2), gap_above=gap,
                exact_ruled_out=gap >= 0,
                error_above_one_sixteenth=theta > 0 and theta*gap >= Q(48, 5))


def missing_bound(n, b=0, q=1):
    """Three remaining banks at exponent 9/5, on a regular hexagon."""
    if n < 1 or b < 0 or q < 1:
        raise ValueError("require n, q positive and b nonnegative")
    # With hubs at radius 1/8: two spokes 7/8, four sqrt(57)/8.
    # One internal link has length 1/4. The selector costs 3 per bit.
    p = Q(151, 20)
    saving = 6 - (2*Q(7, 8) + p/2 + Q(9, 20))
    if not (p*p > 57 and saving == Q(1, 40)
            and 3**5 < 2**8 and Q(19, 16)**4 < 2):
        raise ArithmeticError("failed hexagon or entropy comparison")
    gap = Q(n, 40) - Q(24, 5)
    theta = Q(q, b+q) - Q(1, 4)
    return dict(bits=n, width_exponent=Q(9, 5), gap_above=gap,
                exact_ruled_out=gap >= 0,
                error_above_one_sixteenth=theta > 0 and theta*gap >= Q(24, 5))


def three_fields(special_sq, common_sq):
    """Classify one exceptional bank and three equal banks by squared caps."""
    a, c = Q(special_sq), Q(common_sq)
    if min(a, c) < 0:
        raise ValueError("negative squared cap")
    if a >= 9:
        return "one bank", None
    if a + 3*c >= 12:
        # Spend only the requested special width, shrink the common caps.
        y = (12-a)/3
        return "integer crossing", ((a+y)/2-1, y-1, y)
    # Unit-vector Gram matrix with all three correlations z.
    z = ((a-3)/6 + min(Q(1), (3-c)/2))/2
    if not (-Q(1, 2) < z < 1 and 3+6*z > a and 3-2*z > c):
        raise ArithmeticError("invalid separating Gram matrix")
    return "error tends to one", z


if __name__ == "__main__":
    values = scores(omit_direct=True)
    print("nonzero target minors by number of split pairs:", check_minors(values))
    print("incorrect scores modulo two:", binary_misses(values), "of", len(values))
    print(missing_bound(256))
    print(missing_bound(1024, 1, 1))
    print(price_bound(512))
    print(price_bound(2048, 1, 1))
    print("one missing, three at exponent 2:", three_fields(0, 4))
    print("four at exponent 3/2:", three_fields(Q(9, 4), Q(9, 4)))

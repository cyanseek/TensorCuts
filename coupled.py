"""Check a three-field retrieval profile by exact rational arithmetic.

Input: four nonnegative width exponents on +++, ++-, +-+, +--.
A separation certifies a modular obstruction under the published precision
hypothesis. A crossing certifies an integer exponent allocation. An open
case certifies failure of both methods, without deciding retrieval.
"""

from argparse import ArgumentParser
from fractions import Fraction as Q
from typing import NamedTuple


class Result(NamedTuple):
    kind: str
    order: tuple
    witness: tuple


ORDERS = ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2))
ZERO = Q(0)
FOUR = Q(4)


def caps(values):
    x = tuple(map(Q, values))
    if len(x) != 4 or min(x) < 0:
        raise ValueError("provide four nonnegative exponents")
    return x


def capacity(a, b):
    """Largest squared intermediate exponent for this final pair."""
    a, b = Q(a), Q(b)
    return max(max(ZERO, a-1, b-1)**2, (a*a+b*b)/2-1)


def pairings(values):
    x = caps(values)
    for order in ORDERS:
        a, b, c, d = (x[i] for i in order)
        yield order, capacity(a, b), capacity(c, d)


def fits(z, a, b):
    """Check the available operations directly."""
    return z == 0 or (a >= 1 and (a-1)**2 >= z) or (
        b >= 1 and (b-1)**2 >= z) or a*a+b*b >= 2*(z+1)


def verify(values, result):
    """No minimization here. Check a schedule, a Gram witness or a dual."""
    x = caps(values)
    kind, order, w = result
    if tuple(sorted(order)) != (0, 1, 2, 3):
        return False
    a, b, c, d = (x[i] for i in order)
    if kind == "crossing" and len(w) == 2:
        u, v = map(Q, w)
        return (min(u, v) >= 0 and u+v == 4 and
                fits(u, a, b) and fits(v, c, d))
    A, B, C, D = (t*t for t in (a, b, c, d))
    if kind == "separation" and len(w) == 4:
        u, v, r, s = map(Q, w)
        return (min(u, v) > 0 and u+v == 4 and
                r*r/(4*u)+s*s/(4*v) <= 1 and
                u+1+r > A and u+1-r > B and v+1+s > C and v+1-s > D)
    if kind == "open" and len(w) == 3:
        alpha, beta, k = map(Q, w)
        p, q = k-alpha*alpha, k-beta*beta
        return (p >= abs(alpha) and q >= abs(beta) and p+q > 0 and
                (p+alpha)*A+(p-alpha)*B+(q+beta)*C+(q-beta)*D >=
                2*(p+q+4*k+1) and
                all(l+r < 4 for _, l, r in pairings(x)))
    return False


def decide(values):
    x = caps(values)
    for order, l, r in pairings(x):
        if l+r >= 4:
            u = min(FOUR, l)
            return Result("crossing", order, (u, 4-u))

    order = tuple(sorted(range(4), key=lambda i: -x[i]))
    A, B, C, D = (x[i]**2 for i in order)
    lo = max(ZERO, (A+B)/2-1)
    hi = min(FOUR, 5-(C+D)/2)
    P, R = max(ZERO, A-1), max(ZERO, C-1)
    peak = 4*P/(P+R) if P+R else Q(2)
    u = min(hi, max(lo, peak))
    v = 4-u
    alpha = max(ZERO, P-u)/(2*u) if u else ZERO
    beta = max(ZERO, R-v)/(2*v) if v else ZERO
    if u*alpha**2+v*beta**2 >= 1:
        k = max(alpha**2+alpha, beta**2+beta)
        return Result("open", order, (alpha, beta, k))

    # Approach a possibly excluded endpoint from the interior.
    eps = Q(1, 2)
    while True:
        m = u*(1-eps) + ((lo+hi)/2)*eps
        n = 4-m
        r = max(ZERO, P-m)+eps
        s = max(ZERO, R-n)+eps
        # The interval for r or s can shrink at the same speed as eps.
        r = min(r, (max(ZERO, P-m)+m+1-B)/2)
        s = min(s, (max(ZERO, R-n)+n+1-D)/2)
        result = Result("separation", order, (m, n, r, s))
        if verify(x, result):
            return result
        eps /= 2


def compare(values):
    result = decide(values)
    if not verify(values, result):
        raise ArithmeticError("certificate rejected")
    print("exponents:", *values)
    print("paired capacities:", *(l+r for _, l, r in pairings(values)))
    print(result.kind, "order", *result.order, "witness", *result.witness)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("exponents", nargs="*", type=Q)
    args = parser.parse_args()
    if args.exponents:
        compare(args.exponents)
    else:
        for t in ((22, 22, 13, 5), (22, 22, 14, 5), (26, 17, 14, 6)):
            compare([Q(i, 10) for i in t])

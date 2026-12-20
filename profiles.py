"""Rational certificates for four independent width budgets.

Input entries are exponents, in the order +++, ++-, +-+, +--.
Squared exponents are used internally. Only the arithmetic of the
comparison and the allocation is checked here.
"""

from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import product


SIGNS = tuple((1, x, y) for x, y in product((1, -1), repeat=2))


def caps(values):
    a = tuple(map(Q, values))
    if len(a) != 4 or min(a) < 1:
        raise ValueError("provide four exponents, each at least one")
    return tuple(x*x for x in a)


def split(x, y, target):
    """Two subcaps >= 1 of precise sum target."""
    left = min(x, target-1)
    if not (1 <= left and 1 <= target-left <= y):
        raise ArithmeticError("unachievable split")
    return left, target-left


def profile(values):
    a, b, c, d = caps(values)
    gap = 12-a-b-c-d
    if gap > 0:
        return "separation", tuple((t-1+gap/4)/8 for t in (a, b, c, d))
    u = min(Q(4), (a+b)/2-1)
    v = 4-u
    return "crossing", (u, v, *split(a, b, 2*(u+1)), *split(c, d, 2*(v+1)))


def verify(values, result):
    """Use actual inner products of sign patterns, or check every split."""
    budget = caps(values)
    mode, cert = result
    if mode == "separation":
        if len(cert) != 4 or min(cert) < 0 or sum(cert) != 1:
            return False
        for s, cap in zip(SIGNS, budget):
            energy = sum(t*sum(a*b for a, b in zip(s, r))**2
                         for t, r in zip(cert, SIGNS))
            if energy <= cap:
                return False
        return True
    if mode != "crossing" or len(cert) != 6:
        return False
    u, v, x, y, z, t = cert
    return (u >= 0 and v >= 0 and u+v == 4 and
            x+y == 2*(u+1) and z+t == 2*(v+1) and
            all(1 <= r <= cap for r, cap in zip((x, y, z, t), budget)))


def low_cap_example(h):
    """Return squared caps, with the last exponent just below one."""
    h = Q(h)
    if not (0 < h < Q(1, 2)):
        raise ValueError("use 0 < h < 1/2")
    a = 5-h*h
    c = (1+h)**2
    d = (1-2*h)**2
    u, v = 4-h*h, h*h
    if not (0 < v < u and u+v == 4 and a == u+1 and 2*a+c+d < 12):
        raise ArithmeticError("invalid counterexample")
    # The v branch enumerates its labels and the last field, exponents h, 1.
    return a, a, c, d


def compare(values):
    mode, cert = profile(values)
    if not verify(values, (mode, cert)):
        raise ArithmeticError("certificate rejected")
    print("exponents:", " ".join(map(str, values)))
    print("sum of squares:", sum(caps(values)))
    print(mode + ":", " ".join(map(str, cert)))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("exponents", nargs="*", type=Q)
    args = parser.parse_args()
    if args.exponents:
        compare(args.exponents)
    else:
        compare([Q(i, 16) for i in (25, 26, 27, 32)])
        compare([Q(i, 16) for i in (23, 24, 31, 32)])
        print("below the floor, squared caps:", *low_cap_example("1/4"))

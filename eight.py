"""Exact certificates for a fixed seven-crossing tree. Standard library only."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import isqrt

from recross import SEED, Fork, boundary, check, products, score


def residual_sign(b):
    """Sign of the last squared slack at the limiting widths, with exact rationals."""
    if not isinstance(b, Q) or not Q(1688, 1000) <= b <= Q(17, 10):
        raise ValueError("use a Fraction between 1.688 and 1.700")
    a, c = Q(13, 5), Q(7, 5)
    u2 = 5 - (a*a+b*b)/2
    v2 = 2*(1+u2)-c*c
    w2 = 2*(1+v2)-(a-1)**2
    # Residual = X - sqrt(Y) - sqrt(Z). Check signs before squaring twice.
    x = 3*c*c + b*b + 4*w2 - 4*v2
    y, z = 64*c*c*u2, 16*b*b*w2
    if x <= 0 or x*x < y+z:
        return -1
    diff = (x*x-y-z)**2 - 4*y*z
    return (diff > 0) - (diff < 0)


def certificate(scale=10000, numerator=16967):
    """Keep one unit of slack below each target exponent times scale."""
    if type(scale) is not int or scale < 10000 or scale % 5:
        raise ValueError("use an integer scale divisible by five, at least 10000")
    if type(numerator) is not int or residual_sign(Q(numerator, scale)) <= 0:
        raise ValueError("target outside the strict feasibility interval")
    a, b, c = 13*scale//5-1, numerator-1, 7*scale//5-1
    r = isqrt((a*a+b*b-1)//2-scale*scale)
    u = isqrt(4*scale*scale-r*r)+1
    v = isqrt(2*(scale*scale+u*u)-c*c)+1
    w = isqrt(2*(scale*scale+v*v)-(a-scale)**2)+1
    j = isqrt(2*(u*u+v*v)-(c-u)**2)+1
    plan = Fork(0, 1, r, u,
                Fork(2, 5, a, b, 682, 410),
                Fork(2, 5, c, v, 678,
                     Fork(3, 8, w, a-scale,
                          Fork(0, 8, a-scale, w, 11882,
                               Fork(5, 8, c-u, j, 20134,
                                    Fork(7, 17, c-2*u, b-2*w, 167590, 107866))),
                          1642)))
    seed = tuple(e._replace(w=scale) for e in SEED)
    # A positive real slack may still be lost at a coarse integer scale.
    slacks, leaves = check(plan, {42: a, 26: b, 38: c}, seed=seed)
    return plan, slacks, leaves


def binary_demo(leaves):
    """Use two labels on each wire to check the identities, independently of exponents."""
    terms = [term for leaf in leaves for term in products(leaf)]
    for z in product(range(2), repeat=6):
        if sum(score(t, z) for t in terms) != int(z[::2] == z[1::2]):
            raise ArithmeticError("wrong equality table")
    return Counter(t[0] for t in terms)


if __name__ == "__main__":
    for b in (Q("1.69630665"), Q("1.69630666")):
        print("residual sign", b, residual_sign(b))
    for scale, numerator in [(10000, 16967), (10**8, 169630700)]:
        plan, slacks, leaves = certificate(scale, numerator)
        print("second exponent", Q(numerator, scale), "slacks", slacks)
        for mask, edges, _ in leaves:
            ids = boundary(mask, edges)
            print(mask, mask % 64, ids, sum(edges[i].w for i in ids))
        if scale == 10000:
            print("binary products", binary_demo(leaves), "all 64 inputs verified")

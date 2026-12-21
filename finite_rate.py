"""Rational arithmetic for the finite three-bank gain bound.

The geometric and two-error inequalities used as inputs are derived
in RATE.md and MULTICUT.md. No large score table is allocated.
"""

from fractions import Fraction as Q
from math import isqrt


def gain_bits(n):
    """Prove gain < 2**(-m) at width d**(9/5) and b <= q.

    Return None when this particular estimate gives no positive bit.
    """
    if not isinstance(n, int) or n < 1:
        raise ValueError("n must be a positive integer")
    # m + 8 + sqrt(234*n) < n/5, with a strict inequality.
    m = (n-isqrt(25*234*n)-1)//5-8
    return m if m > 0 else None


def verify(n, m):
    if not isinstance(n, int) or not isinstance(m, int) or min(n, m) < 1:
        return False
    # p = 512 copies. The compiled ratio of fractional to integer bits
    # is at most 3 on both sides of the one-bit case distinction.
    inverse_t = 1 + 512*3
    u_bound = 6*inverse_t*Q(15, 16)**256
    if not (u_bound < Q(1, 64) and 3*inverse_t < 2**13):
        return False
    ceiling = 9 + Q(14)/(1-Q(1, 64))
    if ceiling >= 24:
        return False
    gap = Q(1, 5)-Q(m+8, n)
    return gap > 0 and n*gap*gap/9 - 2 > 24


if __name__ == "__main__":
    for n in (4096, 8192, 10000, 16384, 65536):
        m = gain_bits(n)
        if m is None:
            print(n, "no positive bound from this estimate")
        elif verify(n, m) and not verify(n, m+1):
            print(n, "squared-error gain strictly below 2^(-%d)" % m)
        else:
            raise ArithmeticError("inconsistent gain certificate")

"""Dimension-only certificates for a bounded joint query law.

Fractions are exact.  The bit factor uses an upper interval endpoint
for log(2), never a floating-point logarithm or optimizer.
"""

import argparse
from fractions import Fraction
from math import isqrt


def _nat(name, n, *, positive=False):
    if type(n) is not int or n < int(positive):
        which = "positive" if positive else "nonnegative"
        raise ValueError(f"{name} must be a {which} integer")


def _rational(x):
    if type(x) not in (int, Fraction):
        raise ValueError("use an integer or Fraction for the probability cap")
    return Fraction(x)


def log_two_interval(terms=16):
    """Bound 2 atanh(1/3) by summing the series and a geometric tail."""
    _nat("terms", terms, positive=True)
    lower = sum(Fraction(2, (2*k + 1) * 3**(2*k + 1)) for k in range(terms))
    tail = Fraction(2, (2*terms + 1) * 3**(2*terms + 1)) * Fraction(9, 8)
    return lower, lower + tail


def bit_price(b, q, terms=16):
    """Upper bound for 4(b+q)ln(2)/(1+4(q-1)ln(2))."""
    _nat("b", b)
    _nat("q", q, positive=True)
    _, u = log_two_interval(terms)
    return 4 * (b + q) * u / (1 + 4 * (q - 1) * u)


def best_block(d, m, v):
    """Minimize m/t + v*t exactly for integral 1 <= t <= d."""
    _nat("d", d, positive=True)
    _nat("m", m)
    _nat("v", v)
    if v == 0:
        return d
    k = min(d, max(1, isqrt(m // v)))
    return min((k, min(d, k + 1)), key=lambda t: Fraction(m, t) + v*t)


def gain_cap(d, m, v, b, q, cap=1, terms=16):
    """Return t and an upper bound for 1 minus the expected squared loss.

    The joint law must have each probability <= cap/d**2. The bound is
    uniform over all admissible tables with the stated two width caps.
    """
    cap = _rational(cap)
    if cap < 1:
        raise ValueError("cap must be at least one for a probability law")
    t = best_block(d, m, v)
    bound = cap * bit_price(b, q, terms) * Fraction(m + v*t*t, d*t)
    return t, min(Fraction(1), bound)


def screened_cap(d, retained, v, rank, b, q, terms=16):
    """Bound gain on a uniform mask, with a supplied valid lift-rank cap."""
    _nat("d", d, positive=True)
    _nat("v", v)
    _nat("rank", rank, positive=True)
    _nat("retained", retained, positive=True)
    if retained > d*d:
        raise ValueError("too many retained queries")
    return min(Fraction(1), bit_price(b, q, terms) * Fraction(v*rank, retained))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name, default in (("d", 65536), ("m", 65536), ("v", 4),
                          ("b", 1), ("q", 1), ("terms", 16)):
        parser.add_argument("--" + name, type=int, default=default)
    parser.add_argument("--cap", type=Fraction, default=Fraction(2))
    args = parser.parse_args()
    try:
        t, bound = gain_cap(**vars(args))
    except ValueError as exc:
        parser.error(str(exc))
    print("first labels per block:", t)
    print("gain <=", bound)
    print("loss >=", 1 - bound)
    print("loss lower bound, rounded down to millionths:",
          (1 - bound) * 10**6 // 1)


if __name__ == "__main__":
    main()

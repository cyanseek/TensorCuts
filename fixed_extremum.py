"""Exact mixed-power extrema and the finite proof in FIXED.md.

Only integers are used. 'solve' uses the endpoint formula. The finite
certificate uses a separate unbounded knapsack for every lower bound.
"""
from functools import lru_cache
from math import comb


def solve(n, h):
    """Return (maximum s, (a, k, q, u, r)) or (h, None) on the baseline.

    Use k copies on a variables, u on a-1 variables, and one on r
    variables if r > 0. The common space of scalar forms has dimension q.
    """
    if n < 2 or h < 0:
        raise ValueError("need n >= 2 and h >= 0")
    best = (h, None)
    a = 2
    while True:
        b = a - 1
        small = comb(b+n-1, n)
        if small + a + 1 > h:
            return best
        full = comb(a+n-1, n)
        for k in range(1, (h-small-1)//a+1):
            # T = h - k*a - q, with small < q <= full.
            lo = max(0, h-k*a-full)
            hi = h-k*a-small-1
            for total in (lo, hi, ((lo+b-1)//b)*b, (hi//b)*b):
                if not lo <= total <= hi:
                    continue
                u, r = divmod(total, b)
                q = h-k*a-total
                value = a + k*q + u*small + comb(r+n-1, n)
                if value > best[0]:
                    best = value, (a, k, q, u, r)
        a += 1


def knapsack(n, q, limit):
    """Compute a(q) and all f_q up to limit by increasing part size."""
    if n < 2 or q < 2 or limit < 0:
        raise ValueError
    values = [0]*(limit+1)
    i = 0
    while True:
        i += 1
        gain = min(comb(n+i-1, n), q)
        for x in range(i, limit+1):
            values[x] = max(values[x], gain+values[x-i])
        if gain == q:
            return i, values


def attainable(n, limit):
    """Evaluate the right side of the theorem directly for 0 <= h <= limit."""
    lower = list(range(limit+1))
    for q in range(2, limit):
        a, table = knapsack(n, q, limit)
        for h in range(q+a, limit+1):
            lower[h] = max(lower[h], a+q+table[h-q-a])
    return lower


def verify(n):
    """Check the finite upper bound. Row 8 handles every exponent >= 8."""
    if not 2 <= n <= 8:
        raise ValueError
    limit = 255
    lower = attainable(n, limit)

    @lru_cache(None)
    def paired(c, q, t, d):
        # Total first cost t, second cost at most d. We even allow u > q.
        if t == 0:
            return 0
        result = 0
        for j in range(1, min(t, c)+1):
            forms = min(q, comb(n+j-1, n))
            per_form = comb(n+j-2, n-1)
            if n == 8 and j >= 2:
                # Uniform upper bound after the min with c-j, for n >= 8.
                per_form = c
            for u in range(d+1):
                gain = forms + min(c-j, u*per_form)
                result = max(result, gain+paired(c, q, t-j, d-u))
        return result

    tested = refined = 0
    for q in range(2, 19):
        a, table = knapsack(n, q, limit)
        if q > 3*a:
            continue
        for h in range(q+a, limit+1):  # h here is H-e
            for t in range(h-q-a+1):
                m = q+table[t]
                if m+h <= lower[h]:
                    continue
                for c in range(a, h-q-t+1):
                    d = h-q-t-c
                    tested += 1
                    if m+2*c+d <= lower[h]:
                        continue
                    refined += 1
                    upper = q+c+paired(c, q, t, d)
                    if upper > lower[h]:
                        raise ArithmeticError((n, h, q, t, c, d, upper, lower[h]))
    paired.cache_clear()
    return tested, refined


if __name__ == "__main__":
    for degree in range(2, 9):
        print("row, second bound, paired bound", degree, *verify(degree))
    for degree in (2, 3, 4):
        print("n, h, maximum and witness", degree, 10000, solve(degree, 10000))

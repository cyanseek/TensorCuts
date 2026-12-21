"""Real composition via a square-zero extension of a graded product.

The parameter h is the number of lift steps, so k = 2**h. A fixed term
can be queried without materializing either input or the output array.
"""
from functools import lru_cache
from math import isqrt

from real_tower import Tower, add, modulus


def dimensions(h):
    """Return log2(q), log2(N), log2(number of forms) at a full level."""
    if h < 0:
        raise ValueError("expected h >= 0")
    k = 1 << h
    s = 2*k+1
    m = s*(k+1)
    return s, m, 2*m-s


def level(m):
    """The greatest full level that fits in m bits."""
    if m < 6:
        raise ValueError("expected m >= 6")
    h = 0
    while dimensions(h+1)[1] <= m:
        h += 1
    return h


def bound(n):
    """Return h and the padded number of forms from the all-size proof."""
    if n < 32:
        raise ValueError("expected n >= 32")
    m = n.bit_length()
    h = level(m)
    return h, 1 << (2*m-dimensions(h)[0])


class Lift(Tower):
    """Reuse only the base field arithmetic, signs and index pairing.

    At depth h the old exponential state is replaced by k field elements.
    The irreducible-polynomial search from real_tower is for small demos.
    """

    def __init__(self, h):
        self.s, self.m, self.log_forms = dimensions(h)
        self.h = h
        self.k = self.width = 1 << h
        self.q = 1 << self.s
        self.poly = modulus(self.s)
        self._twist = lru_cache(maxsize=4096)(self._twist)

    def _twist(self, i, x):
        for _ in range((2*i) % self.s):
            x = self.sq(x)
        return x

    def product(self, i, stride, x, y):
        """Multiply in the successive extensions, using a binary mask per slot.

        The slot a has offset a*stride. A repeated square-zero factor kills
        a term. Disjoint masks combine by bitwise OR.
        """
        z = [0]*len(x)
        for a, v in enumerate(x):
            for b, w in enumerate(y):
                if not a & b:
                    z[a | b] ^= self.mul(v, self._twist(i+a*stride, w))
        return tuple(z)

    def read(self, x, u):
        """Return (D_x(u), W(x)), with W the square of the final reading."""
        if len(x) != self.width or any(not 0 <= t < self.q for t in (*x, u)):
            raise ValueError("expected a valid tail and direction")
        # Read the state upwards, retaining the first components.
        stages = []
        f = tuple(x)
        b = 1
        while b < self.k:
            a, c = f[::2], f[1::2]
            stages.append((b, a))
            f = add(c, self.product(b, 2*b, a, a))
            b *= 2
        # Pass the direction downwards through the same stages.
        d = (u,)
        for b, a in reversed(stages):
            high = add(self.product(1, 2*b, d, a), self.product(b, 2*b, a, d))
            d = tuple(z for pair in zip(d, high, strict=True) for z in pair)
        return d, self.sq(f[0])


def check_level(h):
    """Check all directions through level 2 and a deterministic subset later."""
    t = Lift(h)
    if h <= 2:
        directions = range(1, t.q)
    else:
        directions = [1 << i for i in range(t.s)] + [t.q-1, 3, 17, 43, 97]
    total = 0
    for x in [(0,)*t.width, tuple((31*i*i+7*i+5) % t.q for i in range(t.width))]:
        basis = [t.read(x, 1 << i)[0] for i in range(t.s)]
        w = t.read(x, 0)[1]
        for u in directions:
            d, w1 = t.read(x, u)
            back, w2 = t.read(add(x, d), u)
            expected = (0,)*t.width
            for i, direction in enumerate(basis):
                if u & (1 << i):
                    expected = add(expected, direction)
            # Direct evaluation of H_k, independent of the graded product.
            power = 1
            for _ in range(t.k):
                power = t.mul(u, t.sq(t.sq(power)))
            jump = t.sq(power)
            if (d != expected or back != d or w1 != w or w1 ^ w2 != jump or
                    t.mul(u, t.mul(t.sq(jump), jump)) != 1 or
                    t.product_sign(u, w1) != -t.product_sign(u, w2)):
                raise ArithmeticError((h, x, u))
            total += 1
    return total


if __name__ == "__main__":
    print("h  k  log2(q)  log2(N)  log2(forms)  checked edges")
    for height in range(4):
        print(height, 1 << height, *dimensions(height), check_level(height))
    n = 1 << 999
    h, count = bound(n)
    print("For n = 2^999, h =", h, "and log2(forms) =", count.bit_length()-1)
    print("All-size inequality holds:", count << isqrt(n.bit_length()//2) <= 2*n*n)

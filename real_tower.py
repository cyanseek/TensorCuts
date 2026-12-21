"""Real composition by noncommuting binary shifts. Standard library only."""
from functools import lru_cache


def parameters(k):
    """Return log2(q), log2(N), log2(number of forms), and the HR block size."""
    if k < 1:
        raise ValueError("k must be positive")
    s = 2*k + 1
    m = s << k
    return s, m, 2*m-s, 8*(m//4) + (1 << (m % 4))


def add(x, y):
    return tuple(a ^ b for a, b in zip(x, y, strict=True))


def remainder(f, g):
    while f.bit_length() >= g.bit_length():
        f ^= g << (f.bit_length()-g.bit_length())
    return f


@lru_cache(maxsize=None)
def modulus(s):
    """Find a binary irreducible polynomial by checking all small factors."""
    for f in range((1 << s)+1, 2 << s, 2):
        if all(remainder(f, g) for g in range(3, 2 << (s//2), 2)):
            return f
    raise ArithmeticError(s)


class Tower:
    """Tuples describe the tail X. One extra field coordinate gives K x X."""

    def __init__(self, k):
        self.k = k
        self.s, self.m, self.log_forms, self.rho = parameters(k)
        self.q = 1 << self.s
        self.poly = modulus(self.s)
        self.width = (1 << k)-1

    def mul(self, a, b):
        c = 0
        while b:
            if b & 1:
                c ^= a
            a <<= 1
            b >>= 1
            if a >= self.q:
                a ^= self.poly
        return c

    def sq(self, a):
        return self.mul(a, a)

    def root(self, a):
        for _ in range(self.s-1):
            a = self.sq(a)
        return a

    def trace(self, a):
        t = 0
        for _ in range(self.s):
            t ^= a
            a = self.sq(a)
        if t not in (0, 1):
            raise ArithmeticError(t)
        return t

    def _device(self, j, x, y, u, v):
        """Return the two displacements and current observable, before moving."""
        if j == 0:
            return (), (v,), y[0]
        n = 1 << (j-1)
        prefix, shared = x[:n-1], x[n-1:]
        dx, da, a = self._device(j-1, prefix, shared, u, self.root(u))
        _, db, b = self._device(j-1, prefix, y[:n], u, self.root(v))
        a, b = self.sq(a), self.sq(b)
        r = self.mul(a, v) ^ self.mul(b, u)
        _, dc, c = self._device(j-1, prefix, y[n:], u, self.root(r))
        return dx + da, db + dc, self.mul(a, b) ^ self.sq(c)

    def read(self, x, u):
        if len(x) != self.width or any(not 0 <= a < self.q for a in (*x, u)):
            raise ValueError("expected a valid tail and field element")
        cut = (1 << (self.k-1))-1
        dx, dy, f = self._device(self.k-1, x[:cut], x[cut:], u, self.root(self.root(u)))
        return dx + dy, self.sq(self.sq(self.sq(f)))

    def move(self, x, u):
        return add(x, self.read(x, u)[0])

    def product_sign(self, r, w):
        return 1-2*self.trace(self.mul(r, self.mul(w, self.sq(w))))

    def term(self, x, a, b, r):
        """Return a sign, a P position and a Q position in form (x,a,b)."""
        d, w = self.read(x, r)
        z = add(b, d)
        return self.product_sign(r, w), (r, z), (a ^ r, add(z, x))

    def partner(self, x, a, b, r, t):
        if r == t:
            raise ValueError("diagonal term")
        y = self.move(x, r ^ t)
        c = add(add(b, self.read(x, r)[0]), self.read(y, r)[0])
        return y, a ^ r ^ t, c


def check_edges(k):
    """All directions at two specified states. The general proof is in Lean."""
    tower = Tower(k)
    total = 0
    for x in [(0,)*tower.width,
              tuple((i*i + 3*i + 7) % tower.q for i in range(tower.width))]:
        basis = [tower.read(x, 1 << i)[0] for i in range(tower.s)]
        w = tower.read(x, 0)[1]
        for u in range(1, tower.q):
            d, a = tower.read(x, u)
            check = (0,)*tower.width
            for i, v in enumerate(basis):
                if u & (1 << i):
                    check = add(check, v)
            e, b = tower.read(add(x, d), u)
            h = a ^ b
            if not (check == d == e and w == a and
                    tower.mul(u, tower.mul(h, tower.sq(h))) == 1 and
                    tower.product_sign(u, a) == -tower.product_sign(u, b)):
                raise ArithmeticError((k, x, u))
            total += 1
    return total


if __name__ == "__main__":
    print("k  q  log2(N)  log2(forms)  HR  checked edges")
    for level in range(1, 5):
        t = Tower(level)
        print(level, t.q, t.m, t.log_forms, t.rho, check_edges(level))
    t = Tower(3)
    x = (0,)*t.width
    print("directions 1 then 2:", t.move(t.move(x, 1), 2))
    print("directions 2 then 1:", t.move(t.move(x, 2), 1))

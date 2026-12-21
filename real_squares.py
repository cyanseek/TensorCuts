"""Real composition of two sums of 1024 squares. No packages or random search."""
from itertools import product


def mul(a, b):
    """F32 in the polynomial basis with z**5 + z**2 + 1 = 0."""
    r = 0
    for _ in range(5):
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a >= 32:
            a ^= 0b100101
    return r


def power(a, n):
    result = 1
    for _ in range(n):
        result = mul(result, a)
    return result


def trace(a):
    t = 0
    for _ in range(5):
        t ^= a
        a = mul(a, a)
    if t not in (0, 1):
        raise ArithmeticError(t)
    return t


F = range(32)
CUBE = tuple(power(x, 3) for x in F)
TENTH = tuple(power(x, 10) for x in F)
SIGN = tuple(tuple(1-2*trace(mul(r, t)) for r in F) for t in TENTH)


def terms(a, b, c):
    """The 32 signed pairs of input positions in output (a,b,c)."""
    signs = SIGN[b ^ c ^ CUBE[a]]
    for r in F:
        s = a ^ r
        yield signs[r], 32*r + (b ^ CUBE[s]), 32*s + (c ^ CUBE[r])


def compose(x, y):
    if len(x) != 1024 or len(y) != 1024:
        raise ValueError("expected two inputs of length 1024")
    return [sum(sign*x[i]*y[j] for sign, i, j in terms(a, b, c))
            for a, b, c in product(F, repeat=3)]


def check():
    """Exhaust the field tests, all input pairs and one dense integer product."""
    for u in range(1, 32):
        if power(u, 31) != 1:
            raise ArithmeticError(("field", u))
        for w in F:
            if SIGN[w][u] * SIGN[w ^ CUBE[u]][u] != -1:
                raise ArithmeticError(("phase", u, w))
    seen = bytearray(1024**2)
    for a, b, c in product(F, repeat=3):
        for _, i, j in terms(a, b, c):
            seen[1024*i+j] += 1
    if min(seen) != 1 or max(seen) != 1:
        raise ArithmeticError("wrong multiplicity")
    x = [(7*i+3) % 43 - 21 for i in range(1024)]
    y = [(i*i+13*i+5) % 47 - 23 for i in range(1024)]
    z = compose(x, y)
    total = sum(v*v for v in z)
    if total != sum(v*v for v in x)*sum(v*v for v in y):
        raise ArithmeticError("identity failed")
    return len(z), len(seen), total


if __name__ == "__main__":
    print("outputs, ordered pairs, squared norm:", check())

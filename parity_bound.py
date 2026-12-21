"""Small exact checks for PARITYBOUND.md. No external packages."""
from math import isqrt


def character(mask, value):
    return -1 if (mask & value).bit_count() % 2 else 1


def coordinates(m, label):
    """The low 2m bits are free. The omitted last bit makes parity even."""
    if m < 0 or not 0 <= label < 1 << (2*m):
        raise ValueError("expected a 2m-bit label")
    x = y = prefix = 0
    for i in range(m):
        a = (label >> (2*i)) & 1
        b = (label >> (2*i+1)) & 1
        x |= (a ^ b) << i
        y |= (b ^ prefix) << i
        prefix ^= a ^ b
    return x, y


def even_word(m, label):
    return label | ((label.bit_count() % 2) << (2*m))


def sign(m, a, b):
    return character(even_word(m, a), even_word(m, b))


def row(m, a, i, transpose=False):
    """Column index and entry of row i of P_a (or its transpose)."""
    x, y = coordinates(m, a)
    j = i ^ x
    return j, character(y, j if transpose else i)


def product_block(m, a, b, i, j, reverse=False):
    """Entry of P_a P_b^T, or of P_b^T P_a via the other flattening."""
    if reverse:
        a, b = b, a
    col1, v1 = row(m, a, i, reverse)
    col2, v2 = row(m, b, j, reverse)
    return v1 * v2 if col1 == col2 else 0


def exponent_bracket(digits=12):
    """Exact decimal interval of width 10^(-digits) for (sqrt(5)-1)/2."""
    scale = 10**digits
    lo = (isqrt(5 * scale**2) - scale) // 2
    return lo, lo+1, scale


if __name__ == "__main__":
    for m in range(1, 6):
        n = 4**m
        pairs = [coordinates(m, a) for a in range(n)]
        if len(set(pairs)) != n:
            raise ArithmeticError("coordinate map not bijective")
        for a, (x, y) in enumerate(pairs):
            for b, (u, v) in enumerate(pairs):
                if character(y, u) * character(v, x) != sign(m, a, b):
                    raise ArithmeticError((m, a, b))
        print(f"t={2*m+1}: {n*n} ordered pairs checked")
    lo, hi, scale = exponent_bracket()
    print(f"({lo}/{scale}, {hi}/{scale})")

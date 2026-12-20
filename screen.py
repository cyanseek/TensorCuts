"""Minimum real rank of an integer lift modulo 2**bits.

The solver records a factorization and a diagonal minor after two
integer maps. The checker needs no pivot choices or inverse matrices.
"""

from argparse import ArgumentParser
from itertools import product
import json
from math import comb
from pathlib import Path


def parity_mask(n):
    if n < 0:
        raise ValueError("negative number of coordinates")
    return [[(i & j).bit_count() % 2 for j in range(1 << n)] for i in range(1 << n)]


def parity_rank(n, bits):
    if n < 0 or bits < 1:
        raise ValueError("invalid dimensions or precision")
    return sum(comb(n, i) for i in range(1, min(bits, n)+1))


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def shape(a, rows, cols):
    return isinstance(a, list) and len(a) == rows and all(
        isinstance(r, list) and len(r) == cols and all(type(x) is int for x in r)
        for r in a)


def check_input(a, bits):
    if type(bits) is not int or bits < 1 or not isinstance(a, list) or not a or \
            not shape(a, len(a), len(a)):
        raise ValueError("expected a nonempty square integer matrix and positive bits")
    return len(a), 1 << bits


def mul(a, b, cols, modulus):
    return [[sum(x*b[t][j] for t, x in enumerate(row)) % modulus
             for j in range(cols)] for row in a]


def verify(a, bits, certificate):
    """Return the proven rank or raise ValueError. The input is external."""
    n, m = check_input(a, bits)
    if not isinstance(certificate, dict) or set(certificate) != {"L", "R", "P", "Q", "diag"}:
        raise ValueError("wrong certificate fields")
    l, r, p, q, diag = (certificate[k] for k in ("L", "R", "P", "Q", "diag"))
    if not isinstance(diag, list) or any(type(x) is not int or x <= 0 or m % (2*x)
                                         for x in diag):
        raise ValueError("each nonzero diagonal entry must divide half the modulus")
    k = len(diag)
    if k > n or not (shape(l, n, k) and shape(r, k, n) and
                     shape(p, k, n) and shape(q, n, k)):
        raise ValueError("wrong matrix shape")
    if mul(l, r, n, m) != [[x % m for x in row] for row in a]:
        raise ValueError("bad upper certificate")
    want = [[diag[i] if i == j else 0 for j in range(k)] for i in range(k)]
    if mul(mul(p, a, n, m), q, k, m) != want:
        raise ValueError("bad lower certificate")
    return k


def certificate(a, bits):
    n, m = check_input(a, bits)
    work = [[x % m for x in row] for row in a]
    p, q, u, v = (identity(n) for _ in range(4))
    diag = []

    def swap_cols(w, i, j):
        for row in w:
            row[i], row[j] = row[j], row[i]

    def add_row(w, dest, src, factor):
        w[dest] = [(x+factor*y) % m for x, y in zip(w[dest], w[src])]

    def add_col(w, dest, src, factor):
        for row in w:
            row[dest] = (row[dest] + factor*row[src]) % m

    # work = p * a * q, u and v are inverses of p and q modulo m.
    for k in range(n):
        pivot = min(((x & -x, i, j)
                     for i, j in product(range(k, n), repeat=2)
                     if (x := work[i][j])), default=None)
        if pivot is None:
            break
        power, i, j = pivot
        for w in work, p:
            w[k], w[i] = w[i], w[k]
        swap_cols(u, k, i)
        for w in work, q:
            swap_cols(w, k, j)
        v[k], v[j] = v[j], v[k]
        odd = work[k][k]//power
        inv = pow(odd, -1, m)
        for w in work, p:
            w[k] = [(z*inv) % m for z in w[k]]
        for row in u:
            row[k] = row[k]*odd % m
        for i in range(k+1, n):
            coeff = work[i][k]//power
            if coeff:
                add_row(work, i, k, -coeff)
                add_row(p, i, k, -coeff)
                add_col(u, k, i, coeff)
        for j in range(k+1, n):
            coeff = work[k][j]//power
            if coeff:
                add_col(work, j, k, -coeff)
                add_col(q, j, k, -coeff)
                add_row(v, k, j, coeff)
        diag.append(power)

    r = len(diag)
    ans = dict(L=[[row[j]*diag[j] % m for j in range(r)] for row in u],
               R=v[:r], P=p[:r], Q=[row[:r] for row in q], diag=diag)
    verify(a, bits, ans)
    return ans


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--bits", type=int, default=2)
    src = parser.add_mutually_exclusive_group()
    src.add_argument("--parity", type=int, help="coordinates of the inner-product mask")
    src.add_argument("--matrix", type=Path, help="square integer matrix as a JSON array")
    src.add_argument("--shell", action="store_true", help="the six-bit shell in induced.py")
    how = parser.add_mutually_exclusive_group()
    how.add_argument("--save", type=Path, help="write a new certificate file")
    how.add_argument("--check", type=Path, help="check an existing certificate")
    args = parser.parse_args()
    if args.matrix:
        a = json.loads(args.matrix.read_text(encoding="utf-8"))
    elif args.shell:
        from induced import make_bank
        d, e = make_bank([1]*6, 4, 5)
        a = [[int((i, j) in e) for j in range(d)] for i in range(d)]
    else:
        n = 4 if args.parity is None else args.parity
        a = parity_mask(n)
        print("formula", parity_rank(n, args.bits))
    proof = (json.loads(args.check.read_text(encoding="utf-8"))
             if args.check else certificate(a, args.bits))
    print("size", len(a), "bits", args.bits, "rank", verify(a, args.bits, proof))
    if args.save:
        with args.save.open("x", encoding="utf-8") as out:
            json.dump(proof, out)
            out.write("\n")

"""Exact obstruction to six commuting binary directions. See SQUARES.md."""
from itertools import combinations


# Weights of the 21 independent linear coordinates on the translation space.
POWERS = tuple(1 << i for i in range(6))
WEIGHTS = POWERS + tuple(i+j for i, j in combinations(POWERS, 2))


def columns(degree):
    """A column stores only its set of variables. Its root is fixed by the block."""
    blocks = [[] for _ in range(63)]
    for c in combinations(range(21), degree):
        mask = sum(1 << i for i in c)
        weight = sum(WEIGHTS[i] for i in c)
        for root in POWERS:
            blocks[(weight + root) % 63].append(mask)
    return blocks


def rank(rows):
    basis = {}
    for bits in rows:
        while bits:
            i = bits.bit_length()
            if i in basis:
                bits ^= basis[i]
            else:
                basis[i] = bits
                break
    return len(basis)


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def top():
    """In each weight block the degree-five rows remove just one variable."""
    counts = []
    for residue, masks in enumerate(columns(6)):
        rows = {}
        for j, mask in enumerate(masks):
            for bit in bits(mask):
                row = mask ^ bit
                rows[row] = rows.get(row, 0) ^ (1 << j)
        r = rank(rows.values())
        if r != len(masks):
            raise ArithmeticError(("top kernel", residue, len(masks), r))
        counts.append(r)
    return tuple(counts)


def low():
    """All proper subsets are rows. Add the target in the empty-set row."""
    masks = []
    for degree in range(1, 6):
        masks.extend(columns(degree)[0])
    rows = {}
    for j, mask in enumerate(masks):
        row = mask
        while row:
            row = (row-1) & mask
            rows[row] = rows.get(row, 0) ^ (1 << j)
    r = rank(rows.values())
    rows[0] ^= 1 << len(masks)
    aug = rank(rows.values())
    return len(masks), r, aug


if __name__ == "__main__":
    ranks = top()
    print("degree 6:", len(ranks), "blocks,", sum(ranks), "independent columns")
    print("degrees 1-5: columns, rank, augmented rank:", low())

"""Exact random-access benchmarks for fixed-width multiply/add memories.

See RETRIEVAL.md. A query asks for the high t bits after rounding a scalar
softmax attention output to the nearest integer. At the stated sharpness
this equals the addressed input's high t bits on every input. The theorem
concerns specified polynomial writes, with an unrestricted decoder.
"""
import argparse
from fractions import Fraction as F
import json
from math import comb


def _positive(n):
    if type(n) is not int or n <= 0:
        raise ValueError("expected positive integer")
    return n


def attention_weights(n, index, sharpness):
    """Exact softmax weights for signed binary position keys.

    Dot-product logits are c*log(2) times the unscaled signed bit dot
    product. Subtracting a common logit preserves the normalized weights.
    """
    _positive(n)
    c = _positive(sharpness)
    if type(index) is not int or not 0 <= index < n:
        raise ValueError("address outside array")
    dim = max(1, (n-1).bit_length())
    raw = [1 << (2*c*(dim-(i ^ index).bit_count())) for i in range(n)]
    denom = sum(raw)
    return tuple(F(w, denom) for w in raw)


def attention(values, index, sharpness=8):
    weights = attention_weights(len(values), index, sharpness)
    return sum(x*w for x, w in zip(values, weights))


def attention_error(n, bits, sharpness):
    """Worst absolute error for any addressed value and integer input."""
    _positive(n)
    _positive(bits)
    _positive(sharpness)
    # For the first n binary addresses the total relative off-target
    # weight is maximal at index 0, as shown by pairing bit flips.
    total = sum(F(1, 1 << (2*sharpness*j.bit_count())) for j in range(n))
    return (2**bits-1) * (total-1) / total


def _msb_with_one_bit(n, known):
    unknown = n-known
    if not unknown:
        return F(1)
    # For u independent fair bits E|sum of u fair signs| is
    # u*binom(u-1, floor((u-1)/2))/2^(u-1).
    gain = F(unknown * comb(unknown-1, (unknown-1)//2), 2**unknown)
    return (known + F(unknown, 2) + gain)/n


def benchmark(n, bits, top, widths, sharpness=8):
    """Tight bounds under an independent uniform address and high words."""
    for x in (n, bits, top, sharpness, *widths):
        _positive(x)
    low = bits-top
    if low < 0 or any(w > min(2*low, bits) for w in widths):
        raise ValueError("require t <= B and every width <= min(B, 2*(B-t))")
    err = attention_error(n, bits, sharpness)
    if err >= F(1, 2):
        raise ValueError("rounding is not certified, increase --sharpness")
    assigned = sorted((max(0, w-low) for w in widths), reverse=True)[:n]
    assigned += [0]*(n-len(assigned))
    missing = n*top-sum(assigned)
    known = assigned.count(top)
    return dict(addresses=n, input_bits=bits, requested_high_bits=top,
                register_bits=sum(widths), effective_bits=assigned,
                worst_attention_error=err,
                addressed_word_success=F(sum(1 << d for d in assigned), n << top),
                addressed_msb_success=F(n+known, 2*n),
                addressed_word_mse=F(sum(4**top-4**d for d in assigned), 12*n),
                full_table_success=F(1, 2**missing),
                extra_arbitrary_bits_for_perfect_retrieval=missing,
                addressed_msb_success_with_one_side_bit=_msb_with_one_bit(n, known),
                enough_unrestricted_bits=sum(widths) >= n*top)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--addresses", type=int, default=8)
    parser.add_argument("--bits", type=int, default=8)
    parser.add_argument("--top", type=int, default=4)
    parser.add_argument("--widths", type=int, nargs="*", default=[8]*4)
    parser.add_argument("--sharpness", type=int, default=8)
    args = parser.parse_args()
    print(json.dumps(benchmark(args.addresses, args.bits, args.top,
                               args.widths, args.sharpness), default=str, indent=2))

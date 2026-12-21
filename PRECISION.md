# A precision upper bound for two-bank modular lookup

[中文](PRECISION.zh.md) · [Code](fold.py) · [Checks](test_fold.py) · [Index](README.md)

**At equal width $\lfloor d^{6/5}\rfloor$ and two integer bits, the fractional precision exponent $\sqrt2-6/5\approx 0.214214$ suffices for vanishing error.** This narrows the upper end of the interval in [P. Feng, §20.1, p. 133](https://arxiv.org/pdf/2612.21913#page=133). Even the worst query's sum of absolute score errors goes to zero.

The infimum is open. Together with the lower bound in [Feng, Corollary 14.4](https://arxiv.org/pdf/2612.21913#page=101), subject to its hypotheses, the interval for a fixed gain over error one becomes

$$
\sqrt2-7/5\ \le\ \gamma_*\ \le\ \sqrt2-6/5.
$$

**When the sum and one bank are both on the grid, the upper endpoint is sharp.** [Per-bank converse and necessary conditions in the original model](BANKBITS.md).

The previous sufficient exponent **in that question** is $4/5$ by packing the diagonal in one bank. No priority claim is intended. The proof below uses an existing integral crossing construction and a finite transformation of arbitrary modular product sums. The latter needs no spectral lower bound.

## Model

Use [Feng, §14.1](https://arxiv.org/pdf/2612.21913#page=94). Each label $i,j,k,l$ ranges over $d=2^n$ symbols. Query $(i,j)$ asks for the vector over candidates $(k,l)$ with a one at the match and zeros elsewhere. Write

$$
Y_{ijkl}=[i=k][j=l],\qquad
X_{ijkl}=\sum_{u=1}^m A^u_{ij} B^u_{kl}+\sum_{v'=1}^{v} C^{v'}_{il} D^{v'}_{jk}.
$$

The two widths count products in the indicated pairings. The sum must lie on the $2^{-b}$ grid. Read it modulo $M=2^q$, $q\ge1$, using a fixed unsigned representative $U\in[0,M)$ entrywise. Thus $U-X$ is a multiple of $M$. The relative error is $\epsilon=\lVert U-Y\rVert_F/d$. For $q=2$ the question asks which exponents in $1+b/q=d^{\gamma+o(1)}$ permit $\epsilon\le1-\eta$ for some fixed $\eta>0$.

## A finite transformation

Start with any two lists of products **with integer factors** in the indicated pairings, of lengths $R_1,R_2$. Their sum need only equal $Y$ modulo $M$. Set $R=R_1+R_2$. Choose positive caps $m,v$, and take

$$
L=\max(1,\lceil R_1/m\rceil,\lceil R_2/v\rceil),\quad
H=2^s,\quad s\ge q,\quad S=H^{L-1},\quad b=s(L-1).
$$

**Claim.** If $D=R(M-1)^2/(H-1)<1$, the caps and grid can be met with $0\le U-Y\le D$ entrywise.

Reduce each factor separately to its least nonnegative residue modulo $M$. This preserves the desired congruence and removes all dependence on the heights and signs of the original coefficients. In each bank independently, split the list into consecutive groups of at most $L$ terms. Pad the last group with zeros. At a fixed entry denote the resulting factors of one group by $a_t,b_t$, $0\le t<L$. Use just one product

$$
\left(\sum_t a_t H^t\right)\left(\sum_u b_u H^{L-1-u}\right)/S.
$$

The scale can be absorbed into the second factor. Each factor still depends only on its own pair of labels. There are at most $m,v$ products respectively. Integer multiplication and summation modulo $MS=2^{q+b}$ followed by division by $S$ implement exactly the required readout.

On expansion, terms with $t=u$ reproduce the reduced dot product. Those with $t>u$ are multiples of $M$ since $M\mid H$. The remaining terms are nonnegative. For each unpadded $t$ their contribution is at most

$$
(M-1)^2\sum_{h\ge1} H^{-h}=(M-1)^2/(H-1).
$$

There are $R$ such positions across both banks. Hence the sum is congruent to $Y$ plus a tail in $[0,D]$. This already lies in $[0,M)$, even for $M=2$. This proves the claim. In particular there is no answer-dependent choice of lift.

Each query has Euclidean error at most $dD$ and absolute sum error at most $d^2 D$. Also $\epsilon\le dD$. Choosing

$$
s=\max\{q,\lceil\log_2(1+d^3R(M-1)^2)\rceil\}
$$

gives $\epsilon\le d^{-2}$ and absolute sum error at most $1/d$ for **every** query. For any candidate vectors of norm at most one, the linear combination with these scores therefore differs from the requested vector by at most $1/d$. No assumption on query frequencies enters this upper bound.

## Applying the integral crossing theorem

The external input is Theorem 4.1 of *Euclidean geometry in the asymptotic spectrum of tensors*. See its [integer factorization and counting proof](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/crossing-appendix.tex) and [Feng's specialization](https://arxiv.org/pdf/2612.21913#page=101). For positive $\alpha,\beta$ on $\alpha^2+\beta^2=4$, it gives the two product lists above, with exact integer sum $Y$ and widths at most $d^{\alpha+o(1)},d^{\beta+o(1)}$.

For clarity, set both alphabet exponents to one and the energy shift parameter to $\alpha^2-2$. The two intermediate state counts have exponents $\sqrt{2+(\alpha^2-2)}$ and $\sqrt{2-(\alpha^2-2)}$. The local inverse changing the pairing to an identity is integral by unimodularity. At construction index $N$ both alphabets have size $2^{N+o(N)}$. The least index with both sizes at least $2^n$ satisfies $N/n\to1$ by comparing indices below $(1-\delta)n$ and at $\lceil(1+\delta)n\rceil$ for every fixed $0<\delta<1$. Restrict both ends of each alphabet to $d$ symbols. This preserves the identity and the factorizations.

Take $\alpha=\beta=\sqrt2$ and $m=v=\lfloor d^{6/5}\rfloor$. Now $L\le d^{\sqrt2-6/5+o(1)}$ and $s=O(\log d)$ for fixed $q$. Hence $1+b/q\le d^{\sqrt2-6/5+o(1)}$. Unused fractional bits may be added to attain the stated exponent exactly. This proves the upper bound.

**Unequal caps.** For caps $\lfloor d^\rho\rfloor,\lfloor d^\sigma\rfloor$, with $\rho,\sigma\ge0$ and $\rho^2+\sigma^2\le4$, the same proof gives the sufficient exponent

$$
\gamma=\frac{\sqrt{8-(\rho-\sigma)^2}-\rho-\sigma}{2}.
$$

Indeed $(\rho+\gamma,\sigma+\gamma)$ lies on the circle. At the endpoints enumerate all matches in the available full bank. Outside the circle a coordinatewise smaller point on the circle suffices, with exponent zero. Subpolynomial precision at exponent zero need not mean zero fractional bits.

## A reproducible finite check

```sh
python fold.py
python fold.py --d 4 --cap 2 --q 1
python -m unittest -v test_fold
```

The small example uses the exterior identity $a_i c_k+c_k a_i=[i=k]I$ for signed deletion and insertion on subsets. The sign is $(-1)$ to the number of occupied positions below the changed index. When $i\ne k$ the two possible orders cancel or both vanish. For $i=k$ exactly one order survives with positive sign. Restrict input and output to the first $d$ subsets of a given size in lexicographic order. Inserting first factors through the larger subsets in the first pairing. Deleting first factors through the smaller subsets in the other pairing.

At $d=8$, subset size two, $q=2$, the program checks all 4,096 scores. Widths $(26,8)$ become $(9,3)$ with $L=3,s=18,b=36$. There are 128 nonzero errors. The largest absolute row sum of errors is $3145743/68719476736$. This is a check of the transformation on signed factors, separate from the asymptotic construction.

Both safeguards matter. At $M=H=4$ the digits $(3,0),(0,3)$ have dot product zero but leak $9/4$. Without reducing signed factors first, $(-1,0),(0,1)$ leak $-1/H$, which reads as $M-1/H$.

## Formal verification of the finite transformation

[Fold.lean](TensorCuts/Fold.lean) proves the digit bounds, the exact expansion, aggregation and the fixed unsigned decoder for arbitrary signed factors. [Banks.lean](TensorCuts/Banks.lean) chooses groups within each width cap independently of the queries, constructs separate functions of the permitted pairs, and proves the worst-row and table estimates.

In `TensorCuts.Fold.uniform_compile` the exponent `n` is $L-1$, so the scale is $S=H^n$. For every target entry in $\{0,\ldots,M-1\}$ and input decomposition congruent to it, the decoded **integer numerator** equals $SY+e$. The theorem proves $d^3e\le S$ entrywise, $d\sum_{k,l}e_{ijkl}\le S$ for each query and $d^2\sum_{i,j,k,l}e_{ijkl}^2\le S^2$. Divide by the appropriate powers of $S$ and use $\lVert Y\rVert_F=d$ for lookup. The sufficient hypothesis is exactly $d^3 R(M-1)^2\le H-1$, with $d>1$, $H>1$, $M\mid H$ and enough slots in the two banks. The more general `compile` covers the weaker headroom condition. [Audit commands](Audit.lean) list the checked statements.

## Scope

The tests use exact integers and rational numbers. The imported crossing theorem and the asymptotic deduction from it are written mathematics outside the Lean check. The result concerns final-grid modular arithmetic and width. Dense parameter storage, intermediate rounding, softmax normalization, run time and training behavior require separate analysis. The comparison with [Feng, §15.3](https://arxiv.org/pdf/2612.21913#page=106) changes the object packed from singleton diagonal entries to general signed product lists in two distinct pairings.

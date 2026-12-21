# How much can modular retrieval improve on zero?

[中文](RATE.zh.md) · [Geometric obstruction](MULTICUT.md) · [One bit](TensorCuts/OneBit.lean) · [More bits](TensorCuts/WideGain.lean) · [Small tables](gain_rate.py) · [Finite bound](finite_rate.py)

For three equal fields use any three of the four splits at width at most $d^{9/5}$ per bank. Even with a separate choice of wrap count at every entry, **the best squared relative error is at least $1-d^{-1/5+o(1)}$** under the precision hypothesis below. This quantifies convergence to the zero baseline. With all four splits, the same exponent suffices for exact lookup.

Let $d=2^n$ and suppose the fractional bits $b$ do not exceed the integer bits $q$. The proof gives these finite bounds without materializing a score table.

| Bits per field $n$ | Squared-error improvement over zero is strictly below |
|---:|---:|
| 8,192 | $2^{-245}$ |
| 10,000 | $2^{-462}$ |
| 16,384 | $2^{-1310}$ |
| 65,536 | $2^{-9183}$ |

These mathematical guarantees are conservative. The smallest useful sizes and best possible exponent remain open.

## Theorem

Use the [multiple-split model](MULTICUT.md). There are $k$ fixed field pairs, $N=d^k$ queries, the same number of addresses and target $Y$ equal to identity. Raw scores $X$ sum the products of the banks. Each side of a bank sees one endpoint per field pair and uses an internal index of size $m_s$ to connect to the opposite side. Factors may be arbitrary real tables. The total $X$ lies on $2^{-b}\mathbb Z$, the readout satisfies $U-X\in 2^q\mathbb Z$ entrywise and $q\ge1$. Write

$$
g=1-\frac{\|Y-U\|_F^2}{N},\qquad
\delta=\sup_{\|u_i\|=1}\min_{s}\left(\left\|\sum_i s_i u_i\right\|-\rho_s\right),
$$

where $m_s\le d^{\rho_s+o(1)}$ and the minimum ranges over allowed splits. If $\delta>0$ and $1+b/q=d^{o(1)}$, every readout satisfies

$$
\boxed{g\le d^{-\delta+o(1)}.} \tag{1}
$$

For three banks take directions at $120^\circ$, labeling the omitted split $+++$. The three remaining lengths are all 2. The four squared lengths sum to 12, so $\delta=2-9/5$ in the example. With one bank at exponent $\rho\le k$, put ones at $d^{\rho+o(1)}$ diagonal positions and zeros elsewhere. Then $g=d^{\rho-k+o(1)}$ matches (1). We make no such claim for multiple banks.

[Feng, Section 14](https://arxiv.org/pdf/2612.21913#page=96) uses a two-pairing price gap and tensor powers to prove convergence of optimal relative error to one, with finite estimates. The [one-cut determinant method](GAIN.md) can give better constants in other budget ranges. Here an arbitrarily small positive gain becomes a constant gain on the **same set of cuts**. The width multiplier is at most proportional to the inverse gain, with an extra precision factor for one integer bit. Substituting these new widths into the geometry test gives an exponent linear in the common length gap $\delta$.

## Finite amplification

Assume $g>0$. Each row gives upper bounds. Every bank retains its original input split.

| Case | Width multiplier | New squared relative error | New bits |
|---|---:|---:|---|
| $q=1$ | $64(b+1)^2/g$ | $15/16$ | $b,1$ |
| $q\ge2$ | $12/g$ | $7/8$ | $b+1,q-1$ |

The second line follows from the [cosine reduction](WEIGHTED.md). Positive gain implies positive trace and diagonal energy below twice the trace. Halving the scores meets that reduction's premise, with squared cosine at least $g$. We prove the first line with no change in precision.

### 1. Find a scale

Replace $U$ by the congruent centered table $A$ in $[-1,1)$. Write

$$
S=\sum_x |A_{xx}|,\quad D=\sum_x A_{xx}^2,\quad
V=\sum_{x\ne y} A_{xy}^2,\quad E=D+V .
$$

Each off-diagonal absolute error is at least $|A_{xy}|$ and each diagonal one at least $1-|A_{xx}|$. Thus $Ng\le 2S-E$, $S,E>0$ and $NgE\le S^2$. The signs of the centered diagonal may cancel.

Every nonzero diagonal magnitude is at least $2^{-b}$. For $c\in\{2^j:0\le j\le b\}$ let $H_c$ count rows with $1/2\le c|A_{xx}|\le1$. The bands cover all nonzero magnitudes, so

$$
S\le\sum_c H_c/c,\qquad \exists c:\quad Sc\le(b+1)H_c .
$$

Fix such a $c$ and write $H=H_c>0$. Also $H\le4c^2D$.

### 2. Checksum and shift

Let $r=\lfloor N/H\rfloor+1$ and $K=\lfloor16r c^2V/N\rfloor+1$. Use the [weighted checksum gate](WEIGHTED.md) to reduce the off-diagonal energy to at most $V/K$ while preserving the diagonal, multiplying every width by at most $K$.

By the [translation cover](SHORTLIST.md) use at most $r$ copies shifted simultaneously on both queries and addresses. At least half the diagonal positions are in the selected band for some copy. Multiply each copy by $c$, calling the results $A_i$. Their off-diagonal energies sum to at most $rc^2V/K\le N/16$.

### 3. One set of coefficients for both kinds of error

Independently for each copy choose a uniform position in $(1,0,-1,0)$ as an integer coefficient. Call the resulting linear combination $Z$. The coefficients have mean zero and second moment at most one. Hence the expected off-diagonal energy of $Z$ is at most $N/16$. Read $Z$ directly off the diagonal, using its representative in $[0,2)$ on the diagonal.

Write $R(x)=x\bmod 2$ in $[0,2)$ and $f(x)=1-(R(x)-1)^2$. This is nonnegative and at least the distance from $x$ to the nearest even integer. For $1/2\le|x-y|\le1$ we have $f(x)+f(y)\ge1/2$ since the sum of the two distances is at least the distance of $x-y$ from the even integers.

At a covered diagonal position fix all other coefficients. Cycling the witnessing copy's coefficient forward by one position changes the score by an absolute amount in $[1/2,1]$ and preserves its law. Thus the expected gain there is at least $1/4$. The mean diagonal gain is at least $1/8$. Subtracting at most $1/16$ off the diagonal leaves at least $1/16$ in expectation. One common choice of coefficients attains the bound. Applying the same integer operations to raw scores and representatives preserves the grid and wrap relation.

### 4. Width accounting

As $rH\le2N$ and $KN\le16rc^2V+N$,

$$
rKH^2\le64Nc^2V+2NH\le64Nc^2E.
$$

The selected scale gives $rK S^2\le64(b+1)^2NE$. Using $NgE\le S^2$ proves the first line of the table even for tiny positive $g$.

## From finite amplification to the rate

Suppose $g\ge d^{-\delta+\eta}$ on a subsequence for some $\eta>0$. The new exponents are at most $\rho_s+\delta-\eta+o(1)$ in both cases. With one integer bit $b+1=d^{o(1)}$, and otherwise $1+(b+1)/(q-1)\le2(1+b/q)$. Pick common unit directions with minimum length gap above $\delta-\eta/2$. By the [main price proof](MULTICUT.md), Theorems 5.8 and 8.1 of arithmetic tensor geometry and Feng's fixed-modulus power argument force relative error to tend to one. This contradicts the constant improvements above.

A matrix rank check on the raw scores cannot substitute for this step. With one split missing from three fields, [one set of parameters](RANKTESTS.md) already passes all raw coordinate-submatrix rank tests at the smaller width $d$ per bank. The amplification controls width, precision and error but gives no exclusion by itself.

## Checking the 10,000-bit instance

Let $b\le q$. The width multiplier is at most $256/g$ and the new fractional-to-integer precision ratio $F$ is at most 3. Let $\Lambda$ be the gap between the target price and the amplified raw score price, and $\Delta$ the price of one shared bit. Use the [tensor-power inequality](MULTICUT.md) with $p=512$ copies and $1/t=1+pF\le1537$. The new relative error satisfies $\epsilon^2\le15/16$. Since $\log_2(1+x)\le 2x$,

$$
u=\log_2(1+3\epsilon^p)/t\le6\cdot1537(15/16)^{256}<1/64.
$$

Consequently

$$
(1-u)(\Lambda/\Delta-9)\le\log_2(e/t)+1<14,\qquad
\Lambda/\Delta<9+14\cdot64/63<24.
$$

If $g\ge2^{-462}$, the new width in each bank is at most $2^{18000+470}$. The regular hexagon has $\Delta=3$ by the [planar half-perimeter formula](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L535-L550). The length margin is at least $2-1.847=0.153$. The [price savings per bit](TensorCuts/Placement.lean) and shared-label cost of adding branches give

$$
\Lambda/\Delta\ \ge\
10000\,(0.153)^2/9-\log_2 3>24.01.
$$

This contradicts the upper bound. More generally for a positive integer $m$ with $m+8+\sqrt{234n}<n/5$ we have $g<2^{-m}$. The [finite computation](finite_rate.py) checks this sufficient criterion using integer square roots and fractions. Failure of the criterion gives no converse.

## Reproduction and limits

```sh
python gain_rate.py
python finite_rate.py
python -m unittest test_gain_rate
```

The [example](gain_rate.py) uses three binary fields and $b=4,q=1$. The two nonzero centered diagonal representatives $1/16,-1/16$ cancel in the trace. Using $c=8$, two shifts and nine checksum values expands 11 products to 198. All 64 scores and wrap relations are checked. Squared relative error falls from $997/1024$ to $5/8$. The program enumerates coefficient choices on small tables and makes no runtime claim. [Tests](test_gain_rate.py) also check all 3,389 positive-gain instances among 4,096 two-address tables of three-bit words with best representatives, and examples with up to 120 fractional bits.

The Lean theorems `gain_to_lookup` in [OneBit.lean](TensorCuts/OneBit.lean) and `wide_gain` in [WideGain.lean](TensorCuts/WideGain.lean) verify both finite reductions including channel types, actual local factors, grid and wrap relation. The [bands](TensorCuts/BandScale.lean), [budget](TensorCuts/BandBudget.lean), [coefficients](TensorCuts/Coefficients.lean), [finite averaging](TensorCuts/OneMean.lean), [factor expansion](TensorCuts/BandChannels.lean) and [comparison for arbitrary representatives](TensorCuts/Centered.lean) are included. The asymptotic inference, external spectral results, entropy calculation and code are outside the formal proof. Tests check the finite arithmetic they exercise.

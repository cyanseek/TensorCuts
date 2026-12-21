# Sampling success and cosine bounds for dense score tables

[中文](WEIGHTED.zh.md) · [Model and price proof](MULTICUT.md) · [Nonzero lists](SHORTLIST.md) · [Lean reduction](TensorCuts/WeightedChannels.lean) · [Rational example](weighted.py)

Consider three fields of $d$ labels each. Allow any three of the four splits, at most $d^{1.8+o(1)}$ products per bank. Even with a probability for every address, **the success probability for a uniform query followed by a sample from its row is at most $d^{-0.1+o(1)}$**. The product sum must give the probabilities directly after modular readout, subject to the precision condition below. With all four splits at the same exponent, exact lookup gives success one.

A subsequent softmax changes the problem. Multiplying $-\sum_i(x_i-y_i)^2$ by a sufficiently large inverse temperature before softmax makes success tend to one. We count product channels, excluding table storage and runtime.

[The squared-error rate for arbitrary readouts](RATE.md) also handles sign cancellation with a single integer bit, covering $q\ge1$.

## General bound

Use the [multiple-split retrieval model](MULTICUT.md). The target $Y$ is the identity of order $N=d^k$. Raw scores $X$ lie on $2^{-b}\mathbb Z$ and the readout satisfies $U-X\in2^q\mathbb Z$ entrywise. Suppose $q\ge1$ and $1+b/q=d^{o(1)}$, with width exponent caps $\rho_s$. Define

$$
\delta=\sup_{\|u_i\|=1}\min_s\left(\left\|\sum_i s_i u_i\right\|-\rho_s\right),\quad
a=\frac{\mathrm{tr}(U)}N,\quad B=\frac{\sum_x U_{xx}^2}N,\quad
V=\frac{\sum_{x\ne y}U_{xy}^2}N .
$$

If $\delta>0$, $a>0$ and $B\le a$, then

$$
\boxed{\quad C^2=\frac{\langle U,Y\rangle^2}{\|U\|_F^2\|Y\|_F^2}
=\frac{a^2}{B+V}\le d^{-\delta+o(1)}.\quad} \tag{1}
$$

Scores in $[0,1]$ on the diagonal suffice for $B\le a$, even with signed off-diagonal scores. Nonnegative row-stochastic tables have $B+V\le1$, so average sampling success is $a\le d^{-\delta/2+o(1)}$. If the largest probability in every row is at most $\mu$, multiply this bound by $\sqrt\mu$. The opening example has $\delta=0.2$. The sampling bound holds trivially when $a=0$.

[Feng, Sections 12.10 and 12.11](https://arxiv.org/pdf/2612.21913#page=85) treats a particular real two-bank cosine problem. The adaptive singular-vector method gives a stronger rate in that example but can move entries off the modular grid. [Section 14](https://arxiv.org/pdf/2612.21913#page=96) covers modular error for two pairings and uses signed permutations for averaging when integer precision grows. Here integer coefficients preserve both original bit counts, with an explicit channel budget depending on the achieved cosine.

## From correlation to constant error

Choose three positive integers

$$
c=\lfloor a/B\rfloor,\qquad
r=1+\lfloor1/(2ca)\rfloor,\qquad
K=1+\lfloor4V/B\rfloor .
$$

Since $a^2\le B\le a$, we have $cB\le a\le2cB$ and $ca\le1$. From $1/2\le rca\le1/2+ca$ and $K B\le B+4V$ we obtain

$$
r a^2\le3B,\qquad rK\le 12(B+V)/a^2=12/C^2.
$$

**Checksum first.** Assign independent uniform hashes modulo $K$ to field labels. Keep an entry when the query and address have equal hash sums. The diagonal is unchanged and each off-diagonal entry survives with probability $1/K$. Weighting by the squared scores, there is one hash choice with retained table $W$ satisfying $\|W\|_F^2/N\le B+V/K\le5B/4$. The [shortlist checksum gate](SHORTLIST.md) multiplies width by at most $K$ on every split.

**Signed translations.** Take a uniform address shift $t$ on both rows and columns. Independently assign a uniform random sign to each label in each field. Let $\sigma(x)$ be the product of the field signs of an address. One copy has entries

$$
Z_{xy}=\sigma(x)\sigma(y)W_{x+t,y+t}.
$$

Trace and squared norm are unchanged. Distinct addresses have at least one unpaired sign, so $\mathbb E Z=aY$. For each split, the sign product factors directly across the two sides, and the translation acts on each endpoint locally. Thus $r$ independent copies added with integer coefficient $c$ cost at most $rK$ times each width. With $s=rca$,

$$
\begin{aligned}
\frac1N\mathbb E\left\|c\sum_{j=1}^r Z_j-Y\right\|_F^2
&\le 1-2s+\tfrac54 r c^2 B+r(r-1)c^2a^2\\
&\le 1-2s+\tfrac54s+\tfrac12s\le\tfrac78 .
\end{aligned}
$$

Fix shifts and signs attaining this bound. Apply the same transformation to $X$ and $U$. All linear combinations have integer coefficients, so the difference is still divisible by $2^q$ entrywise and raw scores still lie on $2^{-b}\mathbb Z$. Allowing arbitrary representatives matters here. The error obstruction applies even though the new readout need no longer be a probability table.

If along a subsequence $C^2\ge d^{-\delta+\eta}$ for some $\eta>0$, each new exponent is at most $\rho_s+\delta-\eta+o(1)$. One set of Euclidean directions separates all banks strictly. [Arithmetic tensor geometry with two errors and Feng's amplification](MULTICUT.md) forces optimal relative error to tend to one, contradicting squared error at most $7/8$. The finite averaging argument alone gives no such obstruction.

## Two corollaries

* If $q\ge2$, the squared-error gain $g=1-\|Y-U\|_F^2/N$ over zero for **any** readout is at most $d^{-\delta+o(1)}$. It suffices to treat $g=2a-(B+V)>0$. Halve both scores and readouts, changing the bits to $b+1,q-1$. Now $B/4\le a/2$, cosine is unchanged and $1+(b+1)/(q-1)\le2(1+b/q)$. Finish with $g\le a^2/(B+V)$. This division is unavailable at $q=1$.
* In the real model without wraps, for any nonzero trace multiply $U=X$ by $a/B$ to meet the premise without changing squared cosine. The finite reduction applies as before, using only the ordinary-error version of the price bound.

## Reproduction and scope

```sh
python weighted.py
python -m unittest test_weighted
```

The [program](weighted.py) uses fractions for small tables. At each step it selects a translation whose diagonal cross term is at most the average. It then chooses signs by the last differing field cell to make the off-diagonal cross term nonpositive. In a row-stochastic eight-address example with three fractional bits and one integer bit, four copies and six checksum values expand 59 products to 1,416. Relative squared error goes from $117/128$ to $9/64$. All 64 raw scores and their wrap relations are checked individually. [Tests](test_weighted.py) also cover 288 two-address probability tables, signed diagonals and tiny values.

[Energy](TensorCuts/Energy.lean), [Tune](TensorCuts/Tune.lean), [Orbit](TensorCuts/Orbit.lean), [WeightedGate](TensorCuts/WeightedGate.lean) and [WeightedChannels](TensorCuts/WeightedChannels.lean) verify the finite bound. The final theorem `cosine_to_lookup` uses actual channel types and arbitrary real local factors, preserving the original grid and wrap period. The asymptotic comparison, corollaries and program are supported by the text and tests.

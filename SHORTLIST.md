# How much can a shortlist save?

[中文](SHORTLIST.zh.md) · [Price lower bound](MULTICUT.md) · [Finite Lean reduction](TensorCuts/ListChannels.lean) · [Actual factors](shortlist.py)

There is one correct address per query. Allow multiple candidates and impose no closeness to one-hot scores. **List the nonzero residues of each row.** Even arbitrarily small nonzero scores and highly uneven list lengths are subject to a geometric recall bound.

Consider three equal fields, using any three of the four splits. Each bank has at most $d^{1.8+o(1)}$ products and total bit count $d^{o(1)}$. If the mean number of wrong candidates per row is at most $d^{0.1+o(1)}$, the fraction listing the right address is at most

$$
d^{-0.05+o(1)}.
$$

Allowing all four splits at the same exponent suffices for exact integer retrieval with lists of length one. Neither [all coordinate-submatrix rank tests on the raw scores](RANKTESTS.md) nor fixing one matched field and applying [Feng's two-pairing bound](https://arxiv.org/pdf/2612.21913#page=96) rules out the three-bank budget above.

For [dense probabilities](WEIGHTED.md) on three fields with three banks of $d^{1.8+o(1)}$ products each, average sampling success is at most $d^{-0.1+o(1)}$. This assumes direct modular probability output and $1+b/q=d^{o(1)}$. [Precision-preserving Lean reduction](TensorCuts/WeightedChannels.lean) · [Rational check](weighted.py)

## Quantities and scope

Use the [multiple-split model](MULTICUT.md) with $d=2^n$ labels per field and fixed field count $k$. There are $N=d^k$ queries and as many addresses. Only the final sum $X$ of separated products must be on the grid $2^{-b}\mathbb Z$. Each bank $s$ has width at most $d^{\rho_s+o(1)}$. For $q\ge1$ and $B=b+q$, a score modulo $2^q$ corresponds to a word $a$ given by $2^bX$ modulo $2^B$. List membership depends only on whether this word is nonzero, regardless of the chosen representatives.

Write $H$ for the number of hits and $W$ for the number of nonzero off-diagonal words. Define

$$
m=H/N,\qquad L=(H+W)/N,\qquad P=H/(H+W).
$$

These are recall, average list length and precision pooled over all rows. Set $P$ and $m^2/L$ to zero for the empty table. Write

$$
\delta=\sup_{\|u_i\|=1}\min_s\left(\left\|\sum_i s_i u_i\right\|-\rho_s\right),
$$

where the minimum ranges over allowed splits. If $\delta>0$ and $B=d^{o(1)}$, then

$$
\boxed{\quad mP=\frac{m^2}{L}\le d^{-\delta+o(1)}.\quad} \tag{1}
$$

Hence hitting every row requires average list length at least $d^{\delta-o(1)}$. With no false positives, $m\le d^{-\delta+o(1)}$. The regular hexagon gives $\delta=0.2$ in the example, where $L\le1+d^{0.1+o(1)}$.

The list must be the **nonzero support of the final score table**. A separate argmax, top-k selection, threshold or nonlinear postprocessing changes the problem. For instance, with numerical labels, $-\sum_i(x_i-y_i)^2$ uniquely maximizes at the right address using just $k+2$ products on any one split after expanding the squares. A signed readout with sufficient bits avoids overflow. Its nonzero support misses every correct address.

## Finite reduction

For $H>0$, preserve the splits and multiply the width of every bank by at most $128N(H+W)/H^2$. This suffices to produce a table with **squared** relative error at most $7/8$ against equality, using $B-1$ fractional bits, one integer bit and the same unsigned readout everywhere. All choices are made before receiving the query.

**Cover.** Treat each field as a cyclic group. Adding the same translation to both ends of a field translates the hit set. While fewer than half the queries are covered, a uniform shift adds more than $H/2$ hits on average. Thus at most $r=\lfloor N/H\rfloor+1$ translations cover at least $N/2$ rows. The shifts act locally on each factor.

**Combine.** Set $D=2^{B-1}$. Take a linear combination of translated copies over $\mathbb Z/(2D)$ with one coefficient per copy for the entire table. Reading $z\in[0,2D)$ as $z/D$ reduces squared loss on the diagonal, relative to zero, by

$$
g(z)=1-(z/D-1)^2=z(2D-z)/D^2\ge0.
$$

Repeatedly double any nonzero word. The last value before zero must be $D$. Consequently, at each covered diagonal position some coefficient shift adds $D$ to that entry. Uniform coefficient vectors have translation-invariant law. Since $g(z)+g((z+D)\bmod 2D)\ge1$, every covered position has expected gain at least $1/2$. Summing gives a single choice with mean diagonal loss at most $3/4$. No invertibility of nonzero residues is required. The union of translated off-diagonal supports has at most $rW$ entries.

**Check.** Set $K=\lfloor32rW/N\rfloor+1$. For each label of each field choose $h_i(z)$ independently and uniformly modulo $K$, and let $h(x)=\sum_i h_i(x_i)$. Retain only entries with $h(x)=h(y)$. At a mismatched address at least one hash cell makes the difference uniform with all other cells fixed. Thus a single table leaves at most $N/32$ wrong entries. Unsigned readings are below 2, so the off-diagonal squared loss divided by $N$ is at most $1/8$, giving $7/8$ in all.

**Width.** For any original split $s$ with local tuples $z_s,z_{-s}$, set $h_s(z)=\sum_i s_i h_i(z_i)$. The checksum gate factors on every split as

$$
[h(x)=h(y)]=\sum_{j\in\mathbb Z/K}
 [h_s(z_s)=j]\,[h_s(z_{-s})=j].
$$

Each original product thus costs one product per translation and checksum value. Use integer coefficient representatives on the original $2^bX$, apply the gate and divide by $D$. This gives the stated unsigned readout modulo 2. The width multiplier satisfies

$$
rK\le r+32r^2W/N\le 2N/H+128NW/H^2\le128L/m^2.
$$

## Where the geometry enters

If a subsequence violates (1) by a fixed positive exponent $\eta$, every resulting bank has exponent at most $\rho_s+\delta-\eta+o(1)$. Pick common directions with minimum gap greater than $\delta-\eta/2$. The [multiple-split price argument](MULTICUT.md), using Theorems 5.8 and 8.1 of arithmetic tensor geometry and Feng's fixed-modulus amplification, forces relative error to tend to one, a contradiction. The new table has $1+b'/q'=B$, explaining the hypothesis on **total bits**. A bound on the old $b/q$ alone does not justify this step.

By itself the finite reduction only produces a better table. Conversely an error bound on the original table alone would not suffice. An arbitrarily small positive score on each correct entry, with zeros elsewhere, gives perfect lists and error arbitrarily close to one.

### Sharpness for a single bank

Allow one bank of width $R\le N$. Use the same $H\ge R$ labels on each side of its tuple space and divide them as evenly as possible into $R$ groups. Use one product per group, scoring 1 only when both labels are in that group. The rearrangement is a bijection preserving the diagonal. There are exactly $H$ hits and between $H^2/R$ and $2H^2/R$ nonzeros, by summing the squared group sizes. Thus $R/(2N)\le mP\le R/N$. With one bank $\delta=k-\rho$, so $R=d^{\rho+o(1)}$ matches the exponent. Sharpness for arbitrary multiple-bank budgets remains open.

## Reproduction

```sh
python shortlist.py
python -m unittest test_shortlist
```

The [reference program](shortlist.py) builds small tables explicitly. It groups covered rows by their last nonzero coefficient and exhausts the possible values of that coefficient when it is reached. Similarly group mismatches by the last differing hash cell. Each pair forbids just one value, so choose a least frequent forbidden value. The program reduces $K$ according to the actual number of wrong entries after combining the copies. It enumerates small words and whole tables and makes no runtime claim.

For three fields of two labels each, 4 products expand to 72. All 64 raw scores match the direct calculation. Relative squared error changes from $149/128$ to $9/16$. The [tests](test_shortlist.py) exhaust the 61,440 four-address binary tables and 4,032 two-address three-bit tables having at least one hit. They also check composite checksum moduli, fractional local factors, uneven lists and damaged certificates.

[Boost](TensorCuts/Boost.lean), [Cover](TensorCuts/Cover.lean), [Checksum](TensorCuts/Checksum.lean), [Shortlist](TensorCuts/Shortlist.lean) and [ListChannels](TensorCuts/ListChannels.lean) give the finite Lean reduction. The final theorem `list_to_lookup` measures the scores in grid units, enforces widths by the channel types and clears the loss denominators. The asymptotic inference, single-bank example and program implementation are supported by the text and tests.

# How much off-grid cancellation would beat the two-bank bound?

[中文](DESCENT.zh.md) · [Grid bound](BANKBITS.md) · [Lean](TensorCuts/Descent.lean) · [Certificates](descent.py)

In [Feng's two-bank problem](https://arxiv.org/pdf/2612.21913#page=133) the final sum has $b$ fractional bits. Either bank separately can contain arbitrary real numbers. How widely would non-grid values have to occur to improve on the [packing construction](PRECISION.md)?

For widths $\lfloor d^{6/5}\rfloor$, $q=2$ and bit exponent $\gamma<\sqrt2-6/5$, fixed positive improvement forces at least
$d^{\sqrt2-\gamma-o(1)}$ **exceptional entries in distinct rows and distinct columns of one of the two cuts**. An entry is exceptional if it is irrational or its reduced denominator contains more than $b$ factors of two. Odd factors, of any size, cost nothing here. This necessary condition holds with unrestricted real features. There is also a test for networks with irrational entries everywhere.

The sharp exponent is still unknown for the unrestricted problem. For instance at $\gamma=0.1$ we require a matching of size at least $d^{1.31421356\ldots-o(1)}$. A design having that matching could still fail.

## Two arrangements of the same entries

Take $d=2^n$, target $Y_{ijkl}=[i=k][j=l]$ and

$$
 X_{ijkl}=A_{ij,kl}+B_{il,kj},\qquad
 2^b X\in\mathbb Z,\qquad U-X\in2^q\mathbb Z.
$$

These conditions apply to each entry. Write $A+B$ for the sum after identifying the same four labels. Measure the real matrix ranks of $A$ and $B$ in their displayed cuts. A channel multiplies a function of its row by a function of its column. The order $kj$ within a column is immaterial. Let $g=1-\|Y-U\|_F^2/d^2$.

Choose an integer $h\ge b$. Call $x$ regular at $h$ if $2^h x$ is rational with odd reduced denominator. These numbers form an additive group containing every output-grid value. Hence the two banks have the same exceptional sites $E$ in the four-index array.

### Exact transfer

Suppose a real table $C$ has ranks $c_1,c_2$ in the two cuts and $A-C$ is regular at $h$. Move $C$ to the other bank. The table $B+C=X-(A-C)$ is also regular. The two ranks are now at most $r_1+c_1,r_2+c_2$, where $r_i$ are the original ranks.

Let $D$ be a common odd multiple of the denominators of both banks after multiplying by $2^h$. Choose an integer $u$ divisible by $D$ with $u\equiv1\bmod 2^{q+b}$. Multiplying the two transferred banks by $u$ puts both on the $2^{-h}$ grid at no further rank cost. Their sum is $uX$, with

$$
 uX-X=2^q\left(\frac{u-1}{2^{q+b}}\right)(2^b X)\in 2^q\mathbb Z.
$$

Thus **every original readout is preserved exactly**, even for the unsigned rule. This uses the grid on the sum. Without it an odd multiplier could change the readout.

A simple choice takes $C=A$ on $E$ and zero elsewhere. If $E$ is covered by $k$ rows and $\ell$ columns of a cut, the rank there is at most $k+\ell$. Keep the selected rows first, then the remaining entries in the selected columns. The two covers may be different. More generally one can seek any simultaneous low-rank correction $C$, even a dense one.

### Consequences for the original problem

Assume $r_i\le d^{\rho_i+o(1)}$, $c_i\le d^{\kappa_i+o(1)}$, and $1+h/q\le d^{\gamma+o(1)}$. Put $\sigma_i=\max(\rho_i,\kappa_i)+\gamma$. If $\sigma_1^2+\sigma_2^2<4$, then

$$
 g\le d^{-\delta+o(1)},\qquad
 \delta=\frac{\sqrt{8-(\sigma_1-\sigma_2)^2}-\sigma_1-\sigma_2}{2}.
$$

Indeed, apply the [per-bank bit theorem](BANKBITS.md) to the transferred banks. The geometric input is indispensable to this argument. The transfer proves exact equality of the observable residues. The bound excluding a gain comes from the [rate reduction](RATE.md), followed by [simultaneous pricing and arithmetic tensor geometry](MULTICUT.md) for the incompatible cuts. The elementary transfer alone places no restriction on $g$.

Return to $\rho_1=\rho_2=6/5$, $q=2$ and a sequence with $g$ bounded below by a positive constant. If $\gamma<\sqrt2-6/5$, then every correction has $\max(c_1,c_2)\ge d^{\sqrt2-\gamma-o(1)}$. Otherwise there would be a fixed exponent saving along a subsequence, contradicting the displayed bound. By the bipartite matching and vertex cover equality, the larger of the two maximum matching sizes of $E$ satisfies the same lower bound. Taking $h=b$ proves the opening claim.

One can also raise $h$. Suppose the exponent for $1+b/q$ is strictly below some $\gamma'<\sqrt2-6/5$. Take $h=\lceil q d^{\gamma'}\rceil$. In one cut a matching of size $d^{\sqrt2-\gamma'-o(1)}$ or larger must have more than $h$ binary denominator factors at every position, counting irrational entries as infinite. In particular, for rational banks the **sum of binary denominator lengths on one matching** must be at least $q d^{\sqrt2-o(1)}$. This is a statement about the given representation, without any inference about compressed storage.

## An exact test even for irrational banks

Let $a_z$ denote entries of $A$, and set

$$
 G_h(A)=\mathbb Z+\sum_z \mathbb Z\,2^h a_z\ \subseteq\ \mathbb R.
$$

For $N=q+b\ge1$, the following are equivalent.

1. $1/2\notin G_h(A)$.
2. An additive map $f:\mathbb R\to\mathbb R$ exists with $f(1)\in1+2^N\mathbb Z$ and $2^h f(a_z)\in\mathbb Z$ at every site.

**Proof.** If the map exists it sends $G_h(A)$ into the integers, while $f(1/2)=f(1)/2$ is a half-integer. Conversely, take an integer basis of the finitely generated torsion-free group $G_h(A)$. Some coordinate of 1 must be odd, or dividing all its coordinates by two puts $1/2$ in the group. Take that coordinate times its modular inverse modulo $2^N$. This integer-valued additive map extends to the reals since the additive group of reals is divisible. Equivalently the integer basis is rationally independent, so extend it to a rational basis and assign zero to the extra vectors. This proves the equivalence.

Additivity implies rational linearity. Hence $f(X)=f(1)X$ and applying $f$ to both banks preserves $U$ exactly. Both transformed banks are on the $2^{-h}$ grid since $h\ge b$. Multiplicativity of $f$ is neither used nor generally true. Rank can grow, so a separate argument is required.

* If a channel has rational values on one side, applying $f$ to its other side suffices. Either side can be rational independently in each channel. A side spanning $t$ dimensions over $\mathbb Q$ can first be expanded into $t$ rational sides, absorbing the basis elements into the opposite factors.
* If the entries of a bank lie in a rational vector space of dimension $s$, then $\operatorname{rank} f(A)\le s\operatorname{rank} A$. Use actual spanning rows in a rank factorization, then expand each such row in the given rational basis. A single space containing the entries of $A$ and 1 also contains every entry of $B$ because $X$ is rational.
* If the test succeeds only after subtracting $C$ from $A$, the ranks of $f(C)$ have to be added to those of $f(A),f(B)$. The same row and column covers control these costs, since $f(0)=0$.

In particular, if $1/2\notin G_b(A)$ and $s=d^{o(1)}$, or if the test passes and each channel already has a rational side, the [sharp bit threshold](BANKBITS.md) applies even to dense irrational tables. For a rational bank the test at $h$ agrees exactly with regularity at every site. A rational with even reduced denominator generates $1/2$ together with 1 by taking half its denominator times the rational and subtracting an integer.

### Small witnesses and many disjoint witnesses

Write the numbers $2^h a_z$ as rational vectors in an independent basis of size $s$ starting with 1. The following procedure either finds the map on that space or writes $1/2$ using 1 and **at most $s$ entries**.

Eliminate all nonconstant coordinates in order. For a nonzero column choose an active pivot whose nonzero coefficient has smallest exponent of two in its rational factorization (numerator exponent minus denominator exponent). Every elimination multiplier then has odd denominator. Record the original rows used. Each active row uses its own original row and at most one original pivot per eliminated column.

If a remaining constant $p/r$ in lowest terms has even $r$, multiply its row by $r/2$ times a common odd multiple of the history denominators. The result is an odd half-integer with integer coefficients on the original rows. Adjust the constant term. Otherwise, set the image of 1 to 1 provisionally and back-substitute so every pivot maps to zero. The original rows now have images with odd denominators. Multiply by a common multiple of those denominators congruent to 1 modulo $2^N$ as above. The support bound can be tight. Use $s-1$ independent nonconstant basis elements and their sum plus $1/2$. All $s$ entries are needed.

Suppose $s\le d^{\tau+o(1)}$, $\rho_i=6/5$ and $\gamma+\tau<\sqrt2-6/5$. A constant positive gain forces at least

$$
 d^{\sqrt2-\gamma-\tau-o(1)}
$$

pairwise site-disjoint witnesses, each of size at most $s$ (the constant 1 is free). Indeed, take a maximal disjoint family of size $p$. Zeroing the union in $A$ eliminates all witnesses, by the support bound. Move those entries to $B$. Under the resulting map, each bank has rank at most $s r_i+sp$, since the moved table is supported on at most $sp$ entries. A fixed exponent saving in $p$ on a subsequence would again contradict the per-bank theorem. This argument allows every individual entry to be irrational.

## Reproduction

```sh
python descent.py
python -m unittest test_descent
```

The example uses four symbols, $q=2,b=h=3$ and the basis $(1,\sqrt2)$. The two real banks contain irrational terms and rational offsets involving $2^{-160}$. A two-site witness obstructs a projection before transfer. Moving 16 entries costs ranks $(1,4)$, certified also by minimum covers in each cut. The resulting map sends 1 to 5985, congruent to 1 modulo 32. The original ranks are $(7,8)$, the projected ranks $(6,5)$. All 256 raw totals change. All 256 unsigned readouts agree exactly. Signed exterior-algebra inputs come from [the packing example](fold.py).

[The checker](descent.py) expects exact rational coordinates in a supplied independent basis. It does not infer independence from floating-point data. [Tests](test_descent.py) compare elimination with an independent integer column basis on 8,192 cases and both cover certificates with exhaustive search on all 512 supports of size $3\times3$.

Lean proves the [half criterion](TensorCuts/HalfTest.lean), [rank bounds](TensorCuts/AdditiveRank.lean), [covers](TensorCuts/RowCover.lean), [two-cut transfer](TensorCuts/Descent.lean) and [arbitrary real exceptions](TensorCuts/OddParts.lean). The executable elimination, short-witness argument, use of matching duality and asymptotic consequences are written proofs or checks. The results give necessary conditions on low-precision improvements. They do not prove such improvements exist.

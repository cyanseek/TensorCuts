# What if one can measure the precision of each retrieval bank?

[中文](BANKBITS.zh.md) · [Precision upper bound](PRECISION.md) · [Gain theorem](RATE.md) · [Lean converse](TensorCuts/BitBudget.lean) · [Lean construction](TensorCuts/MixedPacking.lean) · [Exact checks](bankbits.py)

At width $\lfloor d^{6/5}\rfloor$ per bank and $q=2$, **the sharp fractional-bit exponent is $\sqrt2-6/5\approx0.214214$ if each bank is on the grid**. In fact, it suffices to check the final score and **one** of the two banks. The same exponent governs a different resource, the number of bits bounding each bank's magnitude before reduction, even with arbitrary real features and unlimited fractional precision.

[Feng, §14.1](https://arxiv.org/pdf/2612.21913#page=94) only imposes a grid on the sum. The [original question in §20.1](https://arxiv.org/pdf/2612.21913#page=133) remains open between $\sqrt2-7/5$ and $\sqrt2-6/5$. The result below gives a necessary condition for an improvement in that model. Both banks would have to escape every sufficiently small common denominator, and at least one would have to contain an enormous entry.

A [stronger necessary condition](DESCENT.md) only counts powers of two in denominators. It allows arbitrary real exceptions and bounds the size of a matching they must contain.

## Statement

Use the [multicut model](MULTICUT.md). A query and a candidate address each have $k$ fields from an alphabet of size $d=2^n$, with $k$ fixed and $N=d^k$. The target $Y$ tests equality in every field. In bank $s$, the signs $s_i$ select one endpoint per field for $\pi^L_s$ and the complementary endpoints for $\pi^R_s$. The same channel $h$ joins the two local factors for all inputs $z$,

$$
 A_s(i,j)=\sum_{h=1}^{m_s}a_{sh}(i)b_{sh}(j),\qquad
 X(z)=\sum_s A_s(\pi^L_s z,\pi^R_s z),\qquad U-X\in M\mathbb Z,\quad M=2^q.
$$

The last relation is entrywise and $q\ge1$ may grow. We bound the gain $g=1-\|Y-U\|_F^2/N$ over returning zero, allowing the best lift separately at every entry.

Give each bank a nonnegative integer budget $B_s$. **Each bank can choose either test independently.**

* All entries of $A_s$ have absolute value at most $2^{B_s}$. The entries can be irrational.
* There exists a positive integer $D_s\le 2^{B_s}$ with $D_s A_s$ integral. Entries can be arbitrarily large. Odd denominators are allowed.

The tests concern the bank after summing its products and before modular reduction. They require no bounds on the original factors. No grid assumption on $X$ is needed.

Assume $m_s\le d^{\rho_s+o(1)}$ and $1+B_s/q\le d^{\gamma_s+o(1)}$, with nonnegative fixed exponents. Put

$$
 \sigma_s=\rho_s+\gamma_s,\qquad
 \delta=\sup_{\|u_i\|=1}\min_s\left(\left\|\sum_i s_i u_i\right\|-\sigma_s\right).
$$

**Converse.** If $\delta>0$, then $g\le d^{-\delta+o(1)}$.

**Construction.** Suppose there is an integral product decomposition with at most $d^{\sigma_s+o(1)}$ terms in each prescribed cut, whose sum is $Y$ modulo $M$. Then there are designs of widths at most $\lfloor d^{\rho_s}\rfloor$ with **both** tests at budgets of the stated exponents and with uniform error $O(d^{-A})$ for any prescribed constant $A>0$. They use a fixed unsigned readout. The budgets may depend on $A$. This is a result about exponents, allowing subpolynomial factors in the bit counts.

### Consequences

For two fields use $ij\mid kl$ and $il\mid jk$, with target $[i=k][j=l]$. The sum and difference of two unit vectors have squared lengths summing to 4. Every nonnegative pair on that circle occurs. Hence the threshold is exactly

$$
 (\rho_1+\gamma_1)^2+(\rho_2+\gamma_2)^2=4.
$$

Inside the circle, the distance parameter in the converse is
$\delta=(\sqrt{8-(\sigma_1-\sigma_2)^2}-\sigma_1-\sigma_2)/2$.
Indeed, both lengths can reach their respective budgets plus $x\ge0$ exactly when $\sum_s(\sigma_s+x)^2\le4$. At or above the threshold, take a coordinatewise smaller or equal point on the circle and use the [integral shifted crossing theorem](PRECISION.md). An endpoint only needs one bank listing the matches.

In the opening example a common bit exponent of $0.1$ implies $g\le d^{-0.11421356\ldots+o(1)}$. The [previous sum-grid lower bound](https://arxiv.org/pdf/2612.21913#page=101) does not rule out $0.1$. At $\sqrt2-6/5$ one can make even the worst row's absolute error sum vanish, by taking $A>2$. For three fields with any one of the four banks missing the common threshold is $\rho+\gamma=2$. With all cuts for any fixed $k$ it is $\sqrt k$. For the latter lower bound take orthogonal directions. For the construction start with one equality wire of exponent 1 and cross each current wire of exponent $\sqrt j$ with the next field of exponent 1 using a balanced shift. Each child has exponent $\sqrt{j+1}$. The [integral two-wire law and contraction argument](MULTICUT.md) preserve the endpoint assignments. We make no general sufficiency claim for arbitrary lists of unequal exponents.

### What would beating the bound on the sum alone require?

Fix the opening widths and $q=2$. Write $\delta_0=\sqrt2-6/5$. Suppose $X$ lies on the $2^{-b}$ grid, $1+b/q\le d^{\gamma+o(1)}$ with $\gamma<\delta_0$, and the error stays bounded away from 1 on the good side. For **every** $0<\eta<\delta_0$ and all sufficiently large $d$ in such a sequence,

1. neither bank admits a common denominator at most $2^{q d^{\delta_0-\eta}}$,
2. some bank has an entry of absolute value greater than $2^{q d^{\delta_0-\eta}}$.

Indeed if $D$ clears one bank, $D2^b$ clears the other. The two bit exponents are at most $\max(\gamma,\delta_0-\eta)<\delta_0$, contradicting the converse. Bounding both magnitudes would give the same contradiction directly. Thus a second grid check is enough even if that grid differs from the output grid. Large factors alone are irrelevant if they cancel within each bank.

For example, two constant rank-one banks $T+\sqrt2$ and $1-T-\sqrt2$ sum to an integer for arbitrary $T$. This illustrates the missing implication. It does not show that the resulting table lacks another low-budget representation.

## Proof of the converse

Choose an integer $t\ge q$, $H=2^t$, $L_s=4+\lfloor B_s/t\rfloor$. Let $r_s$ be the real rank of $A_s$ in its own cut. We will produce integer matrices $P_s$ and a lift $V$ of $\sum_s P_s(\pi^L_s z,\pi^R_s z)/H^2$ modulo $M$ such that

$$
 \operatorname{rank}_{\mathbb R} P_s\le r_s L_s,\qquad
 \|U-V\|_\infty\le \frac{\sum_s r_s(L_s+1)}H. \tag{1}
$$

**Factor normalization.** In each bank seek at most $r_s$ products $ab$ with $H|a|<H^{L_s}$ and $|b|\le1$ whose sum is congruent to $A_s$ modulo $M$. The inequality $t(L_s-1)>B_s+2q$ leaves enough room.

* Under the magnitude test, select $r_s$ spanning rows. On these rows, choose $r_s$ columns maximizing the absolute determinant. These actual columns supply the left factors. In the expansion of any column in that basis, each coefficient has absolute value at most 1 by Cramer's rule. Equality on the rows implies equality everywhere.
* Under the denominator test, take a basis over $\mathbb Z$ of the column module of $D_s A_s$. This free module has rank at most $r_s$, since restriction to $r_s$ spanning rows embeds it into $\mathbb Z^{r_s}$. This gives integer factors $\ell,h$ even if the original ones were real. Reduce each independently to $[0,MD_s)$ modulo $MD_s$, obtaining $\ell',h'$. The dot product divided by $D_s$ changes by an integer multiple of $M$. Use $a=M\ell'$ and $b=h'/(MD_s)$. Then $|a|\le D_sM^2$ and $|b|\le1$.

**Only one factor needs digits.** Use the sign of $a$ on every base-$H$ digit $e_i$ of $\lfloor H|a|\rfloor$. Replace $ab$ by

$$
 H^{-2}\sum_{i=0}^{L_s-1}e_i\lfloor H^{i+1}b\rfloor.
$$

Truncating $a$ costs at most $1/H$. Rounding each rescaled $b$ costs at most $1/H$ more since $|e_i|<H$. Each new product still has the original split. Thus the numerator rank grows by at most $L_s$, with a common grid of $2t$ fractional bits regardless of the initial budgets.

**Preserve the lift.** Write the normalized bank as $A_s+M z_s$. If $U=X+Mw$, use $w-\sum_s z_s$ with the new numerator, evaluating all entries in their respective cuts. The triangle inequality gives (1). One must allow a changed lift in this converse. With $M=2$, $H=256$, a single score $-1/257$ can round to zero. The lift near $2-1/257$ is 2, whereas taking the unsigned residue again would return 0.

**Geometric step.** Take $t=q+Cn$ with $C$ a sufficiently large fixed integer. Then $L_s\le4+B_s/q$, and $1+2t/q=O(n)$. Since $r_s\le m_s$, (1) gives exponents at most $\sigma_s$ and arbitrarily small polynomial error. Specifically
$|\|Y-U\|_F-\|Y-V\|_F|/\sqrt N\le\sqrt N\|U-V\|_\infty$.
For positive gain choose $C$ so this is $O(d^{-\delta-1})$. The corresponding gains then differ by $O(d^{-\delta-1})$ because the original relative error is at most 1.

Apply the [gain theorem](RATE.md) to $V$. Its amplification keeps the same cuts. The exclusion uses a simultaneous Euclidean placement, [arithmetic tensor geometry, Theorems 5.8 and 8.1](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L2031-L2064) and [Feng, Lemma 14.3b](https://arxiv.org/pdf/2612.21913#page=100) as detailed in the [spectral comparison](MULTICUT.md). This proves the claimed rate. Dropping that step leaves a change of representation with no exclusion. For a concrete failure of raw rank tests see the [three-field example](RANKTESTS.md).

## Proof of the construction

Let $R_s$ be the original counts, $R=\sum_sR_s$, $m_s=\lfloor d^{\rho_s}\rfloor$, $\ell_s=\max(1,\lceil R_s/m_s\rceil)$, $n_s=\ell_s-1$. Take $H=2^t$, $t=2q+Cn$. Reduce every integer factor modulo $M$ and use the [opposite digit order](PRECISION.md) in groups of length $\ell_s$, dividing each bank by $H^{n_s}$. Each packed factor before division is below $H^{\ell_s}$, so the bank has a common denominator $H^{n_s}$ and magnitude at most $m_s H^{n_s+2}$. One may take
$B_s=t(n_s+2)+\lceil\log_2 m_s\rceil$ for both tests. Since $\ell_s\le d^{\gamma_s+o(1)}$ and $t/q=O(n)$, this fits the exponents. A common dyadic output grid needs only $t\max_s n_s$ fractional bits.

The intended diagonal terms in each group are unchanged modulo $M$. Higher powers vanish modulo $M$. The remaining terms sum over all banks to a number between 0 and $R(M-1)^2/(H-1)$. For $C$ large enough this is $O(d^{-A})$ and less than 1. As each target entry is an integer in $[0,M)$, the unsigned residue is exactly $Y$ plus that tail. This proves the simultaneous claim for all entries.

## How to check it

```sh
python bankbits.py
python -m unittest test_bankbits
```

On the four-symbol example, eight signed products pack to ranks $(2,2)$ using $(120,60)$ fractional bits. Of 256 entries, 41 change under the first modular reduction. At $t=12$ the converse uses a 24-bit common fractional grid and $(28,18)$ product slots. The observed numerator ranks are $(4,4)$. Exactly 24 lifted entries change, by at most $9/2^{60}$ compared with the bound $25/2048$. The example checks the finite transformations. It does not estimate the asymptotic threshold.

[Tests](test_bankbits.py) include both factorizations on all 729 ternary $2\times3$ matrices, large signed entries with odd denominators, a wrap boundary and a zero bank. The reference program uses exact rational arithmetic and determinant-increasing column exchanges for the bounded case.

The Lean results include the [integer lattice](TensorCuts/BankLattice.lean), [maximum minor](TensorCuts/BankVolume.lean), [digit approximation](TensorCuts/Window.lean), [residue normalization](TensorCuts/ResidueBank.lean), [bank summation](TensorCuts/BankCompiler.lean), [finite bound (1)](TensorCuts/BitBudget.lean), [packing bounds](TensorCuts/PackingSide.lean) and [combined unsigned readout](TensorCuts/MixedPacking.lean). See [audit](Audit.lean). The asymptotic passage, spectral input and existence of the initial shifted crossings are written arguments or cited results. The theorem counts products and bit budgets. It gives no runtime or training claim.

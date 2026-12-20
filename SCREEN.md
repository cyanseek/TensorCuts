# Which correlated query laws preserve a lookup lower bound?

[中文](SCREEN.zh.md) · [Counterexample](INDUCED.md) · [Integer certificates](screen.py) · [Index](README.md)

Near-uniform queries can permit [exact retrieval with nearly linear width](INDUCED.md). Yet for queries conditioned on an **odd binary inner product**, the entire uniform-query lower-bound region survives when the fractional bit count is sublinear in the number of address bits. These two phenomena can be separated by the rank needed to select the observed rows **modulo the register grid**.

We give a finite reduction to uniform queries, an exact cost formula for parity, and a sharp width–precision tradeoff for the crossed bank alone. The matching exponents below are for a class of masks. Cost of a particular masking operation need not equal the least cost of retrieval.

## A finite reduction

In the [two-bank model](PRECISION.md), let $E$ be a binary $d\times d$ query mask of density $p>0$. Write $L_E(U)$ for the average squared row error on its ones, with **all** $d^2$ candidate scores checked in each row. Let $\mathcal E(m,v;b,q)$ be the infimum of the relative Frobenius error for uniform queries. Define

$$
R_h(E)=\min\{\operatorname{rank}_{\mathbb R} W: W\in\mathbb Z^{d\times d},\quad W\equiv E\pmod{2^h}\}.
$$

For every integer $1\le q'\le q$ set $h=b+q'$. Then

$$
p(1-L_E(U))\le 1-\mathcal E(m,v R_h(E);b,q')^2.
$$

**Proof.** Pick a minimizing lift $W$. Multiply the unwrapped table $X$ by $W_{ij}$ and the readout $U$ by $E_{ij}$. The first bank absorbs $W$ into the factor at $(i,j)$. In the crossed bank expand $W_{ij}=\sum_{t=1}^{R_h}a_t(i)b_t(j)$ and multiply the factors at $(i,l)$ and $(j,k)$ respectively by $a_t(i)$ and $b_t(j)$. This explains the two different width costs.

The new unwrapped sum remains on the grid. The new lift is legal since

$$
E_{ij} U_{ijkl}- W_{ij} X_{ijkl}
=E_{ij}(U_{ijkl}-X_{ijkl})+(E_{ij}-W_{ij})X_{ijkl}
$$

is a multiple of $2^{q'}$. In the second term the $b$ extra divisibility bits cancel the grid denominator. Only the final sum needs to lie on the grid. The new uniform squared loss is $1-p+p L_E(U)$, proving the claim. See [Screen.lean](TensorCuts/Screen.lean). Mixtures of uniform-on-mask laws inherit the estimate by averaging for the **same** original table.

## Odd inner products

Take $d=2^n$, identify labels with subsets of $[n]$ and let $E_{xy}=[|x\cap y|\text{ is odd}]$. For every positive $h$,

$$
R_h(E)=\sum_{s=1}^{\min(n,h)}\binom ns.
$$

Write $Z_{xS}=[S\subseteq x]$. The identity $1-2E_{xy}=(-1)^{|x\cap y|}$ and the binomial theorem give

$$
E_{xy}=\sum_{\varnothing\ne S\subseteq[n]}(-2)^{|S|-1}Z_{xS}Z_{yS}.
$$

Keep only $1\le |S|\le h$. All discarded coefficients are multiples of $2^h$, giving the upper bound.

For the reverse inequality restrict an arbitrary lift to the principal submatrix indexed by these same small nonempty subsets. On this set $Z$ is square and unit triangular in an order refining size. The restricted lift is

$$
Z\operatorname{diag}((-2)^{|S|-1})Z^{\mathsf T}+2^h N,\quad N\text{ integral}.
$$

Multiply on the left by the integral $Z^{-1}$ and divide row $S$ by $(-2)^{|S|-1}$. The resulting integer matrix is $Z^{\mathsf T}$ modulo two and therefore has odd determinant. Thus the indicated minor never vanishes. [Parity.lean](TensorCuts/Parity.lean) proves the formula, including minimization over all integer lifts measured by **real** rank.

### Consequence for the two banks

Each nonzero first label has exactly $d/2$ partners, so $p=(d-1)/(2d)$. This law is outside the mixture class of [Feng, Proposition 18.1](https://arxiv.org/pdf/2612.21913#page=120). Indeed if a rectangle $A\times B$ lies in the support and $B$ spans dimension $t$ over the binary field, fixing one $a_0\in A$ makes every $a-a_0$ orthogonal to that span. Thus $|A|\le 2^{n-t}$ and $|B|\le2^t$. No such rectangle supports a product law with both maximum marginal probabilities $O(1/d)$. Zero mass off the mask forces almost every component of any mixture to respect its support.

Take $q'=1$ even when the register is much wider. If $b=o(n)$, then $R_{b+1}=2^{o(n)}$ by the binomial sum bound (for $h\le n/2$, it is at most $(en/h)^h$). Also $1+b=2^{o(n)}$. Consequently for $m\le d^{\rho+o(1)},v\le d^{\sigma+o(1)}$ and $\rho^2+\sigma^2<4$, the reduction and [Feng, Corollary 14.4](https://arxiv.org/pdf/2612.21913#page=103) give optimal loss tending to one. This step relies on the cited uniform theorem and its [arithmetic tensor geometry](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026) inputs. They are not re-proved here. More generally a mask of density bounded below and $R_{b+q'}\le d^{\tau+o(1)}$ gives this conclusion when $\rho^2+(\sigma+\tau)^2<4$ and $1+b/q'=d^{o(1)}$.

## Sharp tradeoff for one crossed bank

Set $m=0$. Fix $0\le\tau\le1$ and a positive lower bound on density strictly less than one. Permit the most favorable masks with $R_{b+q}(E)\le d^{\tau+o(1)}$. At width cap $v=\lfloor d^a\rfloor$, $a\ge0$, the least exponent of $1+b/q$ allowing a fixed gain over loss one is

$$
\gamma_*=\max(0,2-\tau-a).
$$

**Necessity.** After screening with $q'=q$, the unwrapped matrix in the $(i,l)\mid(j,k)$ arrangement has rank at most $v R_{b+q}$. Permute the columns to make the target the identity of order $d^2$. A fixed supported gain implies a fixed uniform gain by the density condition. The [one-matrix determinant bound](https://arxiv.org/pdf/2612.21913#page=24) gives $v R_{b+q}(1+b/q)=\Omega(d^2)$.

**Sufficiency.** Split each label into a prefix of size $D=2^{\lfloor\tau n\rfloor}$ and a suffix of size $s=d/D$. For $\tau>0$ take the [regular induced matching construction](INDUCED.md) on the prefixes and ignore suffixes in the query mask. Its density tends to one and its ordinary rank is at most $D$ because the mask has at most $D$ distinct rows. This bounds the lift rank at every precision. At $\tau=0$ use the singleton complete prefix graph.

Use one crossed product per prefix color and ordered pair of suffixes $(u,w)$. The first factor tests the prefix color at $(i,l)$ and suffixes $(u,w)$. The second tests the same color at $(k,j)$ and those same suffixes in that order. This enforces $i_{\rm suffix}=k_{\rm suffix}$ and $j_{\rm suffix}=l_{\rm suffix}$. The whole score table is binary and exact on the masked queries. The product count is at most $D^{1+o(1)}s^2=d^{2-\tau+o(1)}$. [Fold this list](PRECISION.md) into the cap to get vanishing error with the stated precision exponent. Even $q=1$ works.

## Check a specific mask

The [standard local Smith form calculation](https://www-ljk.imag.fr/membres/Jean-Guillaume.Dumas/Publications/Valence_ISSAC2000.pdf) counts invariant factors nonzero modulo $2^h$. The implementation [screen.py](screen.py) also issues independently checkable certificates for $R_h$.

```sh
python screen.py --parity 6 --bits 2 --save parity-proof.json
python screen.py --parity 6 --bits 2 --check parity-proof.json
python screen.py --shell --bits 2
python -m unittest -v test_screen
```

Use a new path with `--save`. For another square integer matrix use `--matrix` with a JSON array of rows. For $n=6$, parity costs $6,21,41,56,62,63$ at precisions one through six. The six-bit [distance shell](INDUCED.md) costs 64 even at one bit.

For a claimed cost $r$, the checker takes $L,Q$ of size $d\times r$, $R,P$ of size $r\times d$, and nonzero diagonal weights $w_i$. It verifies

$$
LR\equiv E,\qquad PEQ\equiv\operatorname{diag}(w),\qquad
2w_i\mid 2^h,
$$

where both congruences are modulo $2^h$. The integer product $LR$ gives a lift of rank at most $r$. For any lift $W$, dividing row $i$ of $PWQ$ by $w_i$ gives an integer matrix equal to the identity modulo two. Thus $PWQ$ has full rank. [LiftCert.lean](TensorCuts/LiftCert.lean) proves both implications.

To find certificates, pivot on a nonzero residue with the least power of two dividing it. Multiply its row by the inverse of the odd part, then clear the column and row by subtraction. The pivot divides all remaining entries. Track the invertible row and column transformations and their inverses. Their first $r$ rows and columns give $P,Q$. Undo the transformations on the surviving diagonal to obtain $L,R$. Thus such certificates always exist. The checker does not rely on the pivot algorithm.

The solver, asymptotics and distributional consequences are written arguments with exact finite tests. Lean covers the finite screening identities, the parity formula, the certificate implications and the [finite crossed-bank converse](DETERMINANT.md). The [tests](test_screen.py) also count finite images at neighboring precisions independently of elimination. Increasing $h$ by one doubles each active cyclic image factor, so the image-size ratio is $2^{R_h}$.

# When register wraps can restore rank

[中文](DETERMINANT.zh.md) · [Main statement](TensorCuts/TwoErrors.lean) · [Query bounds](TensorCuts/QueryBound.lean)

This is a formalization of the determinant argument in [P. Feng, Section 4.3, p. 24](https://arxiv.org/pdf/2612.21913#page=24), which sharpens Theorem 2.1 of [Arithmetic tensor geometry](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026). We give the general scale and modulus version and apply it to two finite questions about dependent queries. The proof runs inside Lean and Mathlib without importing a tensor lower-bound theorem.

## The matrix inequality

[Retaining the decoded rank](GAIN.md) also yields a linear bound even at arbitrarily small gains.

Let $X,U$ be real square matrices of order $N$. Let $S\ge1,M\ge2$ be integers. Assume $SX$ is integral and $U-X$ is entrywise in $M\mathbb Z$. For $0\le a\le1$ with $\|I-U\|_F^2\le a^2N$,

$$
(1-a^2)N\big(\ln M-\ln(1+a)\big)
 \le \operatorname{rank}(X)\big(\ln S+\ln M\big).
$$

At $S=2^b,M=2^q$ this gives $(1-a^2)N(q-\log_2(1+a))\le(b+q)\operatorname{rank}(X)$. Write $f(a)=(1-a^2)(1-\log_2(1+a))$. Then $f(a)N\le(1+b/q)\operatorname{rank}(X)$, with $f(a)>0$ whenever $0\le a<1$, including at $q=1$.

1. Set $s=\operatorname{rank} U$, $r=\operatorname{rank} X$. A full-column-rank submatrix $B$ spanning the image of $U$ gives the projection $P=B(B^\top B)^{-1}B^\top$. The trace identity $\|I-U\|_F^2=N-s+\|P-U\|_F^2$ implies $s\ge(1-a^2)N$ and $\|U\|_F^2\le(1+a)^2s$. See [Minor.lean](TensorCuts/Minor.lean).
2. Choose a nonzero minor $D$ of order $s$. Expand the corresponding determinant of $SU=SX+SMZ$ by rows with $Z$ integral. Any term using more than $r$ rows from $SX$ is zero. Therefore $(SM)^{\max(0,s-r)}\le S^s|D|$. See [Divisible.lean](TensorCuts/Divisible.lean).
3. Hadamard's inequality on the selected rows followed by the arithmetic-geometric mean inequality gives $|D|\le(1+a)^s$. Compare and take logarithms. The proof also handles the empty minor. See [Volume.lean](TensorCuts/Volume.lean) and [TwoErrors.lean](TensorCuts/TwoErrors.lean).

## What follows for lookup

Use the [two-bank model](PRECISION.md). The target is $1_{i=k}1_{j=l}$. Write $e_{ij}$ for the sum over $k,l$ of the squared errors in the decoded table $U$. All four indices range over $d$ labels. Only the total score has a grid constraint. The widths are $m$ for $(i,j)\mid(k,l)$ and $v$ for $(i,l)\mid(j,k)$.

* **Bounded weights.** Fix $i=k$ and restrict $j,l$ to the same set of labels for which $e_{ij}\le a^2$. Every product in either bank now costs one rank. The target restricted this way is the identity, and deleting the remaining output coordinates can only lower the error. For arbitrary $0\le w_{ij}\le C$, discarding nonpositive terms and summing the inequalities over $i$ gives

$$
 f(a)\sum_{ij} w_{ij}(a^2-e_{ij})
 \le dCa^2(m+v)(1+b/q).
$$

Take $w_{ij}=d^2\pi_{ij}$ and $a^2=1-\eta/2$ for a loss at most $1-\eta$ with $\eta>0$. This proves the finite inequality behind the [favorable-law converse](INDUCED.md). No independence of the query fields is required.

* **Screened crossed bank.** Set $m=0$. Let $E$ be binary and $W$ any integer matrix congruent to $E$ modulo $2^{b+q}$. If $\sum_{ij} E_{ij}(1-e_{ij})\ge(1-a^2)d^2$, then

$$
 f(a)d^2\le v\operatorname{rank}_{\mathbb R}(W)(1+b/q).
$$

Apply the [screen](SCREEN.md) and flatten with rows $(i,l)$ and columns $(k,j)$. The squared errors on suppressed queries now equal one, and the matrix target is again the identity. A fixed positive average improvement on a mask of density bounded below suffices for a fixed $a<1$.

These two finite implications are `TensorCuts.MatrixBound.diffuse` and `TensorCuts.MatrixBound.masked_bound` in [QueryBound.lean](TensorCuts/QueryBound.lean). The limits and the choice of a query law are written arguments. Neither implication proves the general two-bank uniform arc.

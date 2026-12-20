# One table passes every coordinate-submatrix rank test

[中文](RANKTESTS.zh.md) · [Lookup and price bounds](MULTICUT.md) · [Finite check](multicut.py)

Consider $k$ pairs of terminals of size $d$. A bank receives one terminal from each pair on each side. Its width counts products of a function on one side and a function on the other. The target $Y$ is 1 exactly when every pair agrees. In a test, choose **any** partition of the $2k$ terminals into rows and columns, flatten the tensor and retain arbitrary subsets of the rows and columns.

**Claim.** With width $d$ per bank there is one integer parameter choice for which the rank over the reals on every such submatrix of the raw scores is at least the corresponding target rank. This holds with all $2^{k-1}$ banks, and also for $k=3$ after deleting any one bank. In fact every nonzero square minor of the target stays nonzero at the same position. The determinants need not keep their values or signs.

[Feng, Proposition 14.2](https://arxiv.org/pdf/2612.21913#page=96) proves the two-field result by constructing blocks. We use a kernel argument with successive matrix reshapes. The rank example itself requires no arithmetic tensor geometry. Its purpose is to test what a rank-only lower bound could see.

## Reduce to a principal minor

Fix a test. Suppose $t$ pairs are split between rows and columns. Unsplit pairs have to match internally. After zero rows and columns are removed, the target has all-ones blocks indexed by the $t$ split labels. Up to ordering, a nonzero square minor takes one row and one column from each block in a nonempty set $J\subseteq[d]^t$. It suffices to make **this** minor nonzero for one assignment. Ignore unsplit variables in the factors. If $t=0$ a single constant suffices. Otherwise orient the $t$ pairs so that their row terminals come first.

For $S\subseteq[t]$ let $\Gamma_S$ exchange row and column on those pairs, a partial transpose. A tensor $\Gamma_S(ff^{\mathsf T})$ is one permitted product on the corresponding split. Its complement gives the same tensor. With all banks, every $S$ is available. With three out of four banks and $t<3$, every orientation on the split pairs still has a surviving extension.

Choose a family $\mathcal C$ of available splits, without complements repeated. Use $d$ independent column vectors of variables $f_{S,h}$ of length $d^t$ per split and form the symmetric matrix

$$
M=\sum_{S\in\mathcal C}\sum_{h=1}^d\Gamma_S(f_{S,h}f_{S,h}^{\mathsf T}).
$$

Work in the rational function field over $\mathbb Q$ of all $N=|\mathcal C|d^{t+1}$ variables. If the principal minor on $J$ is identically zero, choose a nonzero rational kernel vector of that submatrix, extend by zero outside $J$, and normalize one nonzero coordinate to 1. Call the resulting tensor $z$. It obeys $(Mz)|_J=0$.

## Count constraints from the kernel

Write $Z_S$ for the reshape of $z$ with indices in $S$ on the rows. Denote its rank by $r_S$. Reshape $f_{S,h}$ the same way as $F_{S,h}$. Differentiate $z^{\mathsf T}Mz=0$ with respect to any entry of this $f_{S,h}$. Terms differentiating $z$ vanish by symmetry and the support on $J$. The gradient of the remaining quadratic form is

$$
2 Z_S F_{S,h}^{\mathsf T} Z_S=0.
$$

Indeed the contribution before differentiation is $\sum_{a,b,c,e} z_{ab}z_{ce} f_{cb}f_{ae}$ in the reshaped coordinates. With $z$ fixed, the linear map $F\mapsto Z_S F^{\mathsf T}Z_S$ has rank $r_S^2$ by changing bases to the rank normal form. These equations involve disjoint variable blocks for distinct $(S,h)$. Over $\mathbb Q(z)$ solve for $d\sum_S r_S^2$ variables in terms of the others. The total transcendence degree over $\mathbb Q$ is $N$. Consequently

$$
\operatorname{trdeg}_{\mathbb Q}\mathbb Q(z)\ \ge\ d\sum_{S\in\mathcal C} r_S^2. \tag{1}
$$

There is no independence assumption between $z$ and the variables in this step.

## Count parameters along a chain

Order the split labels and let $r_j$ be the rank after the first $j$, with $r_0=r_t=1$. A tensor with these ranks has a tensor-train representation with $d\sum_{j=1}^t r_{j-1}r_j$ entries. To see this, let $U_j$ be the span of columns in the $j$-th reshape. Then $U_j\subseteq U_{j-1}\otimes K^d$ over the rational function field $K$, because fixing label $j$ gives columns at step $j-1$. Write bases in these inclusions, using $1$ at the start and $z$ at the end. Successive substitution gives the representation. Divide the first array by one nonzero entry and recover $z$ from the result by normalizing its distinguished coordinate. This saves one parameter. Hence

$$
\operatorname{trdeg}_{\mathbb Q}\mathbb Q(z)
 \le d\sum_{j=1}^t r_{j-1}r_j-1
 \le d\left(1+\sum_{j=1}^{t-1}r_j^2\right)-1. \tag{2}
$$

Take the empty set and all proper nonempty prefixes for $\mathcal C$. The second inequality follows by summing $2ab\le a^2+b^2$, and contradicts (1).

When $t=3$ and one split is missing, there are two cases. If the empty split survives, order the labels so the other two surviving singleton splits are the first label and the last label. The prefix proof still works. If the empty split is missing, all singleton splits survive. Order their three ranks as $a\le b\le c$. Use a label with rank $a$ first and one with rank $b$ last. Now the first bound in (2) is $d(a+ab+b)-1$. Since $a,b\ge1$ and $ab\le c^2$, this is at most $d(a^2+b^2+c^2)-1$, again contradicting (1).

For every requested minor we have proved nonvanishing as a polynomial in the original, unrestricted factor entries, by a specialization that may depend on the minor. Their finite product is nonzero. A nonzero polynomial over $\mathbb Q$ cannot vanish throughout the integer grid, by induction on the number of variables. One integer assignment therefore works simultaneously. Every rectangular submatrix contains a square minor witnessing its rank whenever that rank is positive. This proves the claim.

## Exact small check

```sh
python multicut.py
python -m unittest test_multicut
```

Use $k=3,d=2$, remove the direct query-versus-address bank and fill the six remaining products with consecutive primes in the order given in [the code](multicut.py). The program checks each nonzero target minor once up to row and column order, and counts a cut and its transpose once. With $t$ split pairs a fixed cut contributes $(1+d^{k-t})^{d^t}-1$ minors since each selected block has $d^{k-t}$ choices of matched row and column. There are $\binom kt2^{k-1}-[t=0]$ nontrivial cuts of that type.

| Split pairs | 0 | 1 | 2 | 3 | Total |
|---|---:|---:|---:|---:|---:|
| Nonzero minors checked | 24 | 288 | 960 | 1,020 | 2,292 |

The same table is wrong on **14 of 64** entries after reduction modulo two. This shows what the tests can miss for one small table. Impossibility for *every* table of bounded width at larger sizes follows separately from [the price proof](MULTICUT.md). These arguments concern ranks of raw coordinate submatrices. They do not exclude stronger tests involving sums of minors, polynomial relations, general changes of basis or decoded scores.

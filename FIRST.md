# Exactly when can a masked lookup save its first product?

[中文](FIRST.zh.md) · [Lean theorem](TensorCuts/Nested.lean) · [Build and check a witness](first_saving.py)

Let $E\subseteq I\times J$ be the supported queries, $n=|E|$. For each $i$ let $A_i=\{j:(i,j)\in E\}$. Let $h$ count **distinct nonempty** sets $A_i$. A crossed bank of width $v$ has scores

$$
 X_{ijkl}=\sum_{c=1}^v C_c(i,l)D_c(k,j),\qquad
 X_{ijkl}\in 2^{-b}\mathbb Z.
$$

The factors can be arbitrary reals. Only the summed scores have a grid constraint, which applies even to unsupported queries. For every $(i,j)\in E$ and **all** candidates $(k,l)$ we require $X_{ijkl}-[i=k][j=l]\in 2^q\mathbb Z$, with integer $q\ge1,b\ge0$. The unsigned modular readout is then exact. The ordinary bank is absent.

**Theorem.** A width strictly below $n$ exists if and only if at least one of the following holds.

1. Two rows are incomparable by inclusion.
2. $b\max(0,h-1)\ge q$.

Otherwise $n$ products are necessary and sufficient. On the upper triangular mask $i\le j$ of length $d$ (reverse the order for a causal mask), the threshold is $b(d-1)\ge q$. With $d=16,b=3$, width 135 suffices at $q=45$ and width 136 is mandatory at $q=46$. This decides the first saving. The exact minimum after that transition can be smaller than $n-1$.

## Why the grid matters

For several infinite families the [causal width formula](CAUSAL.md) also determines the exact number saved.

Use $E$ as both index sets of a matrix $W$ with $W_{(i,l),(k,j)}=X_{ijkl}$. Entry $(p,z)$ is prescribed when $(p_1,z_2)\in E$. On prescribed entries $W$ must read as the identity. All other entries need only satisfy the grid. A bank gives such a matrix of real rank at most $v$. Conversely factor any fitting matrix by its real rank and extend the two factor lists by zeros off $E$. An omitted row or column can never contribute a required one. Thus minimum width equals minimum fitting rank. See [Lookup.lean](TensorCuts/Lookup.lean).

This is related to [index coding and the acyclic induced subgraph bound](https://research.ibm.com/publications/index-coding-with-side-information). The graph has an arc $p\to z$ at an unspecified position. When $b=0$, acyclicity forces full rank by triangularity modulo two. The masks with nested neighborhoods are [chain graphs](https://link.springer.com/article/10.1007/s00453-022-01019-6). With fractional entries a directed path can already allow a saving.

For $E=\{(1,1),(1,2),(2,2)\}$ and $b=q=1$, put the following block on the two diagonal queries and use a singleton for the third.

$$
 \begin{pmatrix}1&-2\\-1/2&1\end{pmatrix}.
$$

The upper off-diagonal wraps to zero and the lower off-diagonal sits in an unspecified position. The block has rank one. A full rectangle of size two forces at least two products in total.

## A proof for arbitrary masks

**Full rank.** Suppose the distinct nonempty neighborhoods are strictly nested, from largest to smallest. Give an edge in the $t$-th neighborhood level $f=t$, counting from zero. An unspecified position $(p,z)$ requires $f(p)>f(z)$. When $b(h-1)<q$, conjugate $W$ by the diagonal matrix with entries $2^{bf(p)}$. On unspecified positions the multiplier clears the denominator. On prescribed positions the diagonal is odd and all off-diagonal entries remain even. The resulting integral matrix is unit lower triangular modulo two, so its determinant is nonzero. The empty mask is immediate.

**A pair.** For incomparable $A_i,A_k$, pick $l\in A_i\setminus A_k$ and $j\in A_k\setminus A_i$. Both cross positions of the edges $(i,l),(k,j)$ are free. Replacing their identity block by a rank-one matrix with diagonal 1 and off-diagonal $-1$ saves a product even with $b=0$.

**A path.** Otherwise suppose $b(h-1)\ge q$. Set $s=\lceil q/b\rceil$. Choose $s+1$ distinct neighborhoods in decreasing order. In each except the last pick a column outside the next neighborhood, and in the last pick any supported column. This gives edges $p_0,\ldots,p_s$ with $(p_t,p_{t-1})$ unspecified for every $t>0$. Start at the identity, put $-2^{-b}$ on these subdiagonal positions and $-2^{bs}$ at $(p_0,p_s)$. The last correction wraps. The block annihilates $(2^{bs},2^{b(s-1)},\ldots,1)$ and has rank $s$. Keep singletons elsewhere. These arguments also apply to disjoint groups simultaneously.

## What is verified

The Lean proof goes through a more general statement about **any** prescribed pattern $H$ in a square matrix. Full rank is forced exactly when there is a nonnegative integer labeling $f$ with $bf(i)<q$ everywhere and $f(i)>f(j)$ at each unspecified position. [Levels.lean](TensorCuts/Levels.lean) proves the diagonal scaling argument. When no labeling exists, [Escape.lean](TensorCuts/Escape.lean) finds exponents $u_i$ with a zero among them. Each row has $u_i=q$ or an unspecified position $j$ with $u_j\le u_i+b$. [Fitting.lean](TensorCuts/Fitting.lean) subtracts one entry $2^{u_i-u_j}$ per row, using a zero exponent as the destination for full wraps. This annihilates $(2^{u_i})_i$. [Nested.lean](TensorCuts/Nested.lean) then proves the exact row criterion, including repeated and empty rows.

```sh
python first_saving.py
python first_saving.py --q 4
python first_saving.py 10 01 --b 0 --q 1
python -m unittest test_first_saving
```

The program builds actual integer factor lists with one side scaled by $2^b$. It checks every supported query against every candidate. If no saving is possible it also checks the level certificate. The [tests](test_first_saving.py) compare against independent graph peeling on all 512 three-by-three masks at five bit settings. The code is checked by tests. The classification itself is proved in Lean as `TensorCuts.Masked.first_saving`. Approximate fits and the number of bits in the factors themselves are outside the theorem.

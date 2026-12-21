# How small can intermediate powers of a subspace be?

[中文证明](LAYERS.zh.md) · [Mixed products](MIXED.md) · [Application to square composition](LIFT.md)

**Theorem.** Let $U$ be a finite-dimensional subspace of an associative algebra over **any** field. No identity or commutativity is required. Let $k\ge2$ and suppose $u^k\ne0$ for every $0\ne u\in U$, over the given field. Write $U^j$ for the span of all ordered products of $j$ elements of $U$. Then

$$
 \dim U^j\ \ge\ \dim U\qquad(1\le j<k).
 \tag{1}
$$

[Bergman’s Lemma 3](https://math.berkeley.edu/~gbergman/papers/Eggert.pdf#page=4) includes $j=k$ over an algebraically closed field. Over general fields the last layer can shrink. For instance, on $\mathbb R^2\oplus\mathbb R e$ let two vectors in the plane multiply to their inner product times $e$, and let $e$ annihilate everything. All triple products vanish. For the plane and $k=2$ every nonzero square is nonzero, yet the second layer is one-dimensional. In the proof below we never assume that the nonvanishing hypothesis survives extension of scalars.

## A bound for two flattenings

For a four-linear form $T(a,b,c,d)$ on finite-dimensional spaces $A,B,C,D$, let $r$ be the rank of the matrix with rows indexed by basis pairs $(a,c)$ and columns by $(b,d)$. Let $t$ be the rank for $(b,c)$ versus $(a,d)$. Take $\mathcal S\subseteq\operatorname{Hom}(A,B^*)$ spanned by the bilinear forms with $c,d$ fixed. Set

$$
 \nu(\mathcal S)=\min_{X\subseteq A}
 \big(\dim A-\dim X+\dim\mathcal S X\big),\quad
 \mathcal S X=\operatorname{span}\{Mx:M\in\mathcal S,\ x\in X\}.
$$

Here $X$ ranges over linear subspaces. This is the shrunk-subspace description of noncommutative rank, see [Ivanyos, Qiao and Subrahmanyam](https://www.cmi.ac.in/~kv/IQS.pdf#page=4). We use only the displayed definition. We claim

$$
 \boxed{\nu(\mathcal S)^2\le rt.}
 \tag{2}
$$

### Reduction to equal dimensions

Equivalently, $\nu$ is the minimum of $\operatorname{codim}_A X+\operatorname{codim}_B Y$ over pairs with $T(X,Y,C,D)=0$. Indeed, for fixed $X$ the largest choice of $Y$ is the annihilator of $\mathcal S X$. This also proves symmetry.

Write $m=\nu$. One can restrict $A,B$ to subspaces of dimension $m$ without changing $\nu$. To see this, suppose $\dim A>m$. The maximum of $\delta(X)=\dim X-\dim\mathcal S X$ is positive. Maximizers are closed under intersections, since

$$
 \delta(X+Y)+\delta(X\cap Y)\ge\delta(X)+\delta(Y)
$$

by the dimension formula. Take a maximizer of least dimension. It is nonzero and lies in every maximizer. Restrict $A$ to a hyperplane missing some vector of this common subspace. The maximum drops at least one, and at most one by intersecting the chosen maximizer with the hyperplane. Thus $\nu$ is unchanged. Repeat on both sides using symmetry. Neither flattening rank can increase.

We may now take $\dim A=\dim B=m$ and assume $\dim\mathcal S X\ge\dim X$ for every $X$. Call this property expansion.

### Two elementary facts about expansion

Expansion persists for $\mathcal S\otimes I_E$ on $A\otimes E$. Choose an ordered basis of $E$ and filter by its initial segments $E_j$. For a subspace $X$ take the projections $X_j$ of $X\cap(A\otimes E_j)$ onto coordinate $j$. Their dimensions sum to $\dim X$. The corresponding projections for $(\mathcal S\otimes I_E)X$ contain $\mathcal S X_j$, proving the assertion. Applying this once in each factor shows the tensor product of expanding spaces is expanding.

Expansion also persists under finite field extensions. View an extension as a vector space $E$ over the original field. On an extension-linear subspace, the span under the extended matrix space contains the image just considered, and dimensions on both sides scale by $[E:F]$. Thus for a finite base field we may use a finite extension of size greater than $m+1$. Matrix ranks are unchanged.

### From a sum to a geometric mean

First prove $m\le r+t$. For each $c$ write $M_c:A\to(B\otimes D)^*$ for the map obtained by fixing $c$. Choose $c$ maximizing its rank $p\le r$, and put $K=\ker M_c$. By the minor argument in [Mixed products, Section 2](MIXED.md), $M_{c'}K\subseteq M_c A$ for all $c'$. Here every minor used has degree at most $m+1$, so a field with more elements suffices. In detail, reduce $M_c$ to an identity block and zeros. In an enlarged minor of $M_c+\lambda M_{c'}$ the linear coefficient reads one entry of the block from the kernel to the cokernel, and the minor vanishes identically.

Let $L$ be the kernel of the map $B\to(A\otimes D)^*$ obtained from the same $c$. Its codimension is at most $t$. Every element of $M_c A$ vanishes on $L\otimes D$. Thus $T(K,L,C,D)=0$. Expansion gives $m\le\operatorname{codim}K+\operatorname{codim}L\le r+t$.

Now tensor $T$ with a copy in which the first two arguments are exchanged, grouping corresponding arguments. Its matrix space expands by symmetry and the tensor product fact. Both flattening ranks equal $rt$, since ranks multiply. Apply the sum bound to its $\ell$th tensor power, extending the field if necessary for that power. We obtain $m^{2\ell}\le 2(rt)^\ell$. Taking $\ell$th roots and then the limit proves (2).

## Application to algebras

For $2\le j<k$ take $A=B=U$, $C=U^{j-1}$, $D=(U^{j+1})^*$ and

$$
 T(a,b,c,d)=d(acb).
$$

If $T(X,Y,C,D)=0$ and $0\ne u\in X\cap Y$, then $u^{j+1}=0$ by taking $c=u^{j-1}$, contradicting the hypothesis. Thus every such pair has codimensions summing to at least $\dim U$ over the original field. Both flattenings factor through $U^j$, using $ac$ and $cb$ respectively. Inequality (2) proves (1). The case $j=1$ is immediate.

## What this means for the graded construction

Take $U=\mathbb F_2^s$ embedded linearly in degree one of a graded associative algebra. Suppose a construction reserves a separate binary vector space $A_j$ for every layer $1\le j\le k$, containing $U^j$. Suppose the terminal displacement $H(u)$ is a linear image of $u^k$ and a sign function $P$ into $U^*$ satisfies

$$
 \langle P(z+H(u))+P(z),u\rangle=\mathbf 1_{u\ne0}
$$

on a fixed affine coset of $Z=\operatorname{span}H(U)$, for all $u$. This forces $u^k\ne0$ off zero. It also forces $\dim A_k\ge s$. Indeed, on a uniform point of that coset every nontrivial character of $P$ has average zero, by translating by its corresponding $H(u)$. Character orthogonality implies $P$ is uniform on $U^*$, so the coset has at least $2^s$ elements.

By (1), all $k$ layers have dimension at least $s$, hence $M=\sum_j\dim A_j\ge ks$. If the sign coordinates have Boolean degree at most $b\ge1$, fixing $z$ bounds the left side’s degree in $u$ by $bk+1$. The right side has degree $s$. Consequently

$$
 M\ge s\left\lceil (s-1)/b\right\rceil .
$$

[The graded-algebra construction](LIFT.md) has $s=2k+1$, $k$ a power of two, and uses $k$ field elements of $s$ bits. Its terminal displacement is the ordinary field square of the graded power, a binary linear image, and the trace of a cube is quadratic over $\mathbb F_2$. Thus it attains the bound for $b=2$. This proves optimal storage within the stated model of independent layers. It does not bound designs that reuse storage, change the sign rule, or represent sums of squares by other methods.

The arguments here are written proofs. The Lean proof in the linked construction covers the upper bound. We make no claim of priority for these rank inequalities.

[Finite check](test_layers.py) · Run `python -m unittest test_layers` to check (2) on all 65,536 binary tensors with four two-dimensional factors.

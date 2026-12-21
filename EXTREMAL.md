# The first failure is at seven

[Exact answer when the exponent is prescribed](FIXED.md) · [Integer solver](fixed_extremum.py)

[中文证明](EXTREMAL.zh.md) · [Fixed exponents](MIXED.md) · [Exact checks](test_extremal.py)

Let $V$ be a finite-dimensional subspace of a commutative associative algebra over any field $F$. For $n\ge1$ let $V^n$ be the span of all products of $n$ elements of $V$. Write

$$
h=\dim V^n,\qquad s=\dim(V/\{v\in V:vV^n=0\}).
$$

[Bergman’s Question 23 (2014), p. 16](https://math.berkeley.edu/~gbergman/papers/Eggert.pdf#page=16) asks whether $s\le h$ and discusses $h\le4$. [Counterexamples with unbounded ratio](https://the-omega-institute.github.io/trureturing-mdbook/Problems/bergman-question23.html) are known, related to [Stanley’s Example 4.3](https://math.mit.edu/~rstan/pubs/pubfiles/30.pdf#page=14). Here we determine the **maximum at every finite $h$ when the exponent may vary**. We also determine the first exponent attaining it and describe all extremal multiplication tensors. We make no priority claim. The problem concerns mixed products, distinct from Eggert’s conjecture on pure powers.

**Theorem.** Over each field, maximizing over $n$, the algebra and $V$ gives

$$
M(h)=\begin{cases}
 h & 0\le h\le6,\\
 2+\lfloor h^2/8\rfloor & h\ge7 .
\end{cases}
$$

For $h\ge7$ the maximum is attained at a specified exponent $n$ **if and only if**

$$
 n\ \ge\ h-2\lfloor(h+2)/4\rfloor-1.
$$

| $h$ | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $M(h)$ | 5 | 6 | 8 | 10 | 12 | 14 | 17 | 20 | 23 | 26 |
| First $n$ | 1 | 1 | 2 | 3 | 4 | 3 | 4 | 5 | 6 | 5 |

For instance, $h=9$ needs $n\ge4$ to reach twelve, yet $h=10$ can reach fourteen at $n=3$. When $n$ is fixed and $h$ grows, [the sharp leading term](MIXED.md) has the smaller exponent $2-1/n$ for $n\ge2$.

## 1. Passing to a symmetric map

The cases $n=1$ and $s=0$ are immediate for the upper bound. For $n\ge2$ and $s>0$ put $U=V/\operatorname{Ann}_V V^n$ and $D=V^{n+1}$. Multiplication induces a symmetric multilinear map $T:U^{n+1}\to D$ (here the inputs are separate slots). Its values span $D$, and no nonzero input kills every product. Write $S^i U$ for the symmetric power. We use partial evaluations

$$
W=\operatorname{im}\big(S^n U\to\operatorname{Hom}(U,D)\big),
\qquad u_1\cdots u_n\longmapsto T(u_1,\ldots,u_n,-).
$$

Let $H=\dim W$. Before passing to $U$ this map factors through $V^n$, so $H\le h$. We prove $s\le M(H)$. Since $M$ is strictly increasing, equality at $h$ will force $H=h$.

Conversely, every symmetric map with these two nondegeneracy properties ($n\ge2$) is realized with $h=H$. In the symmetric algebra on $U$, kill the kernel of the displayed map in degree $n$, the kernel of $T:S^{n+1}U\to D$ in degree $n+1$, and all higher degrees. These spaces form an ideal by partial evaluation. The positive part of the quotient is a nilpotent algebra with $V=U$ in degree one. We use values on basis tuples throughout, with no division by factorials.

## 2. A subspace on which two inputs kill the product

Extend to an infinite field if necessary. All ranks above are preserved. We use the following elementary observation repeatedly. If $A$ has maximum rank in a linear space of maps, then $L(\ker A)\subseteq\operatorname{im} A$ for every map $L$ in that space. Put $A$ in identity-block form. In a minor of $A+\lambda L$ using that block and one more row and column, the linear coefficient is the corresponding entry of the complementary block of $L$. The minor vanishes identically since the field is infinite.

For $z\in S^{n-1}U$ let $M_z(u)=T(z,u,-)\in W$. Take $z$ of maximum map rank. If $u,v\in\ker M_z$, then $M_{z'}(u)\in M_z U$ for all $z'$, so evaluation at $v$ gives zero by symmetry. Enlarge this kernel to an inclusion-maximal subspace $K$ satisfying

$$
 T(K,K,S^{n-1}U)=0.
$$

Set $m=\dim K$. We have $s-m\le H$. If $K=0$ we are done. Otherwise let

$$
 B=\operatorname{span}_{z'} M_{z'} K,\quad
 Y=\{u\in U:B(u)=0\},\quad X=U/Y,
 \quad W_0=\{w\in W:w(K)=0\}.
$$

Then $K\subseteq Y$ and $B\subseteq W_0$. Use the dimensions

$$
 b=\dim B,\quad r=\dim X,\quad p=\dim(W/W_0),\quad
 e=\dim(W_0/B)=H-p-b .
$$

**Claim.** $\dim(Y/K)\le e$. Indeed $y\mapsto M_z(y)+B$ maps $Y/K$ to $W_0/B$ by symmetry. Choose $z$ maximizing the rank of this induced map. A kernel representative $y\notin K$ would have $M_z(y)\in B$ and $M_{z'}(y)\in M_z(Y)+B$ for every $z'$. Evaluating at $y$ gives zero since $M_z(y)$ kills $Y$ and $B$ kills $y$. Together with $y\in Y$ this permits adjoining $y$ to $K$, a contradiction. Thus

$$
 s\le m+\min(H,r+e). \tag{1}
$$

For $k\in K$ let $F_k=T(k,-,\ldots,-)$ on $X$. This is well-defined since $T(K,Y,S^{n-1}U)=0$. The space $\mathcal F$ of these $D$-valued symmetric $n$-linear maps has dimension $m$. Its one-slot maps, obtained by fixing $n-1$ inputs, span $B\subseteq\operatorname{Hom}(X,D)$. The scalar components $\psi F_k$ for $\psi\in D^*$ span a space $P$ of dimension $p$. Indeed these components on $S^n U$ are pullbacks from $W$ of the functionals $w\mapsto\psi(w(k))$, with common kernel $W_0$ on $W$.

## 3. Two bounds from one output coordinate

Choose $\phi\in D^*$ simultaneously maximizing

$$
 q=\dim\phi\mathcal F,\qquad c=\dim C,\quad C=\phi B\subseteq X^*.
$$

Both ranks are positive. Two nonzero maximal minors can be made nonzero together since their product is a nonzero polynomial. Put $d=p-q$, $t=b-c$. The **support** of a scalar form is the span of its one-slot functionals. A symmetric form supported in $C$ factors in each slot through $X/C^\perp$. In particular $q\le\binom{c+n-1}{n}$. The supports of all of $P$ span $X^*$ by the definition of $Y$.

**Support bound.** We have

$$
 r\le c+\max(1,c-2)d,\qquad r=c\ \text{if }t=0. \tag{2}
$$

For $x\in C^\perp$, insert $x$ and $n-2$ other inputs into $F_k$. The resulting $g\in B$ satisfies $\phi g=0$ by symmetry. Apply the maximum-rank observation to the maps $B\to X^*$ induced by output functionals. Thus $\psi g\in C$ for every $\psi$. Every form in $P$ therefore vanishes on two inputs from $C^\perp$. If $t=0$ then $g=0$, so even one such input suffices.

Extend a basis of $\phi\mathcal F$ to a basis of $P$ by $d$ forms $f=\psi F_k$. Each has support $J$ of dimension at most $c$, since $J\subseteq\psi B$. The dimension added to $C$ is $\dim J-\dim(J\cap C)$, also the rank of $x\mapsto f(x,-,\ldots,-)$ on $C^\perp$ by taking the transpose. The image consists of symmetric $(n-1)$-linear forms supported in $J\cap C$ by the two-input vanishing. If the intersection has dimension at most one, the rank is at most one. Otherwise the added dimension is at most $c-2$. This proves (2).

**Output bound.** For $q\ge2$ we have $c\ge2$ and

$$
 m\le q(1+\lfloor t/2\rfloor)+(t\bmod 2)\le q(1+t/2). \tag{3}
$$

Start a basis of $D^*$ with $\phi$. At each coordinate project the part of $\mathcal F$ vanishing on all preceding coordinates. Do the same for $B$. Write $m_i,c_i$ for the respective image dimensions. By telescoping they sum to $m,b$, and $m_1=q,c_1=c$. Each $m_i\le q$, and the projected forms are supported in the corresponding $c_i$-space since contractions preserve all earlier zeros. Thus $m_i\le c_i$ if $c_i\le1$. At most $\lfloor t/2\rfloor$ later indices have $c_i\ge2$. With $a$ such indices their total contribution plus that of the other later indices is at most $qa+t-2a$, proving (3).

## 4. Optimization and equality

Suppose first that $q=1$. If $p=1$, all maps in $\mathcal F$ are multiples of one scalar form by vectors of an $m$-dimensional space. Its support is $X^*$, hence $b=mr$ and $m+r+e\le1+mr+e=H$.

If $q=1<p$, then $m=1$. In fact, on the kernel of $\phi:\mathcal F\to P$ every projection has image in the line $\phi\mathcal F$ by maximal rank. A projection with image outside this line kills that kernel since its rank is at most one. Such a projection exists. Adding it to any projection with image in the line shows that these too kill the kernel. Hence the kernel vanishes. Now $s\le H+1<M(H)$ for $H\ge8$. For $H\le7$, (2) gives $r\le b+p-1$ if $t=0$ or $c\le3$. Otherwise $b\ge5,p\ge2$ force $b=5,c=4,p=2$ and $r\le6$. In either case $s\le H$.

Let $q\ge2$, so $H\ge4$. Set

$$
 v=c-2+d+e,\quad H=q+2+t+v.
$$

By (1)–(3), $m\le q(H-q-v)/2$. Consequently

$$
 s\le H+(H-v)^2/8,\qquad
 s\le 2+H^2/8-\Delta,\qquad
 \Delta=\frac{(H-2q)^2}{8}+\frac{v(q-2)}2-A ,
$$

where $A=0$ for $t=0$, and $A=\max(0,c-3)d$ otherwise. For $v\ge1$ we have $A\le\lfloor(v-1)^2/4\rfloor$. If $H\le6$ then $v\le2$, so $\Delta\ge0$ and $s\le\lfloor 2+H^2/8\rfloor=H$.

For $H\ge7$, the fractional part of $H^2/8$ is at most $1/2$. We show that $v>0$ forces strict inequality $s<M(H)$.

* For $v\ge5$ the first bound saves at least $(2H-9)/8>1/2$ from $2+H^2/8$.
* For $v=1,2,3,4$ the respective bounds on $A$ are $0,0,1,2$. If $q\ge4$ this gives $\Delta\ge1$.
* If $q=3$ and $v\le3$, the last two terms in $\Delta$ give at least $1/2$ and the square is positive. For $v=4$ we have $H\ge9$ and the square term alone gives at least $9/8$ with the other terms nonnegative.
* If $q=2$ and $A=0$ the square term gives at least $9/8$. If $A>0$, then $t\ge1$ and $v=3$ or $4$, so $H\ge5+v$. The respective savings are at least $16/8-1$ and $25/8-2$.

Thus only $v=0$ can attain the bound. Then $c=r=2,\ d=e=0,\ p=q$ and $s=m+2$. The case $q=2$ gives at most $H$. For $q\ge3$, odd $t$ in (3) saves $(q-2)/2$ in addition to the square term. The saving exceeds $1/2$ even for $q=3$ since $H\ge7$. Therefore equality requires

$$
 b=2\ell,\qquad H=p+2\ell,\qquad
 m=\ell p=\lfloor H^2/8\rfloor,\qquad 3\le p\le n+1. \tag{4}
$$

Indeed for $v=0$ the second bound has $\Delta\ge0$ and $p\le\binom{2+n-1}n$. The product $\ell(H-2\ell)=H^2/8-2(\ell-H/4)^2$ attains the required floor exactly at integers nearest to $H/4$. The largest such integer is $\lfloor(H+2)/4\rfloor$. This proves the necessity of the exponent threshold.

## 5. Realization and a Hilbert function consequence

Take parameters (4) with $H=h$. Let $X$ have dimension two, $E$ dimension $\ell$, and let $P$ be any $p$-space of symmetric scalar $n$-linear forms on $X$. Such a space exists since there are $n+1$ unordered basis tuples. Its supports span $X^*$ since a single variable allows only one independent form.

Put $U=X\oplus K$ with $K=P\otimes E$. Define a symmetric map to $E$ by

$$
 T(k,x_1,\ldots,x_n)=k(x_1,\ldots,x_n),
$$

setting all terms with zero or at least two $K$ inputs to zero. This map has no input kernel. Testing all $X$ inputs detects $k$, and testing one further $K$ input detects the $X$ component. Partial evaluations with one $K$ input span $\operatorname{Hom}(X,E)$, extended by zero on $K$. Those with only $X$ inputs vanish on $X$ and have rank $p$ as a family on $K$, by evaluation on $P$. Hence $H=2\ell+p$ and $s=2+\ell p$. Section 1 realizes the map. Taking the largest admissible $\ell$ proves sufficiency for all exponents in the theorem. For $h\le6$ take $h$ separate copies of the positive part of $F[z]/(z^{n+2})$ and take $V$ spanned by their generators.

**Corollary.** Among standard graded commutative Artinian level algebras over $F$ with embedding dimension $s\ge1$ and socle degree at least two allowed to vary, the minimum penultimate Hilbert function entry is

$$
 \begin{cases}
 s & s\le7,\\
 \lceil\sqrt{8(s-2)}\rceil & s\ge8.
 \end{cases}
$$

Indeed, in socle degree $n+1$ take $V$ to be the degree-one part. Every nonzero homogeneous element below the top can be multiplied successively by degree-one elements to reach a nonzero top product, since the socle is concentrated at the top. Thus $s=\dim V$, $h$ is the penultimate entry, and the theorem gives the lower bound. The unital quotient in Section 1 for any such map has zero socle components in degrees $1,n$. To ensure the same in every intervening degree, in **each** degree $i\le n+1$ quotient by the kernel of evaluation against all complementary inputs of $T$. These kernels form a homogeneous ideal together with all higher degrees. The dimensions at $1,n,n+1$ are unchanged, and every surviving homogeneous element reaches the top.

For $s\le7$ use the separate generators with a common identity. For $s\ge8$ put $h=\lceil\sqrt{8(s-2)}\rceil$, choose the largest nearest $\ell$ as above, and take $n=p-1$. Choose the basis of $P$ dual to the unordered tuples, including a mixed tuple. Retain just $s-2$ of the $\ell p$ basis elements of $K$, including a complete copy of $P$ and the mixed tuple in every other copy. This is possible because $h<s$ and $p+\ell-1\le s-2\le\ell p$. The complete copy still gives rank $p$ on the retained $K$, and a mixed tuple gives both one-slot coordinates in its copy. Thus $H$ stays $h$ and the map still has no input kernel.

## 6. Structure at equality

In fact the single-$K$ part just constructed is forced, up to changes of coordinates. We describe the tensor after removing the input annihilator, without classifying the ambient algebra.

Assume $s=M(h)$ and $h\ge7$. In (4), $Y=K$ and $X=U/K$ is two-dimensional. Use the output filtration from Section 3. Since $p>2$ and $m=pb/2$, every positive $c_i$ must be two and its $m_i$ must be $p$. Otherwise $m_i\le pc_i/2$ would be strict somewhere. Project onto just these $\ell$ output coordinates. This identifies $B$ with $(X^*)^\ell$ and $\mathcal F$ with $P^\ell$. Indeed every omitted coordinate was zero on the kernel of the earlier ones, so the projections are injective and dimensions agree.

Each remaining output coordinate on $B$ is a sum of maps $L_i:X^*\to X^*$ on the selected coordinates. For an element of $\mathcal F$ with just $f\in P$ in selected position $i$, its remaining scalar component is obtained by applying $L_i$ in the last slot of $f$, because every one-slot contraction belongs to $B$. The result is symmetric for all $f\in P$. This forces $L_i$ to be scalar. To see this, write its matrix as $\left(\begin{smallmatrix}a&b'\\c'&d'\end{smallmatrix}\right)$ and let $f_j$ be the value on a tuple with $j$ second basis vectors. Exchanging the last two slots gives

$$
 c'f_j+(d'-a)f_{j+1}-b'f_{j+2}=0\qquad(0\le j\le n-2).
$$

Any nonzero coefficient triple gives $n-1$ independent equations by their shifted leading positions, leaving at most two dimensions, contrary to $p\ge3$. Hence all remaining components use scalar combinations of the selected ones. Their common graph defines an $\ell$-space $E\subseteq D$ with $B=\operatorname{Hom}(X,E)$ and $\mathcal F=P\otimes E$.

Choose a splitting $U=X\oplus K$. The part $Q=T|_{X^{n+1}}$ can be nonzero. Its exact constraint is that, modulo $E$, fixing any one input and applying any scalar output functional gives a form in $P$. Indeed the $n$-tuples in $S^n X$ killing $P$ give elements of $W_0=B$, and the converse follows by duality. Conversely any symmetric $Q$ with this property works, taking $D$ to be the span of $E$ and the values of $Q$. The restriction of $W$ to $K$ still has dimension $p$, and its kernel is exactly $\operatorname{Hom}(X,E)$. Testing against one further $K$ input first shows that the input kernel stays zero.

This description also holds over finite fields. Over the algebraic closure, $K$ is intrinsic. It is the set of $u$ with $T(u,u,-,\ldots,-)=0$. Indeed a nonzero $X$ component $x$ would force every $f\in P$ to vanish on two $x$ inputs by testing against $K$, leaving at most two tuple coordinates in a basis starting with $x$. Thus Frobenius preserves $K$ and fixes its unique reduced row echelon basis. It descends to $F$. So do $P$ and $E$, obtained as the scalar components and the span of values of $T(K,U,\ldots,U)$, respectively. All stated space equalities descend by ranks.

Run `python -m unittest -v test_extremal` for the rank calculations, the integer bounds and checks of the additional component $Q$ over the binary field.

This is a written proof. The [finite checks](test_extremal.py) use exact arithmetic and do not replace the proof or constitute a Lean formalization.

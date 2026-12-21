# A real [1024,1024,32768] construction and its commuting limit

[中文](SQUARES.zh.md) · [Lean identity](TensorCuts/RealSquares.lean) · [Explicit forms](real_squares.py) · [Obstruction](commuting_limit.py)

Two sums of 1,024 real squares multiply to a sum of **32,768 squares of real bilinear forms**. Each form uses 32 signed monomials. Every ordered input pair occurs exactly once. We also prove that 32 is the largest possible number of monomials per form in the family of commuting binary translations with character signs defined below, regardless of the input dimension.

The positive construction is unconditional. The separate upper limit uses finite, reproducible binary linear algebra. We make no claim of a record among unrestricted identities. As a scale comparison, [Hurwitz–Radon applied in blocks](https://eccc.weizmann.ac.il/report/2024/026/download/#page=2) gives $\rho(1024)=20$, hence $1024\lceil1024/20\rceil=53{,}248$ squares by that particular construction. Our improvement over this comparison at size 1,024 does not yield a subquadratic exponent.

## The formula

Let $K=\mathbb F_{32}$ and $\chi(z)=(-1)^{\mathrm{Tr}_{K/\mathbb F_2}(z)}$. Both input arrays $X,Y$ are indexed by $K^2$. Define

$$
Z_{abc}=\sum_{r\in K}
\chi\left(r(b+c+a^3)^{10}\right)
X_{r,b+(a+r)^3}\,Y_{a+r,c+r^3}.
$$

Then

$$
\sum_{a,b,c\in K} Z_{abc}^2 =
\left(\sum_{r,j\in K} X_{r,j}^2\right)
\left(\sum_{s,k\in K} Y_{s,k}^2\right).
$$

Only the indices and the signs use the finite field. All products, squares and outer sums are over the reals.

**Proof.** A choice of the ordered input pair determines $r,a,b,c$ uniquely, which accounts for all diagonal terms after squaring. Fix distinct $r,s$ and put $u=r+s$. For a cross term use the partner

$$
(a',b',c')=\left(a+u,\ b+(a+r)^3+(a+s)^3,\ c+r^3+s^3\right).
$$

This is an involution. The two $X$ indices stay fixed and the two $Y$ indices swap. Writing $w=b+c+a^3$, the new value is $w'=w+u^3$, by expansion in characteristic two. The sign product reverses because

$$
\mathrm{Tr}\left(u((w+u^3)^{10}+w^{10})\right)
=\mathrm{Tr}(u^{31}+u^7 w^8+u^{25}w^2)=1.
$$

Indeed $u^{31}=1$, the trace of 1 is 1, and $(u^7 w^8)^8=u^{25}w^2$, so the last two traces cancel. This proves the identity. The same polynomial identity holds over the integers by the signed pairing.

## Which constructions stop at 32?

Let $V=\mathbb F_2^m$, $U=\mathbb F_2^s$, $n=2^m$. For each $x\in V$, choose an injective linear map $L_x:U\to V$. Put $T_u x=x+L_xu$. Assume each $T_u$ is an involution and all $T_u$ commute. Choose a linear functional $\ell_x$ on $V$. For every $x$ and each coset $C$ of $L_x U$ use a single form

$$
\sum_{z\in C} (-1)^{\ell_x(z)} X_z Y_{z+x}.
$$

Multiplying an entire form by a sign has no effect. This gives $n^2/2^s$ forms with $2^s$ terms each.

**Theorem.** If the sum of their squares is the product of the two squared norms over the reals, then $s\le5$. Equality occurs for $m=10$ and all larger $m$.

For the example above, reindex the arrays by $\widetilde X_{r,j}=X_{r,j+r^3}$ and likewise for $Y$. Take $x=(a,b+c)$ and
$L_xu=(u,a^2u+au^2)$. The coset containing $(0,b+a^3)$ produces the displayed form with $\ell_x(r,j)=\mathrm{Tr}(r(b+c+a^3)^{10})$. In the coordinates $(a,w)=(a,b+c+a^3)$ the shifts are translations by $(u,u^3)$. Extra binary coordinates can be left untouched by the shifts.

### The edge equations

The off-diagonal pair $z,z+L_xu$ with $u\ne0$ has exactly one possible partner, obtained by exchanging its two $Y$ indices. It occurs at $x'=T_u x$ because $L_{x'}u=L_xu$ by involutivity. The signs cancel precisely when, with $p_x(u)=\ell_x(L_xu)$,

$$
p_x(u)+p_{T_u x}(u)=1.
\tag{1}
$$

Each $p_x$ is linear in $u$. Thus to exclude $s\ge6$ we may restrict the direction parameter to six independent coordinates.

### Why only 21 translation coordinates are needed

Let the commuting shifts act by pullback on the binary span of all translates of the scalar coordinate functions of $x$. This action distinguishes permutations because the original coordinates separate points. Write $D_i=T_{e_i}+I$ on this space. Then $D_i^2=0$ and the $D_i$ commute. On each original coordinate, $T_u=I+\sum u_i D_i$ by linearity of $L_x$. Commutation extends this equality to every translate.

For each pair put $R_{ij}=T_{e_i}T_{e_j}T_{e_i+e_j}=I+D_iD_j$. We have

$$
T_u=\prod_{i:u_i=1} T_{e_i}\ \prod_{i<j:u_i u_j=1} R_{ij}.
$$

In the expansion, a square-free monomial on $h$ indices has coefficient equal modulo two to the number of partitions into singletons and pairs. For $h=0,1$ this is one. For $h=2,3$ it is even and stays even by the recurrence $b_h=b_{h-1}+(h-1)b_{h-2}$. Repeated indices vanish.

Consequently every orbit is a quotient of the binary vector space $G$ of dimension $6+\binom62=21$, with $T_u$ induced by translation by $H(u)=(u_i,u_i u_j)_{i<j}$, listing the six singletons first. Pull back (1) from any orbit. It suffices to exclude a function $p(z,u)$ linear in $u$ satisfying

$$
p(z+H(u),u)+p(z,u)=1\quad(z\in G,\ u\ne0).
\tag{2}
$$

### Finite certificate for (2)

Extend coefficients to $\mathbb F_{64}$ and identify the six-bit directions with this field. Let $E$ be the 21 positive six-bit integers of weight one or two. There are independent linear coordinates $z_e$ on $G$ over the extension with $z_e(H(u))=u^e$. Indeed these functions of $u$ have binary degree at most two and zero constant, and are independent by the polynomial root bound. Products of distinct $z_e$ form a basis of all functions on $G$. To see this, the squares of linear coordinates are linear as functions on binary points. Inverting the linear change of variables and reducing repeated factors therefore spans all square-free monomials in the original bits, with no increase in degree. The counts agree.

Expand $p$ in terms $u^b\prod_{e\in T}z_e$ for $b=1,2,4,8,16,32$ and $T\subset E$. These six powers span the binary-linear functions of $u$. For $u\ne0$, collect powers modulo 63. The difference on the left of (2) contributes one entry in each proper-subset row $S\subsetneq T$, with power $b+\sum_{e\in T\setminus S} e$. Thus columns split by total residue $b+\sum_{e\in T}e\bmod63$. For a fixed residue, $S$ alone determines the row power. All matrix entries are binary, so their ranks are unchanged under field extension.

1. In degree 6, use only rows with $|S|=5$. The 63 blocks have full column rank, totaling $6\binom{21}6=325{,}584$. Higher degrees cannot occur either. A function of degree $h>6$ can be differenced in $h-6$ original bit coordinates to give degree exactly six, by choosing them inside a highest monomial. Such differences commute with every translation and kill the constant right side. The same full-rank test excludes the resulting homogeneous equation.
2. For degrees 1 through 5 keep the residue-zero block. Degree zero contributes nothing. The constant right side is exactly the empty-set row in this block. The 2,646 columns have rank 2,615. Adjoining that right side raises it to 2,616. Hence (2) is inconsistent.

[The certificate](commuting_limit.py) enumerates subsets and performs exact XOR elimination. [Tests](test_real_squares.py) also check inconsistency by eliminating columns instead of rows.

## Reproduction

~~~sh
python real_squares.py
python commuting_limit.py
python -m unittest test_real_squares
lake build TensorCuts
lake env lean Audit.lean
lake env leanchecker --verbose TensorCuts.RealSquares
~~~

[Lean](TensorCuts/RealSquares.lean) proves the real identity for all input arrays, including the trace cancellation and the field size. The commuting limit is a written proof with a finite computation, separate from that formalization. No spectral conjecture or external tensor price result is used. The limit applies only with the sign, coset and shift assumptions above. The [real parity representation question](PARITYBOUND.md) and the unrestricted real asymptotic problem remain open here.

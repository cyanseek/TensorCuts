# A real sum-of-squares composition with a nearly squared logarithmic saving

[中文](TOWER.zh.md) · [Lean construction](TensorCuts/RealTower.lean) · [Lean bound for all sizes](TensorCuts/RealBound.lean) · [Python](real_tower.py)

Let $\sigma_{\mathbb R}(n)$ be the least $R$ for which two sums of $n$ real squares multiply to a sum of $R$ squares of real bilinear forms. All logarithms below are binary.

**Theorem.** There are forms with coefficients in $\{0,1,-1\}$ giving

$$
\boxed{\displaystyle
\sigma_{\mathbb R}(n) \le O\left(\frac{n^2(\log\log n)^2}{(\log n)^2}\right).}
$$

More precisely, for every $n\ge32$, put $m=1+\lfloor\log n\rfloor$. The construction gives

$$
R m^2 \le 8n^2 (2\lfloor\log m\rfloor+3)^2.
$$

[Lean theorem **all_sizes**](TensorCuts/RealBound.lean) proves this integer inequality and the polynomial identity for arbitrary real inputs. The proof is unconditional. It uses a binary field to index terms and choose signs. The identity itself also holds over the integers.

The standard [Hurwitz–Radon block bound](https://users.math.cas.cz/~hrubes/PDFs/palindrome.pdf#page=2) is $O(n^2/\log n)$. The ratio of the displayed rate to that benchmark tends to zero. The exponent in this upper bound is still 2. The much smaller exponents for complex forms do not imply real identities. See [Hrubeš, §7](https://users.math.cas.cz/~hrubes/PDFs/palindrome.pdf#page=20) and the [field separation of Zhang and Zhu](https://arxiv.org/abs/2605.00590). We make no priority or optimality claim.

## Exact dimensions and the idea

For an integer $k\ge1$, set $s=2k+1$, $q=2^s$ and $N=q^{2^k}$. We construct $[N,N,N^2/q]$. Each of the $N^2$ ordered input pairs occurs once, with $q$ terms per form.

| $k$ | $q$ | $\log N$ | $\log(N^2/q)$ | Hurwitz–Radon block size $\rho(N)$ |
|---:|---:|---:|---:|---:|
| 1 | 8 | 6 | 9 | 12 |
| 2 | 32 | 20 | 35 | 41 |
| 3 | 128 | 56 | 105 | 113 |
| 4 | 512 | 144 | 279 | 289 |

The [commuting construction](SQUARES.md) has a 32-term ceiling under its assumptions. Here a direction still acts by an involution, but two directions can act in different orders with different results. The key step below doubles the number of private field coordinates while increasing the degree of a prescribed change. Sharing a single state across two copies makes the eventual group of terms grow almost quadratically in $\log N$.

### 1. A displacement with a prescribed change

Work over $K=\mathbb F_q$. For any quantity $F$, write $\Delta F=F_{\rm new}+F_{\rm old}$. We construct a state space $X$ of size $N/q$, a function $W:X\to K$ and, for each $x\in X$, a binary-linear map $D_x:K\to X$ such that

$$
T_u x=x+D_x(u),\qquad T_u^2=I,\qquad
\Delta W=H_k(u)^2,\qquad H_0=1,\quad H_{j+1}(u)=u H_j(u)^4.
$$

The state spaces are products of copies of the additive group of $K$. An empty product has one point.

At level $j$ keep a shared state $x$ of $2^j-1$ field coordinates and a private state $y$ of $2^j$ coordinates. The inputs are $u,v\in K$. Require the following three properties.

1. The displacements are binary-linear in $(u,v)$ for fixed states. The shared displacement depends only on $x,u$.
2. Repeating the same inputs undoes the move.
3. A function $F(x,y)$ changes by $H_j(u)v$.

At level zero add $v$ to one private coordinate and use it as $F$.

First adjust a level-$j$ move by supplying $\sqrt v$ and reading $F^2$. The square root is binary-linear since it is inverse Frobenius. The adjusted change is $c v$ with $c=H_j(u)^2$.

For the next level use three private states with the **same** old shared state. Call their adjusted readings $A,B,C$. Supply auxiliary arguments $u,v,R$ respectively, where

$$
R=Av+Bu .
$$

All readings here are taken before the move. Consequently $\Delta A=cu$, $\Delta B=cv$, $\Delta C=cR$. The argument $R$ is linear in the inputs at a fixed state, and it is unchanged by the move, since $(A+cu)v+(B+cv)u=R$. Thus each copy reverses on a second application. The old shared state is updated just once. Append the first private state to it. This new shared part is independent of $v$. The other two private states form the new private part. The new reading satisfies

$$
\Delta(AB+C) = c(Av+Bu)+c^2uv+cR
              = u H_j(u)^4 v .
$$

This proves the induction including the counts, because the shared size in coordinates increases by $2^j$ and the private size doubles.

Finish at level $k-1$ by taking $v=u^{1/4}$, the unique fourth root, and $W=F^8$. Combine both states into $X$. They occupy $2^k-1$ field coordinates. The displacements are binary-linear in $u$, and

$$
\Delta W=H_{k-1}(u)^8u^2=H_k(u)^2.
$$

### 2. Reversing one sign

Write $h=H_k(u)^2$ for $u\ne0$. Induction gives $u^2 H_k(u)^6=u^{2^{2k+1}}=u$, since each recurrence step raises the left side to the fourth power. Thus $u h^3=1$. For the absolute trace to $\mathbb F_2$ we get

$$
\operatorname{Tr}\big(u((w+h)^3+w^3)\big)
=\operatorname{Tr}\big(1+uhw^2+uh^2w\big)=1 .
$$

Indeed $uhw^2=(uh^2w)^2$, and the extension degree is odd. Put $\chi(z)=(-1)^{\operatorname{Tr}(z)}$. For $r+t=u$ the product of the signs for $r,t$ reverses under $x\mapsto T_u x$.

### 3. Pairing the cross terms

For arbitrary real arrays $P,Q$ indexed by $K\times X$, form

$$
Z_{x,a,b}=\sum_{r\in K}\chi(r W(x)^3)\,
P_{r,b+D_x(r)}\,Q_{a+r,b+D_x(r)+x}
\qquad(x,b\in X,\ a\in K).
$$

Every ordered pair of input indices determines $r,x,a,b$ uniquely. Thus the diagonal terms in $\sum Z_{x,a,b}^2$ give exactly $\|P\|_2^2\|Q\|_2^2$.

For distinct $r,t$ set $u=r+t$ and pair the cross term with the one for the same $r,t$ in

$$
y=T_u x,\qquad a'=a+u,\qquad b'=b+D_x(r)+D_y(r).
$$

The move is involutive. We have $D_y(u)=D_x(u)$, so binary linearity gives $b'+D_y(t)=b+D_x(t)$ as well. Both $P$ indices stay fixed, and the two $Q$ indices are exchanged. Section 2 reverses the sign product. This proves the real polynomial identity and accounts for all $|X|^2q=N^2/q$ forms.

### 4. All input sizes

For $n\ge32$ choose the largest $k$ with $(2k+1)2^k\le m=1+\lfloor\log n\rfloor$. Add $m-(2k+1)2^k$ idle binary coordinates to $X$. The same pairing holds because these coordinates never move. The arrays now have length $2^m\le2n$. Extend each input by zero. We have

$$
R q=2^{2m},\qquad m<(2k+3)2^{k+1},\qquad k\le\lfloor\log m\rfloor .
$$

Since $2^{2k+2}=2q$, these imply the stated integer inequality. The $O$-bound follows directly.

## A real parity representation

This written corollary of the same displacement gives dimension $O(2^t(\log t)^2/t^2)$ for real $t$-parity representations. [Problem 2 of Hrubeš](https://users.math.cas.cz/~hrubes/PDFs/palindrome.pdf#page=20) asks for $O(2^{(1-\epsilon)t})$ with constant $\epsilon>0$, which remains open here.

For odd $t=2m+1$ and $m\ge6$, choose $k$ and the extended $X$ as above. Put $V=K\times X$ as a binary space. For $z=(a,x)$ write $L_z(u)=(u,D_x(u))$. Form

$$
S=\{(z,\ell)\in V\times V^* :
        \ell(L_z(u))=\operatorname{Tr}(u W(x)^3)\text{ for every }u\in K\}.
$$

Each $L_z$ is injective, so $|S|=2^{2m}/q$. For $(d,g)\ne0$ with $g(d)=0$,

$$
\sum_{(z,\ell)\in S}(-1)^{\ell(d)+g(z)}=0.
$$

If $d=0$, sum over $z$ using the constant fiber size. Otherwise the sum in a fiber vanishes unless $d=L_z(u)$ for some unique nonzero $u$, by orthogonality of characters. Pair each surviving fiber with the fiber over $z+d$. The same $u$ works there by involutivity, $g(z)$ stays fixed, and Section 2 changes the trace by one.

Label a vector by $(d,g)$ and give it the above signs divided by $\sqrt{|S|}$. Use two orthogonal copies of the space, selecting the copy by $g(d)$. Distinct labels $(d,g),(d',g')$ with $g(d')+g'(d)=0$ are orthogonal. When they have the same copy, their difference satisfies $(g+g')(d+d')=0$, exactly the case of the vanishing sum.

The even subsets of $[t]$ under symmetric difference have a nondegenerate alternating dot product for odd $t$. Indeed the orthogonal complement in the full binary space is spanned by the all-ones vector, of odd weight. A symplectic basis therefore identifies the dot product with the displayed alternating pairing. This gives the required unit vectors in dimension $2|S|$. Even $t$ embeds into $t+1$ by ignoring one element. The finitely many smaller sizes use separate coordinate vectors.

## Reproduction and scope

~~~sh
python real_tower.py
python -m unittest test_real_tower
lake build TensorCuts
lake env lean Audit.lean
lake env leanchecker --verbose TensorCuts.RealTower
lake env leanchecker --verbose TensorCuts.RealBound
~~~

[RealTower.lean](TensorCuts/RealTower.lean) proves the construction, the trace law, the paired sum and the exact sizes for every $k\ge1$. [RealBound.lean](TensorCuts/RealBound.lean) proves the bound for every $n\ge32$ including the zero padding. The parity corollary is a separate mathematical proof. [Tests](test_real_tower.py) exhaust the ordered pairs and cross-term pairing at $k=1$, check the Fourier cancellation at that size and check selected states at larger sizes. The large rows of the table are consequences of the theorem. They are not full array computations.

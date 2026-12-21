# Real composition of squares beyond every fixed power of the logarithm

[中文](LIFT.zh.md) · [Lean proof](TensorCuts/RealLift.lean) · [Python](real_lift.py) · [Tests](test_real_lift.py)

Let $\sigma_{\mathbb R}(n)$ be the smallest $R$ for which

$$
\left(\sum_{i=1}^n P_i^2\right)\left(\sum_{j=1}^n Q_j^2\right)
=\sum_{\nu=1}^R Z_\nu(P,Q)^2
$$

holds identically with real bilinear forms $Z_\nu$. All logarithms are binary.

**Theorem.** For $n\ge32$ let $m=1+\lfloor\log n\rfloor$. There is an identity with coefficients in $\{0,1,-1\}$ and

$$
R\,2^{\lfloor\sqrt{m/2}\rfloor}\le 2n^2.
$$

In particular,

$$
\boxed{\displaystyle \sigma_{\mathbb R}(n)
\le 4 n^2\,2^{-\sqrt{(\log n)/2}}.}
$$

The saving exceeds every fixed power of $\log n$, since $\sqrt{\log n}/\log\log n\to\infty$. It still falls short of $n^\epsilon$ for every fixed $\epsilon>0$. The theorem is unconditional. [Lean, **all_sizes**](TensorCuts/RealLift.lean) proves the exact integer inequality and the identity for all real inputs. The formula also works over the integers.

The standard [Hurwitz–Radon block construction](https://users.math.cas.cz/~hrubes/PDFs/palindrome.pdf#page=2) gives $O(n^2/\log n)$. Our [earlier recursion](TOWER.md) saves nearly two logarithmic powers. The change here is to produce a prescribed field power using **$k$ field coordinates in place of $2^k-1$** when $k$ is a power of two. This changes the order of the bound. At $\log n=153$, the previous recursion with idle coordinates groups 512 terms per square. The present construction groups 131,072.

The coefficient field matters. [Hrubeš, §7](https://users.math.cas.cz/~hrubes/PDFs/palindrome.pdf#page=20) asks for a real parity representation saving a fixed power, and [Zhang and Zhu](https://arxiv.org/abs/2605.00590) separate fields even at finite sizes. We make no priority or optimality claim.

## 1. The algebraic step

Consider a graded associative algebra over $\mathbb F_2$ in which every degree uses the same finite additive group $E$ of coefficients. Write the product of coefficients $a,b$ in degrees $i,j$ as $a\star_i b$ in degree $i+j$. It is additive in each entry and obeys

$$
(a\star_i b)\star_{i+j} c = a\star_i (b\star_j c).
$$

We suppress indices when the degrees are clear. Commutativity is unnecessary. For a degree-one element $u$, write $u^{[k]}$ for the coefficient of its $k$-th power under this product.

**Lemma.** For $k=2^h$, there is a binary vector space $X$ of size $|E|^k$, a function $F:X\to E$ and moves $T_u x=x+D_x(u)$ satisfying

1. $D_x$ is binary-linear for each $x$.
2. $T_u^2=I$ for each $u$.
3. $F(T_u x)=F(x)+u^{[k]}$ for every $x,u$.

**Proof.** At $k=1$ use $X=E$, $F(x)=x$ and $D_x(u)=u$.

Suppose the result holds at $b$ for every such algebra. Form an extension whose degree-$i$ coefficient is a pair $(a,c)$ representing degrees $i$ and $i+b$. Its multiplication is

$$
(a,c)\star_i'(d,e)=(a\star_i d,\ a\star_i e+c\star_{i+b}d).
$$

Thus a product of two pure second components is zero. Expanding a triple product gives the same three second-component terms on either association. The induction hypothesis applies at $b$ over this extension. Its entire state space has size $(|E|^2)^b=|E|^{2b}$.

Write $(A,B)$ for its reading before the move, of degrees $b,2b$. Supply the degree-one input

$$
v=(u,uA+Au).
$$

The following identity explains the choice. For any positive integer $j$,

$$
v^{[j]}=(u^{[j]}, u^{[j]}A+A u^{[j]}).
$$

In the second component only one factor can contribute $uA+Au$. The interior terms occur twice and cancel. The [formal proof](TensorCuts/RealLift.lean) uses just the dyadic case by repeated squaring.

Write $p=u^{[b]}$. The move therefore changes $A$ by $p$ and $B$ by $pA+Ap$. The input $v$ is linear in $u$ at a fixed state. It remains unchanged after the move because $up+pu=0$. Hence the induced displacement is binary-linear and a second move undoes the first. Finally use $A^2+B$ as the new reading, with the square taken in the graded algebra. Its change is

$$
(A+p)^2+B+pA+Ap+A^2+B=p^2=u^{[2b]} .
$$

This closes the induction. Both readings use one and the same state of the extension. That is what keeps the size at $|E|^{2b}$.

## 2. Obtaining real signs

Set $k=2^h$, $s=2k+1$, $q=2^s$ and $K=\mathbb F_q$. Take $E=K$ and

$$
a\star_i b=a b^{4^i}.
$$

Composition of the maps $z\mapsto a z^{4^i}$ gives this product. In the lemma, $u^{[k]}=u^{1+4+\cdots+4^{k-1}}$. Square the reading in the **ordinary field** to get $W=F^2$. Then

$$
W(T_u x)=W(x)+w,\qquad w=u^{2(4^k-1)/3}.
$$

For $u\ne0$, $uw^3=u^{2\cdot4^k-1}=u^{q-1}=1$. Consequently for the absolute trace,

$$
\operatorname{Tr}\big(u((z+w)^3+z^3)\big)
=\operatorname{Tr}(1+uwz^2+uw^2z)=1 .
$$

The two mixed terms have equal trace since $uwz^2=(uw^2z)^2$. The trace of 1 is 1 because $s$ is odd.

## 3. The identity

The inputs are indexed by $K\times X$ with $|X|=q^k$. Use the [paired sum](TensorCuts/RealTower.lean)

$$
Z_{x,a,c}=\sum_{r\in K}(-1)^{\operatorname{Tr}(r W(x)^3)}
P_{r,c+D_x(r)}\,Q_{a+r,c+D_x(r)+x}
\qquad(x,c\in X,\ a\in K).
$$

Each ordered pair of input positions determines $r,x,a,c$ uniquely. Thus the diagonal terms in the sum of squares give the product of the two squared norms. For distinct $r,t$ put $u=r+t$ and pair the cross term with the one in the form indexed by

$$
y=T_u x,\qquad a'=a+u,\qquad c'=c+D_x(r)+D_y(r).
$$

By involutivity $D_y(u)=D_x(u)$, so linearity gives $c'+D_y(t)=c+D_x(t)$. The two $P$ positions remain the same, the two $Q$ positions swap, and the trace identity reverses the product of the signs. This pairing is involutive and cancels every cross term. For $N=q^{k+1}$ it gives exactly $N^2/q$ forms.

| $k$ | $\log N$ | $q$ terms per form | $\log(N^2/q)$ |
|---:|---:|---:|---:|
| 1 | 6 | 8 | 9 |
| 2 | 15 | 32 | 25 |
| 4 | 45 | 512 | 81 |
| 8 | 153 | 131,072 | 289 |
| 16 | 561 | 8,589,934,592 | 1089 |

## 4. From dyadic levels to every size

Choose the largest power of two $k$ with $(2k+1)(k+1)\le m$. This is possible since $m\ge6$. The next level does not fit, so

$$
m<(4k+1)(2k+1)=(2s-1)s<2s^2 .
$$

Add $m-s(k+1)$ fixed binary coordinates to $X$. The displacements are zero in these coordinates and all identities above remain valid. Pad the inputs with zeroes to size $2^m\le2n$. Then $R\,2^s=2^{2m}\le4n^2$ and $\lfloor\sqrt{m/2}\rfloor+1\le s$. This gives the exact bound.

## 5. Consequence for real parity representations

For $t=2m+1$ with $m\ge6$ the [two-copy character construction](TOWER.md#a-real-parity-representation) only needs the displacement, its involution property and the trace identity. With the extended $X$ it gives dimension $2^{2m+1-s}$. Since $s>\sqrt{m/2}$, the resulting real dimension is

$$
O\left(2^{t-\sqrt t/2}\right).
$$

Even $t$ embeds into $t+1$. The requested fixed exponential saving in Hrubeš's Problem 2 remains open here. This is a written corollary, separate from the Lean proof of the real composition bound.

## Reproduction

~~~sh
python real_lift.py
python -m unittest test_real_lift
lake build TensorCuts
lake env lean Audit.lean
lake env leanchecker --verbose TensorCuts.RealTower
lake env leanchecker --verbose TensorCuts.RealBound
lake env leanchecker --verbose TensorCuts.RealLift
~~~

The Python example computes individual terms. It checks all directions at two states through $k=4$ and selected directions at $k=8$. The tests independently expand the graded product, exhaust cross-term pairs at $k=1$ and check the integer bound through 8,192 input bits. The large table rows follow from the proof without materializing the arrays.

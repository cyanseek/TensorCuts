# Exact mixed-power ranks at every exponent and dimension

[中文证明](FIXED.zh.md) · [Solver and finite proof](fixed_extremum.py) · [Tests](test_fixed_extremum.py)

Over a field $F$, take a finite-dimensional subspace $V$ of any commutative associative algebra. Let $V^n$ be the linear span of all products of $n$ elements of $V$, with repetitions allowed. Prescribe the two integers $n\ge2$ and $h=\dim V^n$. How large can

$$
 s=\dim\big(V/\{v\in V:vV^n=0\}\big)
$$

be? [Bergman’s Question 23](https://math.berkeley.edu/~gbergman/papers/Eggert.pdf#page=16) asked if $s\le h$. [Known counterexamples](https://the-omega-institute.github.io/trureturing-mdbook/Problems/bergman-question23.html) use a construction related to [Stanley’s Example 4.3](https://math.mit.edu/~rstan/pubs/pubfiles/30.pdf#page=14). Our earlier notes give [the leading term at fixed exponent](MIXED.md) and [the exact maximum when the exponent may vary](EXTREMAL.md). Here we give an **exact integer formula for every pair** $(n,h)$, independent of the field. Section 5 characterizes the possible pairs of first and penultimate positive-degree entries in a level Hilbert function of specified socle degree. The proof includes a finite computation. We make no priority claim.

For example, at $n=2$ and $h=10{,}000$ the [previous bounds](MIXED.md) were $272{,}440$ and $283{,}839$. The exact answer is **273,106**. At $h=9$ the maximum is 11 for $n=2,3$ and 12 for all $n\ge4$.

## 1. Formula and witnesses

Write $L_n(i)=\binom{i+n-1}{n}$ for $i\ge0$. For each integer $q\ge2$ let $a=a(q)$ be the least $i$ with $L_n(i)\ge q$. Thus $a\ge2$. Set $f_q(0)=0$ and define

$$
 f_q(T)=\max_{\substack{\sum i_j=T\\1\le i_j\le a}}
                 \sum_j\min(q,L_n(i_j)).
$$

**Theorem.** The maximum of $s$ over all such algebras and subspaces is

$$
 \boxed{E_n(h)=\max\Big(\{h\}\cup
 \{a+q+f_q(h-q-a):q\ge2,\ q+a\le h\}\Big).} \tag{1}
$$

The right side increases by at least one per step, by appending a part of size one. The function $f_q$ is superadditive by concatenation. Part sizes greater than $a$ would give no advantage since they can be split into $a$ and ones.

**Realization.** The value $h$ uses $h$ separate generators, one in each copy of the positive part of $F[z]/(z^{n+2})$. For a candidate indexed by $q$, take an $a$-dimensional space $X$. Choose a $q$-space $P$ of symmetric scalar $n$-linear forms on $X$ containing all forms on the first $a-1$ coordinates. Extend those forms using distinct unordered basis tuples involving the last coordinate. Here a tuple denotes the form with value one on its permutations and zero on every other basis tuple. This works without factorials.

Take one initial copy of $P$. For each part $i$ take another copy of $P$ if $i=a$, or all forms on the first $i$ coordinates if $i<a$. Denote these spaces, including the initial one, by $P_j$. Set $K=\bigoplus_j P_j$ and $U=X\oplus K$. Define a symmetric $(n+1)$-linear map $T$ with one output coordinate per copy by

$$
 T(k,x_1,\ldots,x_n)_j=k_j(x_1,\ldots,x_n).
$$

Terms with zero or at least two inputs from $K$ vanish. The span of one-slot functionals of $P$ is $X^*$, so no nonzero input kills $T$. Fixing $n$ inputs from $X$ leaves maps on $K$ spanning dimension $q$, because the initial copy is all of $P$ and every other copy is contained in $P$. Fixing one input from $K$ and $n-1$ from $X$ leaves maps on $X$ of total dimension $a+\sum i_j$ over the independent output coordinates, counting the initial $a$ separately. These two families have disjoint input supports, so their dimensions sum to $h$. Meanwhile $\dim U=a+q+f_q(h-q-a)$ for a maximizing partition.

To realize $T$ by multiplication, in the symmetric algebra on $U$ quotient out the kernel of $S^nU\to\operatorname{Hom}(U,D)$ given by $T$ with one slot free, the kernel of $T:S^{n+1}U\to D$, and all higher degrees. Here $D$ denotes the output space. These subspaces form an ideal by evaluation. Take $V=U$ in degree one. This also yields nilpotent examples by keeping just the positive degrees.

**Fast evaluation.** Write $b'=a-1$. For $k\ge1$ copies of size $a$ including the initial one, put $R=h-ka-q$. Among remaining parts of size at most $b'$, discrete convexity of $L_n$ allows transferring units from a smaller part to a larger one until the larger is full or the smaller is gone. Thus for $R=u b'+r$, $0\le r<b'$, the value is

$$
 a+kq+uL_n(b')+L_n(r).
$$

For fixed $a,k$ we have $\max(0,h-ka-L_n(a))\le R\le h-ka-L_n(b')-1$. The objective is convex on each integer interval between consecutive multiples of $b'$ and linear along those multiples. Test just the two endpoints and the first and last multiples in range. This uses $O(h\log(h+2))$ candidate evaluations since $k\le h/a$. For the example $n=2,h=10{,}000$ one witness is $(a,k,q,u,r)=(81,82,3321,0,37)$.

## 2. Reduction to ranks

We prove the upper bound. The case $s=0$ is immediate. Put $U=V/\operatorname{Ann}_V V^n$ and $D=V^{n+1}$. Multiplication induces a symmetric $(n+1)$-linear map $T$ on $U$ with no nonzero input annihilator. Let

$$
 W=\operatorname{im}(S^n U\to\operatorname{Hom}(U,D)),\qquad H=\dim W\le h.
$$

The inequality holds because the map before quotienting inputs factors through $V^n$. By monotonicity of (1) we need only prove the bound for $H$. Extend to an infinite field if necessary. All these ranks are preserved.

We use the maximum-rank observation from [the variable-exponent proof, Section 2](EXTREMAL.md). For $A$ of maximum rank in a linear space of maps, every member $L$ satisfies $L(\ker A)\subseteq\operatorname{im} A$. In bases putting $A$ in identity-block form, take the linear terms of the identically vanishing minors of $A+\lambda L$ extending the block by one row and column.

Write $M_w(u)=T(w,u,-)$ for $w\in S^{n-1}U$. Choose a subspace $K$ of **maximum dimension** $m$ satisfying $T(K,K,S^{n-1}U)=0$. If $M_w$ has maximum rank, its kernel satisfies this condition by the observation and symmetry. Thus $s\le m+H$. We can assume $m>0$. Define

$$
 B=\sum_w M_w(K),\quad Y=\{u:B(u)=0\},\quad X=U/Y,\quad
 W_0=\{g\in W:g(K)=0\}.
$$

We have $K\subseteq Y$, $B\subseteq W_0$. Write $r=\dim X$, $b=\dim B$, $p=\dim(W/W_0)$ and $e=\dim(W_0/B)$, so $H=p+b+e$.

A useful general fact is that for $S\subseteq U$ and $N\subseteq W$ with $N(S)=0$, the map $S\to W/N$ induced by $M_w$ for a maximizing $w$ has kernel of dimension at most $m$. Indeed for $u,v$ in this kernel and every $w'$ we have $M_{w'}(u)\in M_w(S)+N$. Evaluating at $v$ gives zero since $M_w(v)\in N$. Thus the kernel itself satisfies the defining condition of $K$. Taking $S=Y,N=B$, the image lies in $W_0/B$ by symmetry, so

$$
 s\le m+\min(H,r+e). \tag{2}
$$

Let $\mathcal F$ consist of $F_k=T(k,-,\ldots,-)$ for $k\in K$, viewed on $X$ since $T(K,Y,S^{n-1}U)=0$. This space has dimension $m$. Its one-slot contractions span $B$. The scalar components of all $F_k$ span a space $P$ of dimension $p$, since they pull back from the functionals $g\mapsto\psi(g(k))$ on $W$ with common kernel $W_0$. The support of a scalar form is the span of its one-slot contractions in $X^*$. The supports of $P$ together span $X^*$ by definition of $Y$.

Choose $\phi\in D^*$ simultaneously maximizing $q=\dim\phi\mathcal F$ and $c=\dim C$, where $C=\phi B$. Both are positive. We can even take a basis of $D^*$ consisting of such functionals and beginning with $\phi$, since nonzero maximal minors can be kept nonzero while avoiding any proper subspace over an infinite field. Put $d=p-q$, $t=b-c$.

The cases $H\le6$ and $q=1$ follow from [Sections 3–4 of the variable-exponent proof](EXTREMAL.md). The former gives $s\le H$. For the latter, $p=1$ gives $b=mr$ and $s\le H$, while $p>1$ forces $m=1$, giving $s\le H+1$. For $H\ge7$ the candidate $q=3,a=2$ reaches at least $H+1$ by taking a part of size two and filling with ones. Henceforth $q\ge2$. Since $\phi\mathcal F$ is supported in $C$, $q\le L_n(c)$ and $c\ge a$.

## 3. Two upper bounds

Project $\mathcal F$ and $B$ onto successive output coordinates of the chosen basis of $D^*$, each time restricting to elements vanishing on all preceding coordinates. Denote the respective image dimensions by $m_i,c_i$. They sum to $m,b$, with first entries $q,c$. The projected forms are supported on the corresponding $c_i$-space since contraction preserves the earlier zeros. Also $m_i\le q$. Consequently

$$
 m\le q+f_q(t). \tag{3}
$$

Let $S$ be the preimage in $U$ of $C^\perp\subset X$ and let $N$ be the kernel of $\phi:B\to X^*$. By the maximum-rank observation on $B\to X^*$, every scalar component of $N$ lies in $C$. Thus $N(S)=0$. On $W$ the functionals $g\mapsto\phi(g(k))$ span a $q$-space. They kill $N$ and every $M_w(S)$ by symmetry and the definition of $S$. The image of $S\to W/N$ therefore has dimension at most $H-t-q=c+d+e$. Applying the general fact of Section 2 to this $S,N$, and using $\operatorname{codim} S=c$, gives

$$
 s\le m+2c+d+e. \tag{4}
$$

Put $z=c-a$ and $\delta=z+d+e$, so $H=q+a+t+\delta$. It suffices to show $s\le m+a+f_q(\delta)$ by (3) and superadditivity.

* If $\delta<a$, each chosen output $\psi$ has $\dim(\psi\mathcal F\cap\phi\mathcal F)\ge q-d$. Forms in the intersection are supported in $\psi B\cap C$. Since $d\le a-1$ and $L_n(a-1)-L_n(a-2)\ge a-1$, we have $q-d>L_n(a-2)$. Hence $\dim(\psi B\cap C)\ge a-1$. Extend a basis of $\phi\mathcal F$ to a basis of $P$ by $d$ forms from the chosen coordinates. Each adds at most $z+1$ support dimensions beyond $C$. Thus (2) gives $s\le m+a+\delta+zd$. Now $f_q(\delta)\ge L_n(\delta)\ge\delta(\delta+1)/2\ge\delta+zd$ since $z+d\le\delta$.
* If $\delta\ge a$ and $q>3a$, take one part of size $a$, then as many more as possible and a remainder $i<a$. Since $L_n(i)\ge2i-1$, we get $f_q(\delta)\ge q+2(\delta-a)-1\ge a+2\delta$. Apply (4), observing that $2c+d+e\le2a+2\delta$.

We have reduced to $q\le3a$. Since $q>L_n(a-1)\ge a(a-1)/2$, we have $a\le6$ and $q\le18$. Every part has gain at most four times its size. Indeed $L_n(i)/i$ increases for $1\le i<a$, and $(3a-1)/(a-1)\le4$ for $a\ge3$. For $a=2$ the smaller size is just one. Equations (3)–(4) give

$$
 s\le q+4t+2a+2\delta\le4H.
$$

For $H\ge256$ the candidate $q'=45$ has $a'=a(45)\le9$ and can earn at least 45 per nine units. It gives at least $a'+45+45\lfloor(H-45-a')/9\rfloor\ge5H-256\ge4H$.

## 4. Finite part of the proof

We give all remaining inequalities and loop limits. The supplied calculation is part of this proof.

In each output step after the first, put $j=c_i$. Write $Z$ for the sum of supports of the scalar components already seen, using the entire $\mathcal F$ in each previous coordinate. Let $u$ be the dimension added to their scalar span by the current coordinate $\psi$. The subspace $B'$ of $B$ vanishing on all preceding coordinates lies in $N$. Thus $\psi B'$ has dimension $j$ and is contained in $C\subseteq Z$. The new support dimension is at most $c-j$.

For another bound, insert $x\in Z^\perp$ and $n-2$ more inputs into $F_k$. The one-slot map lies in $B'$ by symmetry. Thus for each new scalar form $f=\psi F_k$, the map $x\mapsto f(x,-,\ldots,-)$ on $Z^\perp$ takes values in symmetric $(n-1)$-linear forms supported on $\psi B'$. Its rank is at most $L_{n-1}(j)$. By transposing, this rank is exactly the dimension that the support of $f$ adds to $Z$. We can take $u$ such forms to span the increment, so the total new support dimension is at most $uL_{n-1}(j)$.

For $j=0$ both the new support and $m_i$ vanish. Drop these steps. For the others let $G(t,d)$ be the maximum of the sum of

$$
 \min(q,L_n(j))+\min(c-j,uL_{n-1}(j))
$$

over steps with $1\le j\le c$, $u\ge0$ integral, $\sum j=t$, $\sum u\le d$. The first term bounds $m_i$ and the second bounds the support increment. Therefore $m+r\le q+c+G(t,d)$. Combining this with (2)–(4), write $h_0=H-e=q+c+t+d$ to obtain

$$
 s-e\le\min\big(q+f_q(t)+h_0,\ q+f_q(t)+2c+d,\ q+c+G(t,d)\big). \tag{5}
$$

It suffices to compare this to the right side of (1) at $h_0$, by the increase of at least one per step. The check includes small $\delta$ as well.

**Bounding the exponents.** If $n\ge8$, then $a=2$ and $q\le6$ in this branch. Indeed $L_n(a-1)\ge3a$ for $a\ge3$, starting at $L_n(2)=n+1$ and increasing by at least three per step. Now $f_q$ is unchanged from $n=8$. In $G$, the first term is unchanged since it is one for $j=1$ and $q$ for $j\ge2$. In the second term keep $L_{n-1}(1)=1$ and replace $L_{n-1}(j)$ by $c$ for $j\ge2$. This is an upper bound after the minimum with $c-j$. Compare to the construction at exponent eight. Every such witness works at all higher exponents by padding every coordinate tuple in each copy with the same number of occurrences of the first variable. The tuples stay distinct, the smaller spaces remain contained in the first, and each copy still uses precisely its original variables. The baseline also persists.

**Enumeration.** For $n=2,\ldots,8$ compute the lower bounds through 255 by (1) with unbounded knapsack. For $2\le q\le18$ satisfying $q\le3a$, let $q+a\le h_0\le255$ and $0\le t\le h_0-q-a$. If the first term of (5) suffices, continue. Otherwise take every $a\le c\le h_0-q-t$ and put $d=h_0-q-t-c$. Test the second term, then the third if necessary. The recursion for $G$ takes every allowed first step, adds its gain to $G(t-j,d-u)$ and maximizes, with $G(0,d)=0$. It decreases $t$ strictly.

| Exponent | Tuples tested with the second bound | Tuples needing the third bound | Violations |
|---|---:|---:|---:|
| 2 | 145604 | 2489 | 0 |
| 3 | 8377 | 340 | 0 |
| 4 | 2659 | 161 | 0 |
| 5 | 2545 | 137 | 0 |
| 6 | 1892 | 99 | 0 |
| 7 | 1231 | 96 | 0 |
| All $n\ge8$ | 537 | 96 | 0 |

This proves the upper bound. The [certificate](fixed_extremum.py) uses only integer operations and raises an exception on a violation. The endpoint solver is independent of the knapsack used in the proof. The [tests](test_fixed_extremum.py) also construct small symmetric tensors and compute their ranks. This is a computer-assisted proof without Lean formalization.

~~~sh
python fixed_extremum.py
python -m unittest -v test_fixed_extremum
~~~

## 5. Two entries of a level Hilbert function

**Corollary.** Over every field, for positive integers $s,h$ and fixed $n\ge2$, there is a standard graded commutative Artinian level algebra $A$ of socle degree $n+1$ with $\dim A_1=s$, $\dim A_n=h$ if and only if

$$
 h\le L_n(s)\qquad\text{and}\qquad s\le E_n(h).
$$

Thus at prescribed embedding dimension and socle degree, the possible penultimate entries form an interval with an exactly computable lower endpoint. The type $\dim A_{n+1}$ may vary. For context, [Zanello’s work on type two](https://arxiv.org/abs/math/0411228) studies a setting with that last entry prescribed.

Necessity follows from generation in degree one and the theorem. Since the socle is concentrated in degree $n+1$, every nonzero homogeneous element of lower degree can be multiplied successively by degree-one elements to a nonzero top product. Thus $V=A_1$ has zero relative annihilator.

For $s\le h$, select the $s$ pure powers of degree $n$ in $s$ variables and then the first $h-s$ remaining monomials in descending lexicographic order with the first variable largest. Use as top monomials all pure powers of degree $n+1$ together with the selected mixed monomials multiplied by the first variable. Keep exactly the divisors of these top monomials, quotienting by the monomial ideal of everything else. Their degree-$n$ divisors are exactly the selected monomials, since replacing a variable by the first one can only move a monomial earlier in the order or leave it unchanged. Each retained monomial below the top can be extended, and multiplication by a single variable cannot cancel distinct surviving monomials. This is level.

For $h<s\le E_n(h)$ take a maximizing construction of Section 1. Arrange that $P$ contains every pure coordinate form, possible since $q>L_n(a-1)$. Keep the entire initial copy and at least one vector per further copy, namely the sum of its pure coordinate forms. This vector alone has full support on that copy’s variables by fixing $n-1$ equal basis inputs. If there are $v$ further copies, then $a+q+v\le h$, so we can retain subspaces of total dimension $s-a$ in $K$. Both ranks are now as required. The initial copy keeps rank $q$ and the other one-slot supports are unchanged. To realize this as a level algebra, in **every** degree $i\le n+1$ quotient the symmetric algebra by the kernel of evaluating $T$ on all complementary inputs, and kill all higher degrees. The kernels form an ideal by evaluation. Every surviving nonzero homogeneous element reaches a nonzero top product, proving the claim.

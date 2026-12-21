# How far can Bergman’s mixed-power inequality fail?

[The exact formula at every pair $(n,h)$](FIXED.md) sharpens the finite bounds below.

For the exact maximum when $n$ can vary and the first exponent attaining it, see [The first failure is at seven](EXTREMAL.md).

[中文证明](MIXED.zh.md) · [Exact examples](mixed_power.py) · [Tests](test_mixed_power.py) · [A different hypothesis on powers](LAYERS.md)

Fix a field $F$ and an integer $n\ge 2$. Let $V$ be a finite-dimensional subspace of an associative commutative $F$-algebra, with or without identity. Define

$$
 W=V^n=\operatorname{span}\{v_1\cdots v_n:v_i\in V\},\quad
 h=\dim W,\quad s=\dim\big(V/\{v\in V:vW=0\}\big).
$$

Thus $s$ counts the independent ways an extra factor from $V$ can act on all products of length $n$. [Bergman’s Question 23, equation (22)](https://math.berkeley.edu/~gbergman/papers/Eggert.pdf#page=16) asks whether $s\le h$. The answer is already known to be negative. We ask for the largest possible $s$ at **each prescribed $h$**, allowing the algebra and $V$ to vary. Write this maximum as $E_{n,F}(h)$.

**Theorem.** Put $\beta=1-1/n$. As $h\to\infty$,

$$
 \boxed{E_{n,F}(h)=
 \frac{\beta^\beta}{(1+\beta)^{1+\beta}(n!)^{1/n}}\,
 h^{2-1/n}+O_n(h^{2-2/n}).}
$$

The estimates are uniform in the field. For $n=2$ the leading term is $2h^{3/2}/(3\sqrt6)$. At $h=10{,}000$ the finite estimates below give $272{,}440\le E_{2,F}(h)\le283{,}839$. Even $h=7$ admits $s=8$.

### Context and scope

[Stanley, Example 4.3](https://math.mit.edu/~rstan/pubs/pubfiles/30.pdf#page=14) gives the classical construction with a reversed dual module. [A public refutation of Question 23](https://the-omega-institute.github.io/trureturing-mdbook/Problems/bergman-question23.html) explains the connection and gives an all-field family with unbounded ratio. The extremal estimate here uses multiple dual modules and a matching upper bound for arbitrary multiplication. We make no priority claim. The question uses the span of **mixed** products. [Eggert’s conjecture](https://arxiv.org/abs/2612.28571) concerns the span of pure $p$th powers in characteristic $p$ and is a separate problem.

## 1. An explicit family

Use $r\ge1$ variables and $t\ge1$ copies. A multi-index is a vector of nonnegative integers, with size the sum of its coordinates. Take a basis of symbols

- $e_\alpha$ for $1\le|\alpha|\le n$,
- $f_{j,\alpha}$ for $1\le j\le t$ and $0\le|\alpha|\le n$.

Multiply $e$'s by adding indices, giving zero above degree $n$. The product $e_\alpha f_{j,\delta}$ is $f_{j,\delta-\alpha}$ if $\alpha\le\delta$ coordinatewise and zero otherwise. Two $f$'s multiply to zero. Extend by symmetry and bilinearity. Associativity with one $f$ follows because both bracketings subtract the same sum of indices, with exactly the same criterion for a nonzero answer. In particular a sum of size greater than $n$ cannot be subtracted. With two or more $f$'s both bracketings vanish.

Take $V$ spanned by the $e$'s of size one and the $f$'s of size $n$. Its $n$-fold products span exactly the $e$'s of size $n$ and the $f$'s of size one. Each latter symbol is obtained by subtracting $n-1$ unit indices from an index of size $n$. Multiplication by $e_\alpha$ of size $n$ reads the coefficients of $f_{j,\alpha}$ in the output coordinates $f_{j,0}$. Multiplication by $f_{1,\epsilon_i}$ reads the coefficient of $e_{\epsilon_i}$, where $\epsilon_i$ is a unit index. Thus the relative annihilator is zero. With

$$
 L_n(r)=\binom{r+n-1}{n}
$$

we have exactly

$$
 h=L_n(r)+tr,\qquad s=r+tL_n(r).
 \tag{1}
$$

All formulas work in every characteristic. In particular $n=r=t=2$ gives a 17-dimensional algebra, $s=8$ and $h=7$. To add one to both $h$ and $s$, take a direct sum with the positive ideal of $F[z]/(z^{n+2})$ and adjoin just the generator $z$ to $V$. All these examples are nilpotent.

## 2. Two cuts of the same multiplication tensor

Set

$$
 R_n(a)=\max_{c\in\mathbb Z_{\ge1}}\frac{\min(a,L_n(c))}{c}.
$$

We will prove the finite bound

$$
 s\le h+\max_{0\le a\le h,\ a\in\mathbb Z}(h-a)R_n(a).
 \tag{2}
$$

The relevant tensor sends $v_0,\ldots,v_n$ to $v_0\cdots v_n$. Grouping any $n$ factors limits the intermediate dimension to $h$. We need two different groupings to charge two **disjoint portions** of this dimension.

### Splitting the budget

We may extend scalars to an infinite field. The values $h,s$ are ranks of finite matrices of products and of the map $V\to\operatorname{Hom}(W,V^{n+1})$. They are preserved. Choose $z\in V^{n-1}$ maximizing the rank of $M_z:V\to W,\ v\mapsto vz$. Put $K=\ker M_z$.

For every $y\in V^{n-1}$ one has $M_y K\subseteq M_z V$. To check this, put $M_z$ into a block matrix with an identity of size $\rho$ and zeros elsewhere. All $(\rho+1)$-minors of $M_z+\lambda M_y$ vanish identically. Taking the identity block with one extra row and column, the coefficient of $\lambda$ is the corresponding entry of the lower right block of $M_y$. This also covers rank zero, and empty blocks give a vacuous condition.

Consequently

$$
 B=K V^{n-1}\subseteq zV,\qquad KB=0.
$$

Indeed $Kz=0$. Set $b=\dim B$, $a=\dim(W/B)=h-b$. The dimension lost by passing from $V$ to $K$ is at most $h$. Write $V=K\oplus X$ and $D=V^{n+1}$. Each $k\in K$ gives the symmetric multilinear map

$$
 F_k:\underbrace{X\times\cdots\times X}_{n}\longrightarrow D,\qquad
 (x_1,\ldots,x_n)\longmapsto k x_1\cdots x_n .
$$

A product involving $k$ and one further factor from $K$ is zero by $KB=0$. Hence the kernel of $k\mapsto F_k$ is exactly $K\cap\operatorname{Ann}_V W$. If $\mathcal F$ is the image, $s\le h+\dim\mathcal F$.

### Counting pivots

Fix bases of $X$ and $D$. Record one coefficient for each output $j$ and unordered input tuple, represented by a multi-index $\alpha$ of size $n$. These are values on basis tuples, with **no multinomial factors**. Order the pairs $(j,\alpha)$ first by output and then lexicographically on $\alpha$. In a basis of $\mathcal F$ obtained by elimination, the largest nonzero pairs are distinct.

Two elementary facts about leading positions will be used. In any subspace of a coordinate space the number of different leading positions of its nonzero elements equals its dimension, by echelon reduction. Also, subtracting a common multi-index from two comparable indices preserves their order whenever both differences are defined.

1. **At most $a$ distinct input indices $\alpha$ occur.** For a leading pair $(j,\alpha)$, its scalar component at $j$ has leading position $\alpha$. All scalar components lie in the image of $(W/B)^*$ under pullback along the product of $n$ factors in $X$ followed by projection. This holds since $kB=0$. This image has dimension at most $a$.
2. **At most $b$ distinct pairs $(j,i)$ occur with $\alpha_i>0$.** Fix the $n-1$ inputs described by $\alpha-\epsilon_i$. The resulting map $X\to D$ has leading position $(j,i)$, ordering the units by the same lexicographic convention. Fixing inputs retains just the coefficients whose index dominates $\alpha-\epsilon_i$ and subtracts that index. All such maps are multiplications by elements of $B$, so their span has dimension at most $b$.

Let $c_j$ count the distinct input variables paired with $j$ in step 2. For this output at most $L_n(c_j)$ multi-indices are available and step 1 gives the additional limit $a$. Omitting unused outputs gives

$$
 \dim\mathcal F\le\sum_{j:c_j>0}\min(a,L_n(c_j))
 \le R_n(a)\sum_j c_j\le bR_n(a).
$$

This proves (2). Nothing in the argument assumes a graded ambient algebra or a bound on its dimension.

## 3. Matching the constant

For $a\ge1$ let $q$ be the least positive integer with $L_n(q)\ge a$. Since $L_n(c)/c$ increases while $a/c$ decreases, it suffices to test $q$ and, if positive, $q-1$. We have $q=(n!a)^{1/n}+O_n(1)$ by bounding the factors of $n!L_n(q)$ between $q$ and $q+n-1$. Therefore

$$
 R_n(a)=(n!)^{-1/n}a^\beta+O_n(a^{1-2/n}).
$$

Also $R_n(0)=0$. The maximum of $(h-a)a^\beta$ on $[0,h]$ occurs at $a=\beta h/(1+\beta)$. Substitution into (2) gives the asserted upper bound.

For the lower bound let $r=\lfloor(n!\beta h/(1+\beta))^{1/n}\rfloor$, take $a=L_n(r)$ and $t=\lfloor(h-a)/r\rfloor$. For large $h$ both parameters are positive. Apply (1) and pad the remaining $h-a-tr<r$ dimensions as above. We have

$$
 a=\frac{\beta h}{1+\beta}+O_n(h^{1-1/n}),\qquad
 s=\frac{(h-a)a}{r}+O_n(h).
$$

Replacing $a$ and $r$ by their respective leading terms changes the last expression by $O_n(h^{2-2/n})$. This gives the same coefficient for every sufficiently large integer $h$. For other $h$, direct sums of the one-generator example show the constraint is nonempty. The finite upper bound ensures a maximum exists.

## Reproduction

~~~sh
python mixed_power.py
python -m unittest -v test_mixed_power
~~~

The program multiplies the basis elements, checks associativity on basis triples and finds a unit minor in the multiplication action for finite examples. The upper bound and the asymptotic theorem are proved in writing above. They have not been formalized in Lean.

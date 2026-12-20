# Sharp widths for exact causal lookup

[中文](CAUSAL.zh.md) · [Model](FIRST.md) · [Construct and check the factors](causal.py)

Take the [single crossed bank](FIRST.md) with unsigned modular decoding, $b$ fractional bits and $q\ge1$ integer bits. The supported queries are $1\le i\le j\le d$. Reversing both labels gives the lower triangular causal mask. All $d^2$ candidate scores must be correct for each supported query. The grid constraint applies everywhere. Write $N=\binom{d+1}2$ for the support size and $v_*$ for the minimum number of products. This model concerns exact score tables. It does not estimate the runtime of an attention layer.

| Condition | Exact minimum $v_*$ | Proof |
|---|---|---|
| $b(d-1)<q$ | $N$ | [First saving](FIRST.md) |
| $b\ge q$ | $\lfloor(d+1)^2/4\rfloor$ | [Middle.lean](TensorCuts/Middle.lean) |
| $q=2rb,\ b,r\ge1,\ d+1=(r+1)M+u,\ u\in\{0,1\}$ | $N-\binom M2-u\lfloor M/(r+1)\rfloor$ | [Causal.lean](TensorCuts/Causal.lean) for $u=0$, [Padding.lean](TensorCuts/Padding.lean) for $u=1$ |

In particular **every** length is covered for $q=2b$. At $d=16$, the 136 supported queries require exactly 104 products for $q=2b$ and 72 for $q\le b$.

[A general construction for even ratios](STAGGERED.md) also covers all lengths for $q=4b$ and bounds the gap independently of $d$ for each $q=2rb$.

## Lower bound from several cuts

Use vertices $0,\ldots,d$ and identify the query $(i,j)$ with the edge $(i-1,j)$. Its interval contains the time positions $i,\ldots,j$. Equivalently take the strict triangular mask on $d+1$ vertices. The extra empty row and column have no effect by the [supported-matrix reduction](TensorCuts/Lookup.lean).

Fix $t$ cuts between consecutive vertices, and let $F$ count intervals missing them all. With $A=q+b-bt>0$, any exact width $v$ satisfies

$$
 \boxed{A(N-v)\le bF.}
$$

Indeed, in the matrix on supported edges the position $(e,f)$ is unspecified exactly when $f$ ends at or before the start vertex of $e$. Let $p_e$ count cuts before or at the start vertex of $e$, counting the cut between $c-1$ and $c$ at $c$. Let $h_e$ indicate that the edge crosses some cut. Multiply row $e$ by $2^{b(p_e+1)}$ and column $f$ by $2^{-b(p_f+h_f)}$.

* At an unspecified position $p_f+h_f\le p_e$. The multiplier clears the grid denominator.
* At a prescribed position a multiple of $2^q$ remains a multiple of $2^A$ after scaling.

Undo the wraps on prescribed entries, retaining the scaled entries elsewhere. The resulting integral matrix is lower triangular in start order, with diagonal $2^{b(1-h_e)}$. Its determinant is $2^{bF}$. Its difference from the scaled raw matrix is a multiple of $2^A$. Expanding by rows as in the [determinant proof](DETERMINANT.md), at least $N-v$ corrected rows are needed in a nonzero term. This gives the inequality. [Capacity.lean](TensorCuts/Capacity.lean) proves the general rescaling statement and the interval bound.

For fixed $t$, divide $d+1$ vertices as evenly as possible into $t+1$ blocks. This minimizes $F$ because a block of size $m$ contributes $\binom m2$. A separate rectangle inequality gives $v\ge \lfloor(d+1)^2/4\rfloor$ at every precision. Use all edges across the middle cut. Their fitting submatrix is the identity modulo $2^q$.

## Matching constructions

Any chain of $s+1$ ordered, nonoverlapping intervals with $bs\ge q$ saves one product by the [path construction](FIRST.md). Endpoints of successive edges may coincide. The paths must have disjoint **edge sets**, and may share vertices. [Paths.lean](TensorCuts/Paths.lean) builds simultaneous independent kernel vectors.

**When $b\ge q$.** Split the vertices into $m$ left and $n$ right with $n\le m\le n+1$. Pair every edge inside a side with a different edge across the split. A left edge $(x,y)$ gets $(y,m+n-1-x)$ and a right edge $(m+x,m+y)$ gets $(n-1-y,m+x)$. Within each rule the assignments are injective. The sums of endpoints of the assigned edges are respectively at least $m+n$ and below $m+n$. Each pair costs one, and unused crossing edges each cost one. This gives $mn$, matching the rectangle bound.

**When $q=2rb$ and $d+1=(r+1)M$.** For each $0\le x<y<M$ take consecutive edges of

$$
 x,\ y,\ M+x,\ M+y,\ \ldots,\ rM+x,\ rM+y.
$$

Each list has $2r+1$ edges. Edges within a block determine $(x,y)$, and so do edges between blocks. We save $\binom M2$ products. With cuts at the $r$ block boundaries, $F=(r+1)\binom M2$ and $A=(r+1)b$, giving equality. The formal theorem is `TensorCuts.Masked.causal_formula`.

**One extra vertex.** Now let $d+1=(r+1)M+1$ with the last block enlarged. The same cuts allow at most $\binom M2+\lfloor M/(r+1)\rfloor$ savings. In the last block take consecutive disjoint groups of $r+1$ residues $a,\ldots,a+r$. For each $x=a,\ldots,a+r-1$, change the final edge of the old $(x,x+1)$ path from $(rM+x,rM+x+1)$ to $(rM+x,(r+1)M)$. The freed edges are used by the additional list

$$
 a,\ M+a,\ \ldots,\ rM+a,\ rM+a+1,\ \ldots,\ rM+a+r,\ (r+1)M.
$$

The earlier interblock edges of this list have equal residues, unlike the old strictly decreasing interblock transitions. The last edge uses the one remaining residue of the group. Thus all new paths are edge-disjoint and the integer bound is attained. [Extra.lean](TensorCuts/Extra.lean) proves the count and the lower bound. The theorem `TensorCuts.Masked.extra_formula` in [Padding.lean](TensorCuts/Padding.lean) proves the construction and optimality.

## Reproduce

For every integral ratio $q/b$ with $b>0$, the [finite certificate table](PATHS.md) also reaches the cut bound for all lengths through 32.

```sh
python causal.py --d 16 --b 1 --q 2
python causal.py --d 16 --b 3 --q 3
python causal.py --d 20 --b 2 --q 8
python -m unittest test_causal
```

The [tests](test_causal.py) check the actual factors with exact integers, compare cut selection to exhaustive cut sets through length eight, and test the extra-vertex construction. The program returns bounds for other parameters. It reports the difference explicitly when they fail to coincide. General optimality for arbitrary bit ratios is open here.

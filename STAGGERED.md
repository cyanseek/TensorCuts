# Even bit ratios at arbitrary causal lengths

[中文](STAGGERED.zh.md) · [Setting and cut bound](CAUSAL.md) · [Implementation](causal.py)

Let $q=2rb$ with $b,r\ge1$. Put $s=r+1$ and write

$$
 d+1=sM+u,\qquad M=as+h,\qquad 0\le u,h<s.
$$

For exact causal lookup by the crossed bank, let $K=\binom{d+1}2-v_*$ be the largest possible saving over one product per query. Then

$$
 \binom M2+au+\max(0,h+u-s)\ \le K\le\
 \binom M2+au+\left\lfloor\frac{hu}{s}\right\rfloor .
$$

The difference is **at most $\lfloor s/4\rfloor$ products, independent of the sequence length**. For $h+u\le s$ use $hu\le s^2/4$. Otherwise subtract $h+u-s$ inside the floor and use $(s-h)(s-u)\le s^2/4$. In particular this gives the exact answer at every length for $q=4b$ as well as $q=2b$.

## Proof

Partition the $d+1$ vertices into $s-u$ small blocks of size $M$ followed by $u$ large blocks of size $M+1$. The $s-1$ boundaries miss $F=s\binom M2+uM$ edges and each saved rank costs $sb$ bits. The [cut inequality](TensorCuts/Capacity.lean) gives $K\le\lfloor F/s\rfloor$. If $M=0$, use $b(d-1)<q$ to obtain $K=0$ directly. Below assume $M\ge1$.

We pack edge-disjoint increasing paths of $2s-1$ edges. Each saves one product by [Paths.lean](TensorCuts/Paths.lean), since $b(2s-2)=q$. Label the vertices of each block by residues beginning at zero.

1. For every $x<y<M$, in every block visit $x$ and then $y$, connecting the blocks in order. In a large block replace $y$ by $M$ if $y=x+1$. Within each block the new destinations still distinguish the pairs for fixed $x$. A transition to the next block also identifies its pair by the destination $x$ and the preceding endpoint. The $\binom M2$ paths are disjoint in edges.
2. These paths leave available every transition between consecutive small blocks or into the first large block with unchanged residue. Inside a large block all unit steps are free. Between two large blocks all transitions dropping the residue by one are free, since every old transition there drops by at least two.
3. Split the residues $0,\ldots,M-1$ into $a$ groups of length $s$ and a final group of length $h$. For a group beginning at $z$ with length $w$, put $c=\max(0,w+u-s)$. For each $0\le i<c$ start at $z+i$ and go through the small blocks horizontally to the first large block. In large block $j=0,\ldots,u-1$ take $w$ consecutive unit steps if $j=i$, one unit step if $j\ge c$, and none otherwise. At each boundary between large blocks reduce the residue by one.
4. Each such path uses $s-1$ transitions and $w+u-c=s$ unit steps. Up to block $i$ the entry residue is $z+i-j$, so the long run starts at $z$. For $i<j<c$ it is $z+w+i-j$. From block $c$ onward it is $z+w+i-c$, between $z$ and $z+w-1$. Thus the path exists. For fixed $j<c$, exit offsets of paths already taking their long run are $w+i-j$, and those still waiting are $i-j$. The two ranges are disjoint since $c\le w$. For $j\ge c$, all exit offsets $w+i-c+1$ are distinct. Transition starts always lie in $(z,z+w]$ between large blocks, and unit steps start in $[z,z+w)$. Therefore even adjacent groups do not reuse an edge. Inside a block either one long run occurs or the unit starts are distinct.

There are $au+\max(0,h+u-s)$ extra paths. This proves the lower bound on savings. All factors can be constructed by the sparse integer procedure in [first_saving.py](first_saving.py).

For $d=16,b=1,q=4$, the 136 queries need exactly 123 products. For $d=25,b=1,q=6$ the construction uses 308 and the lower bound is 307. [An independent 18-path certificate](PATHS.md) attains 307.

```sh
python causal.py --d 16 --b 1 --q 4
python causal.py --d 25 --b 1 --q 6
python -m unittest test_causal
```

[Balanced.lean](TensorCuts/Balanced.lean) proves the lower bound. [Lanes.lean](TensorCuts/Lanes.lean) and [Staggered.lean](TensorCuts/Staggered.lean) prove the path layout and the additive guarantee `uniform_gap`. The statement `four_bits` gives exact optimality for every length at $q=4b$. The [tests](test_causal.py) check all path edges for $1\le d\le119$, $1\le r\le13$, and verify every output score for the subgrid $d\le12$. These are 1,547 path systems and 156 full-table checks.

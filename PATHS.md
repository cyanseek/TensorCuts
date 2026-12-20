# The cut bound is exact through length 32 at every positive integral ratio

[中文](PATHS.zh.md) · [Model and lower bound](CAUSAL.md) · [Path witnesses](paths.json) · [Independent checker](verify_paths.py)

For the triangular mask and one crossed bank, let $b\ge1$ and $q=kb$ for a positive integer $k$. For every $1\le d\le32$ the exact minimum width is

$$
 v_*=\binom{d+1}2-\min_{0\le t\le\min(k,d)}
       \left\lfloor\frac{F_t}{k+1-t}\right\rfloor,
 \qquad
 F_t=(t+1)\binom m2+um,\quad d+1=(t+1)m+u,\quad 0\le u<t+1.
$$

For $k\ge d$ no product can be saved, at any length. Thus the finite part has $1+2+\cdots+32=528$ cases. No claim of general equality beyond this range is needed. The [even-ratio bound](STAGGERED.md) and the other proved families continue to apply at larger lengths.

## Evidence and proof

The [cut theorem](TensorCuts/Capacity.lean) gives the lower bound on width for all lengths. For the reverse inequality use [the explicit constructions](causal.py) where they match. For each of the remaining 172 cases, [paths.json](paths.json) supplies a list under the key `d,k`. A path lists $k+2$ strictly increasing vertices in $0,\ldots,d$. Each consecutive pair is an edge. No edge occurs twice in one case. The [path theorem](TensorCuts/Paths.lean) saves one product per path since $bk=q$. Thus a list of exactly the minimum in the formula proves equality. The same paths work for every $b$ at that ratio.

At $d=25,k=6$, three cuts leave blocks of sizes $6,6,7,7$. The missed count is 72, the denominator is 4, and the width is at least $325-18=307$. The list contains 18 paths with 126 distinct edges. This attains 307, improving the general construction's 308. At $d=16$ the exact widths for $k=1,2,3,4$ are 72, 104, 116 and 123.

To find lists one can use binary variables $x_{hij}$ for choosing edge $i<j$ at stage $0\le h\le k$. Use each edge in at most one stage, prescribe the desired number of edges per stage and equate incoming and next-stage outgoing counts at every vertex. Matching the two lists at each vertex decomposes a feasible solution into paths. Integer optimization was used only to find the certificates. All lower bounds come from the proof.

```sh
python verify_paths.py
python verify_paths.py --all-scores
python causal.py --d 25 --b 1 --q 6
python causal.py --d 25 --b 1 --q 6 --formula-only
```

The standard-library checker independently minimizes the missed count by dynamic programming over positive block sizes. It checks the 2,008 supplied paths, their lengths, disjointness and width, and compares the generated factor counts in all 528 cases. The optional full pass evaluates 101,708,552 integer scores at $b=1$, including every candidate for each supported query. It expects `(528, 172, 2008, 528)`. The general cut and path implications have Lean proofs. The enumeration and the certificate checker are separate, reproducible finite computations.

# Eight cuts suffice at second exponent 1.696307

[中文](EIGHT.zh.md) · [Earlier seven leaves](RECROSS.md) · [Integer certificate](eight.py) · [Lean](TensorCuts/Eight.lean)

Consider the three-field equality table $\prod_{i=1}^3[x_i=y_i]$. Each field takes $d$ values. A bank sums integer products, each with one factor using one endpoint per pair and the other factor using the complementary endpoints. A plus sign selects $x_i$. Only $A=+++$, $B=++-$ and $C=+-+$ are available.

**For every sufficiently large integer $d$, the table is exact with at most $\lfloor d^{2.6}\rfloor$, $\lfloor d^{1.696307}\rfloor$ and $\lfloor d^{1.4}\rfloor$ products respectively.** In particular this resolves the $1.700$ case left open by the [earlier construction](RECROSS.md). The first and third budgets stay fixed. The threshold for general constructions remains undetermined.

## The certificate

Apply [shifted crossing, Theorem 4.1](https://mathcommunity.github.io/oai-math-revised/papers/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=17) in its integer form. A wire of weight $p$ carries $K^p$ labels. Two wires of weights $p,q$ can branch into two summands with internal weights $x,y$ if all weights are positive and $x^2+y^2>2(p^2+q^2)$. Indeed, increase $p,q$ slightly and reduce $x,y$ proportionally to equality. The theorem at parameter $\lceil\log_2 K\rceil$ then has room for the input labels and for both subexponential output factors. Restrict to the desired inputs and pad unused channels with zeros. Only seven applications are needed. The resulting identity remains valid after contracting any other indices.

Use the [same slot convention](recross.py) throughout. The initial slots are $(0,1),(2,3),(4,5)$ of weight $M=10^8$. The endpoints are ordered $x_1,y_1,x_2,y_2,x_3,y_3$. For slots $(a,b),(c,d)$, swap $c,d$ on branch 1. Replace the chosen slots by $(a,n),(c,n)$, append $(b,n+1),(d,n+1),(n,n+1)$, and advance the next vertex $n$ by two from its initial value 6. Only the last edge gets the new weight. A mask uses one bit per vertex, starting at the least significant bit.

| Path | Slots | Output weights | Squared slack |
|---|---|---|---:|
| ∅ | 0, 1 | 195415676, 42575975 | 73737601 |
| 0 | 2, 5 | 259999999, 169630699 | 670154650 |
| 1 | 2, 5 | 139999999, 63446258 | 79801315 |
| 11 | 3, 8 | 49506118, 159999999 | 91024797 |
| 110 | 0, 8 | 159999999, 49506118 | 91024797 |
| 1101 | 5, 8 | 97424024, 46742296 | 84897814 |
| 11011 | 7, 17 | 54848049, 70618463 | 164030484288 |

| Path | Mask | Cut slots | Bank | Weight |
|---|---:|---|---|---:|
| 00 | 682 | 8 | A | 259999999 |
| 01 | 410 | 8 | B | 169630699 |
| 10 | 678 | 8 | C | 139999999 |
| 111 | 1642 | 0, 11 | A | 259999999 |
| 1100 | 11882 | 9, 14 | A | 259999999 |
| 11010 | 20134 | 7, 17 | C | 139999999 |
| 110110 | 167590 | 5, 15, 20 | C | 139999999 |
| 110111 | 107866 | 11, 14, 20 | B | 169630699 |

The key change happens below path 11. Reuse slot 8 with the two outer wires in succession, releasing two summands to A. Use it once more with slot 5. The final crossing of slots 7 and 17 assigns the two remaining summands to C and B. The low six mask bits are always 42, 26 or 38. In particular, the fourth bank never appears at a leaf.

Fixing the cut labels lets the two sides sum their internal labels separately. The resulting integer product counts are at most $3K^{259999999},2K^{169630699},3K^{139999999}$. Choose the least $K$ with $d\le K^M$. Then $K^M\le 2^M d$. For each target exponent $s\le3$, the count is bounded by $3K^{Ms-1}\le 3(2^M)^3d^s/K$. For all sufficiently large $d$ this is at most $d^s$. Integrality gives the floors.

## How far this particular tree goes

Fix these slots and masks. Normalize all three starting weights to 1, and use the sum of cut weights to charge each leaf. Set $a=2.6$, $c=1.4$ and $1.688\le b\le1.700$. Take positive roots in

$$
\begin{aligned}
r^2&=(a^2+b^2)/2-1,& u^2&=4-r^2,\\
v^2&=2(1+u^2)-c^2,& w^2&=2(1+v^2)-(a-1)^2,\\
j^2&=2(u^2+v^2)-(c-u)^2,\\
F(b)&=(c-2u)^2+(b-2w)^2-2(u^2+j^2).
\end{aligned}
$$

Strict crossing with leaf costs strictly inside the budgets is feasible **exactly when $F(b)>0$** for this fixed tree.

* Leaves 00 and 01 force the root's first output below $r$, so its second output exceeds $u$. Leaf 10 forces the continuing output above $v$.
* Leaves 111 and 1100 each pay one external wire. The continuing outputs at 11 and 110 therefore both exceed $w$. Leaf 11010 pays the root's second weight and one new wire. The other output at 1101 must exceed $j$.
* The last two output caps are consequently below $c-2u$ and $b-2w$. Their inputs exceed $u,j$. This forces $F(b)>0$.
* Conversely, start with the limiting choices above. Decrease $r$ and each output closing a leaf slightly, choosing every continuing output just above its required minimum, in tree order. All square roots and remaining caps are positive on this interval. By continuity a positive final slack survives. Rational weights sufficiently close still work and clearing denominators gives integer weights.

Here $u,v,w,j$ decrease strictly with $b$ and both last caps increase, so $F$ is strictly increasing. At the endpoints $u$ lies between 0.418 and 0.443 and $w$ between 0.469 and 0.549. The unique zero lies in $(1.69630665,1.69630666)$. To check the signs with rational arithmetic, expand $F=3c^2+b^2+4w^2-4v^2-8cu-4bw$ and square twice, checking positivity first. This argument limits the chosen construction with these leaf charges. Other trees, other masks or sharing products across leaves could change the bound.

## Reproduction

```sh
python eight.py
python -m unittest test_eight test_recross
lake build TensorCuts
lake env lean Audit.lean
lake env leanchecker --verbose TensorCuts.Eight
```

The Lean theorem `below_seventeen_tenths` derives the $1.696307$ result from `ShiftedLaw`, including the wiring, integer factors and rounded budgets. The continuous threshold argument is separate. Python checks the signs, the displayed integer plan and a smaller $1.6967$ plan. A two-label example recombines 34 actual products on all 64 inputs. It illustrates the contractions independently of the asymptotic widths. No runtime improvement for a deployed model is inferred.

# 因果掩码下精确检索的最小宽度

[English](CAUSAL.md) · [模型](FIRST.zh.md) · [构造和核验因子](causal.py)

采用[单交叉库](FIRST.zh.md)，无符号模读出，小数 $b$ 位，整数 $q\ge1$ 位。查询满足 $1\le i\le j\le d$，反转标签顺序即为下三角因果掩码。每条受支持查询都要求全部 $d^2$ 个候选分数正确，网格约束适用于所有分数。记 $N=\binom{d+1}2$ 为查询数，$v_*$ 为最少乘积数。该模型研究精确分数表，未估计实际注意力层的运行速度。

| 条件 | 精确最小宽度 $v_*$ | 证明 |
|---|---|---|
| $b(d-1)<q$ | $N$ | [首次节省](FIRST.zh.md) |
| $b\ge q$ | $\lfloor(d+1)^2/4\rfloor$ | [Middle.lean](TensorCuts/Middle.lean) |
| $q=2rb,\ b,r\ge1,\ d+1=(r+1)M+u,\ u\in\{0,1\}$ | $N-\binom M2-u\lfloor M/(r+1)\rfloor$ | $u=0$ 见 [Causal.lean](TensorCuts/Causal.lean)，$u=1$ 见 [Padding.lean](TensorCuts/Padding.lean) |

特别地，$q=2b$ 时覆盖**所有长度**。例如 $d=16$ 有 136 条查询，$q=2b$ 时恰需 104 个乘积，$q\le b$ 时恰需 72 个。

[偶数倍位宽的一般构造](STAGGERED.zh.md)进一步覆盖 $q=4b$ 的所有长度，并在每个 $q=2rb$ 下给出与 $d$ 无关的差距上界。

## 用多个切点证明下界

取顶点 $0,\ldots,d$，把查询 $(i,j)$ 看作边 $(i-1,j)$。其区间包含时间位置 $i,\ldots,j$。这等价于在 $d+1$ 个顶点上取严格上三角掩码。由[支持矩阵归约](TensorCuts/Lookup.lean)，多出的一条空行和一条空列不影响最小宽度。

在相邻顶点之间放 $t$ 个切点，记 $F$ 为没有跨过任何切点的区间数。若 $A=q+b-bt>0$，则每个精确方案的宽度 $v$ 都满足

$$
 \boxed{A(N-v)\le bF.}
$$

在以支持边为行列指标的矩阵中，位置 $(e,f)$ 不受约束当且仅当 $f$ 的终点不晚于 $e$ 的起点。顶点 $c-1,c$ 之间的切点记作 $c$，令 $p_e$ 为不大于 $e$ 起点的切点数，$h_e$ 表示该边是否跨过至少一个切点。将第 $e$ 行乘以 $2^{b(p_e+1)}$，第 $f$ 列乘以 $2^{-b(p_f+h_f)}$。

* 不受约束的位置满足 $p_f+h_f\le p_e$，乘数足以消去分母。
* 受约束处，原来 $2^q$ 的整数倍经缩放后仍是 $2^A$ 的整数倍。

将受约束处的回绕项消去，其余位置保留缩放后的值。所得整数矩阵按起点排序为下三角阵，对角元为 $2^{b(1-h_e)}$，行列式等于 $2^{bF}$。它与原始分数缩放后的差逐项为 $2^A$ 的整数倍。按[行列式证明](DETERMINANT.zh.md)逐行展开，每个非零项至少使用 $N-v$ 行修正，故得结论。[Capacity.lean](TensorCuts/Capacity.lean) 证明了一般缩放定理和区间界。

固定 $t$ 时，将 $d+1$ 个顶点尽量等分为 $t+1$ 块可以最小化 $F$，因为大小为 $m$ 的块贡献 $\binom m2$。另外，任何精度下都有矩形下界 $v\ge \lfloor(d+1)^2/4\rfloor$。取所有跨过中间切点的边，对应子矩阵模 $2^q$ 为单位阵。

## 达到下界的构造

对 $s+1$ 条依次排列、区间不相交的边，若 $bs\ge q$，则由[路径构造](FIRST.zh.md)可以省一个乘积。前一条边的终点可以是下一条边的起点。不同路径之间要求**边集不相交**，允许共用顶点。[Paths.lean](TensorCuts/Paths.lean) 证明这些路径能同时产生相互独立的零空间向量。

**当 $b\ge q$。** 将顶点分为左边 $m$ 个、右边 $n$ 个，满足 $n\le m\le n+1$。每条同侧边与一条不同的跨侧边配对。左边的 $(x,y)$ 配 $(y,m+n-1-x)$，右边的 $(m+x,m+y)$ 配 $(n-1-y,m+x)$。两种规则分别单射，且指定跨侧边的端点之和前者至少为 $m+n$，后者小于 $m+n$。每对用一个乘积，剩余跨侧边各用一个，共 $mn$ 个，达到矩形下界。

**当 $q=2rb$ 且 $d+1=(r+1)M$。** 对每个 $0\le x<y<M$，取以下列表相邻顶点间的边

$$
 x,\ y,\ M+x,\ M+y,\ \ldots,\ rM+x,\ rM+y.
$$

每条路径有 $2r+1$ 条边。块内边和块间边都能分别恢复 $(x,y)$。构造省下 $\binom M2$ 个乘积。在 $r$ 个块间界面放切点，有 $F=(r+1)\binom M2$ 且 $A=(r+1)b$，正好达到下界。形式化定理为 `TensorCuts.Masked.causal_formula`。

**多一个顶点。** 若 $d+1=(r+1)M+1$，将末块加大一位。同样的切点至多允许节省 $\binom M2+\lfloor M/(r+1)\rfloor$ 个乘积。把末块的前 $M$ 个余数依次分成每组 $r+1$ 个的完整组 $a,\ldots,a+r$，忽略零头。对 $x=a,\ldots,a+r-1$，将原来 $(x,x+1)$ 路径的最后一条边由 $(rM+x,rM+x+1)$ 改为 $(rM+x,(r+1)M)$。腾出的边用于下列新增路径

$$
 a,\ M+a,\ \ldots,\ rM+a,\ rM+a+1,\ \ldots,\ rM+a+r,\ (r+1)M.
$$

新增路径的块间边两端余数相等，原路径的块间边余数严格下降。末边使用该组唯一剩余的余数。因此路径之间不共用边，达到取整后的下界。[Extra.lean](TensorCuts/Extra.lean) 证明计数与下界，[Padding.lean](TensorCuts/Padding.lean) 的 `TensorCuts.Masked.extra_formula` 证明实际构造及最优性。

## 复查

```sh
python causal.py --d 16 --b 1 --q 2
python causal.py --d 16 --b 3 --q 3
python causal.py --d 20 --b 2 --q 8
python -m unittest test_causal
```

[测试](test_causal.py)用精确整数核验实际因子，对长度不超过 8 的情形穷举所有切点集合，还检验了多一个顶点的构造。对其他参数程序会报告上下界及实际差距。任意位数比例的一般最小宽度仍待确定。

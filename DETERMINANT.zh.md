# 模运算能补回多少秩？

[English](DETERMINANT.md) · [矩阵定理](TensorCuts/TwoErrors.lean) · [查询下界](TensorCuts/QueryBound.lean)

这里把 [P. Feng 第 4.3 节，第 24 页](https://arxiv.org/pdf/2612.21913#page=24) 的行列式论证写成 Lean 证明。该论证改进了[算术张量几何](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026)定理 2.1。下面给出一般整数缩放和模数的版本，并推到两个相关查询问题。有限下界只依赖 Lean 与 Mathlib，无需引入张量下界定理。

## 矩阵不等式

[保留解码矩阵的实际秩](GAIN.zh.md)还能得到线性界，适用于收益任意小的情况。

设 $X,U$ 为 $N$ 阶实方阵，$S\ge1,M\ge2$ 为整数。要求 $SX$ 为整数矩阵，$U-X$ 的每项均属于 $M\mathbb Z$。若 $0\le a\le1$ 且 $\|I-U\|_F^2\le a^2N$，则

$$
(1-a^2)N\big(\ln M-\ln(1+a)\big)
 \le \operatorname{rank}(X)\big(\ln S+\ln M\big).
$$

取 $S=2^b,M=2^q$，得到 $(1-a^2)N(q-\log_2(1+a))\le(b+q)\operatorname{rank}(X)$。记 $f(a)=(1-a^2)(1-\log_2(1+a))$，则 $f(a)N\le(1+b/q)\operatorname{rank}(X)$。即使 $q=1$，只要 $0\le a<1$ 就有 $f(a)>0$。

1. 记 $s=\operatorname{rank}U$，$r=\operatorname{rank}X$。选取 $U$ 的一组基列构成 $B$，令 $P=B(B^\top B)^{-1}B^\top$。由迹恒等式 $\|I-U\|_F^2=N-s+\|P-U\|_F^2$，得到 $s\ge(1-a^2)N$ 及 $\|U\|_F^2\le(1+a)^2s$。见 [Minor.lean](TensorCuts/Minor.lean)。
2. 选一个非零的 $s$ 阶子式 $D$，将 $SU=SX+SMZ$ 的相应子式按行展开，其中 $Z$ 为整数矩阵。使用超过 $r$ 行 $SX$ 的项必为零。因此 $(SM)^{\max(0,s-r)}\le S^s|D|$。见 [Divisible.lean](TensorCuts/Divisible.lean)。
3. 对子矩阵用 Hadamard 不等式，再对行范数的平方用均值不等式，得到 $|D|\le(1+a)^s$。两边比较并取对数即可。证明覆盖空子式。见 [Volume.lean](TensorCuts/Volume.lean) 和 [TwoErrors.lean](TensorCuts/TwoErrors.lean)。

## 两个查询下界

采用[双库模型](PRECISION.zh.md)。目标是 $1_{i=k}1_{j=l}$，$e_{ij}$ 表示解码表 $U$ 在查询 $(i,j)$ 上对全部 $k,l$ 求和的平方误差。四个指标各取 $d$ 个值，只要求总分数落在网格上。配对 $(i,j)\mid(k,l)$ 的宽度记为 $m$，配对 $(i,l)\mid(j,k)$ 的宽度记为 $v$。

* **权重有上界。** 固定 $i=k$，令 $j,l$ 同时限制在满足 $e_{ij}\le a^2$ 的标签集。此时两库的每个乘积都只贡献至多一秩，目标为单位阵，删去其余输出坐标只会减小或保持误差。任取 $0\le w_{ij}\le C$，舍去非正项并对 $i$ 求和，得到

$$
 f(a)\sum_{ij} w_{ij}(a^2-e_{ij})
 \le dCa^2(m+v)(1+b/q).
$$

令 $w_{ij}=d^2\pi_{ij}$。若损失至多 $1-\eta$，其中 $\eta>0$，取 $a^2=1-\eta/2$ 即得[有利分布下界](INDUCED.zh.md)所需的有限估计。两个查询字段无需独立。

* **带掩码的交叉库。** 令 $m=0$，取二值矩阵 $E$ 和任意与它模 $2^{b+q}$ 同余的整数矩阵 $W$。若 $\sum_{ij} E_{ij}(1-e_{ij})\ge(1-a^2)d^2$，则

$$
 f(a)d^2\le v\operatorname{rank}_{\mathbb R}(W)(1+b/q).
$$

先[筛选查询](SCREEN.zh.md)，然后以 $(i,l)$ 为行、$(k,j)$ 为列。被抑制的查询平方误差恰为 1，目标矩阵仍是单位阵。只要掩码密度有正常数下界，且在支持上平均改进了固定正数，就能取固定的 $a<1$。

两项有限结论分别对应 [QueryBound.lean](TensorCuts/QueryBound.lean) 中的 `TensorCuts.MatrixBound.diffuse` 和 `TensorCuts.MatrixBound.masked_bound`。渐近取极限与分布选择使用书面论证。一般双库均匀查询的圆弧下界仍需另证。

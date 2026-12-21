# 稠密概率表的命中率和余弦界

[English](WEIGHTED.md) · [模型与定价证明](MULTICUT.zh.md) · [非零候选名单](SHORTLIST.zh.md) · [Lean 归约](TensorCuts/WeightedChannels.lean) · [有理数实例](weighted.py)

三个字段各有 $d$ 个标签。若只允许四路切分中的任意三路，各路宽度至多 $d^{1.8+o(1)}$，即使允许每行给所有地址分配概率，**均匀查询后按该行抽样，正确概率至多为 $d^{-0.1+o(1)}$**。这里概率表必须由乘积和在网格上取模后直接给出，精度满足下述条件。若四路都可用，相同指数下的精确检索给出概率 1。

若允许先算分数后做 softmax，给 $-\sum_i(x_i-y_i)^2$ 乘上足够大的温度倒数就能让正确概率趋于 1。这里的资源是乘积通道数，不含地址表存储和计算时间。

[任意读出的平方误差速率](RATE.zh.md)进一步处理一位模数下的正负抵消，覆盖 $q\ge1$。

## 一般界

沿用[多切分检索模型](MULTICUT.zh.md)。目标 $Y$ 是 $N=d^k$ 阶单位阵，原始打分 $X$ 落在 $2^{-b}\mathbb Z$，读出 $U-X\in2^q\mathbb Z$。令 $q\ge1$ 且 $1+b/q=d^{o(1)}$，各路宽度指数上限为 $\rho_s$。定义

$$
\delta=\sup_{\|u_i\|=1}\min_s\left(\left\|\sum_i s_i u_i\right\|-\rho_s\right),\quad
a=\frac{\mathrm{tr}(U)}N,\quad B=\frac{\sum_x U_{xx}^2}N,\quad
V=\frac{\sum_{x\ne y}U_{xy}^2}N .
$$

若 $\delta>0$，$a>0$ 且 $B\le a$，则

$$
\boxed{\quad C^2=\frac{\langle U,Y\rangle^2}{\|U\|_F^2\|Y\|_F^2}
=\frac{a^2}{B+V}\le d^{-\delta+o(1)}.\quad} \tag{1}
$$

对角分数都在 $[0,1]$ 就保证 $B\le a$，不要求非对角分数非负。对于非负且行和为 1 的概率表，$B+V\le1$，因此平均正确概率 $a\le d^{-\delta/2+o(1)}$。若每行最大概率都不超过 $\mu$，还可再乘 $\sqrt\mu$。开头的例子取 $\delta=0.2$。若 $a=0$，正确概率结论直接成立。

[Feng 第 12.10、12.11 节](https://arxiv.org/pdf/2612.21913#page=85)讨论特定的实数两路余弦界。其中自适应奇异向量方法对该例的指数更好，但会改变模网格。[第 14 节](https://arxiv.org/pdf/2612.21913#page=96)处理两配对的模误差，并在整数位增长时用带符号置换平均。下面只用整数系数，保留原始两种精度，还给出随实际余弦变化的通道预算。

## 先把余弦变成固定误差

取三个正整数

$$
c=\lfloor a/B\rfloor,\qquad
r=1+\lfloor1/(2ca)\rfloor,\qquad
K=1+\lfloor4V/B\rfloor .
$$

有 $a^2\le B\le a$，所以 $cB\le a\le2cB$ 且 $ca\le1$。由 $1/2\le rca\le1/2+ca$ 及 $K B\le B+4V$ 得

$$
r a^2\le3B,\qquad rK\le 12(B+V)/a^2=12/C^2.
$$

**先校验。** 取独立均匀的模 $K$ 字段标签散列值，保留查询与地址的散列和相等的项。对角不变。每个非对角项留下的概率恰为 $1/K$。按平方分数加权求和，存在一张散列表使保留表 $W$ 满足 $\|W\|_F^2/N\le B+V/K\le5B/4$。按[名单归约的校验门](SHORTLIST.zh.md)，在任何原切分上都至多用 $K$ 倍通道。

**再作带符号的平移。** 取均匀随机的地址平移 $t$，同时作用于行和列。另给每个字段的每个标签独立一个均匀随机符号，以 $\sigma(x)$ 表示一个地址上各字段符号的乘积。单个副本为

$$
Z_{xy}=\sigma(x)\sigma(y)W_{x+t,y+t}.
$$

平方和及迹都不变。不同地址至少有一个符号只出现一次，故 $\mathbb E Z=aY$。对每个切分，符号乘积可按两侧直接拆开，平移只改各端点的标签。于是 $r$ 份独立副本之和乘以整数 $c$，每路只需放大至多 $rK$ 倍。令 $s=rca$，则

$$
\begin{aligned}
\frac1N\mathbb E\left\|c\sum_{j=1}^r Z_j-Y\right\|_F^2
&\le 1-2s+\tfrac54 r c^2 B+r(r-1)c^2a^2\\
&\le 1-2s+\tfrac54s+\tfrac12s\le\tfrac78 .
\end{aligned}
$$

可固定一组达到这个界的平移和符号。把同样的操作分别施于 $X$ 和 $U$。整个过程只用整数线性组合，两者之差仍逐项被 $2^q$ 整除，打分仍在 $2^{-b}\mathbb Z$ 上。允许任选代表对这条下界很重要，即使合成后不再是概率表，误差下界仍然适用。

若沿某子列 $C^2\ge d^{-\delta+\eta}$，其中 $\eta>0$，每路的新指数至多为 $\rho_s+\delta-\eta+o(1)$。同一组欧氏方向可使每一路严格分离。[算术张量几何的两误差比较与 Feng 的放大](MULTICUT.zh.md)迫使最优相对误差趋于 1，与平方误差至多 $7/8$ 矛盾。有限平均本身不能推出这个排除结论。

## 还有哪些直接推论？

* 若 $q\ge2$，任意读出相对全零改善的平方误差量 $g=1-\|Y-U\|_F^2/N$ 至多为 $d^{-\delta+o(1)}$。只需看 $g=2a-(B+V)>0$ 的情形。将打分与读出同时除以 2，改用 $b+1,q-1$。此时 $B/4\le a/2$，余弦不变，且 $1+(b+1)/(q-1)\le2(1+b/q)$。最后用 $g\le a^2/(B+V)$。这个除法不能直接用于 $q=1$。
* 不取模的实数模型中，任意非零迹可先把 $U=X$ 乘以 $a/B$，使新表满足条件，余弦平方不变。有限归约照常运行，得到同一指数。其价格推理只需普通误差版本。

## 复核范围

```sh
python weighted.py
python -m unittest test_weighted
```

[程序](weighted.py)对有限小表使用有理数，逐次选取不高于平均交叉项的平移，再按最后一个不同字段标签选符号，令非对角交叉项非正。对每行和为 1 的八地址例子，三个小数位、一个整数位，四份平移、六个校验值将 59 个乘积展开成 1,416 个。平方相对误差由 $117/128$ 降至 $9/64$。64 个原始分数逐项复核，所有回绕均保持原模数。[测试](test_weighted.py)还覆盖 288 张双地址的概率表、有符号对角线及极小分数。

[Energy](TensorCuts/Energy.lean)、[Tune](TensorCuts/Tune.lean)、[Orbit](TensorCuts/Orbit.lean)、[WeightedGate](TensorCuts/WeightedGate.lean) 与 [WeightedChannels](TensorCuts/WeightedChannels.lean) 验证上述有限界。最终定理 `cosine_to_lookup` 用实际通道类型，允许任意实数局部因子，同时保留原网格和回绕量。渐近价格比较、推论和程序本身按正文及测试核验。

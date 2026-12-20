# 哪些相关查询仍能保留检索下界？

[English](SCREEN.md) · [反例](INDUCED.zh.md) · [整数证书](screen.py) · [目录](README.zh.md)

有些趋近均匀的查询允许[近线性宽度的精确检索](INDUCED.zh.md)。但把查询限定为**两个二进制字段的内积为奇数**，只要小数位数相对地址位数次线性增长，均匀查询的整个下界区域仍然成立。区分这两个现象的一个办法，是看在**寄存器保留的位数上**，筛出被观察行的矩阵可以做到多低的秩。

本文给出向均匀查询的有限归约、奇偶筛选的精确成本，以及只用交叉库时的宽度和精度分界。最后的最优指数针对一类掩码。实现一种筛选操作所需的成本，不一定等于检索本身的最小成本。

## 有限归约

在[双库模型](PRECISION.zh.md)下，设 $E$ 为密度 $p>0$ 的 $d\times d$ 二值查询掩码。$L_E(U)$ 表示在所有取 1 的位置上平均行平方误差，每行检查**全部** $d^2$ 个候选。记 $\mathcal E(m,v;b,q)$ 为均匀查询时相对 Frobenius 误差的下确界。定义

$$
R_h(E)=\min\{\operatorname{rank}_{\mathbb R} W: W\in\mathbb Z^{d\times d},\quad W\equiv E\pmod{2^h}\}.
$$

取任意整数 $1\le q'\le q$，令 $h=b+q'$，则有

$$
p(1-L_E(U))\le 1-\mathcal E(m,v R_h(E);b,q')^2.
$$

**证明。** 选取达到最小秩的整数代表 $W$。回绕前的表 $X$ 乘 $W_{ij}$，读出的 $U$ 乘 $E_{ij}$。第一路把 $W$ 吸收到 $(i,j)$ 处的因子中。第二路展开 $W_{ij}=\sum_{t=1}^{R_h}a_t(i)b_t(j)$，分别将 $a_t(i)$ 和 $b_t(j)$ 乘到 $(i,l)$ 和 $(j,k)$ 的因子上。两路由此付出不同的宽度成本。

新表仍然落在原网格。新的解码合法，因为

$$
E_{ij} U_{ijkl}- W_{ij} X_{ijkl}
=E_{ij}(U_{ijkl}-X_{ijkl})+(E_{ij}-W_{ij})X_{ijkl}
$$

是 $2^{q'}$ 的整数倍。第二项额外的 $b$ 位整除性抵消了网格分母。这里仅要求最后的和落在网格上。新的均匀行平方损失为 $1-p+p L_E(U)$，结论得证。见 [Screen.lean](TensorCuts/Screen.lean)。对多个掩码各自均匀采样再取混合，只要**同一张**原表用于所有分量，就可以逐个使用该估计再求平均。

## 二进制内积为奇数

取 $d=2^n$，把标签视作 $[n]$ 的子集，令 $E_{xy}=[|x\cap y|\text{ 为奇数}]$。对每个正整数 $h$，

$$
R_h(E)=\sum_{s=1}^{\min(n,h)}\binom ns.
$$

令 $Z_{xS}=[S\subseteq x]$。由 $1-2E_{xy}=(-1)^{|x\cap y|}$ 和二项式定理得到

$$
E_{xy}=\sum_{\varnothing\ne S\subseteq[n]}(-2)^{|S|-1}Z_{xS}Z_{yS}.
$$

只保留 $1\le |S|\le h$，其余系数均被 $2^h$ 整除，上界得证。

反过来，把任一整数代表限制到上述所有非空小子集对应的主子矩阵。在这些子集上按大小排序，$Z$ 是方阵且为对角全 1 的三角阵。限制后的代表为

$$
Z\operatorname{diag}((-2)^{|S|-1})Z^{\mathsf T}+2^h N,\quad N\text{ 为整数矩阵}.
$$

左乘整数矩阵 $Z^{-1}$，再把第 $S$ 行除以 $(-2)^{|S|-1}$。所得整数矩阵模二等于 $Z^{\mathsf T}$，行列式为奇数。因此该子式永远非零。[Parity.lean](TensorCuts/Parity.lean) 证明了完整公式，包括在所有整数代表中按**实数秩**取最小值。

### 双库推论

每个非零的第一标签有 $d/2$ 个伙伴，因此 $p=(d-1)/(2d)$。这种分布不属于 [Feng 命题 18.1](https://arxiv.org/pdf/2612.21913#page=120) 中的混合类。事实上，若矩形 $A\times B$ 包含在支持中，且 $B$ 在二元域上张成 $t$ 维空间，固定一个 $a_0\in A$ 后，各个 $a-a_0$ 都与该空间正交。故 $|A|\le 2^{n-t}$、$|B|\le2^t$。这样的矩形无法支持两个最大边缘概率都为 $O(1/d)$ 的乘积分布。因为掩码外概率为零，混合中几乎每个分量都必须满足这个支持限制。

即使寄存器更宽也可以取 $q'=1$。若 $b=o(n)$，二项式和的上界给出 $R_{b+1}=2^{o(n)}$，其中 $h\le n/2$ 时总和至多为 $(en/h)^h$。又有 $1+b=2^{o(n)}$。因此若 $m\le d^{\rho+o(1)},v\le d^{\sigma+o(1)}$ 且 $\rho^2+\sigma^2<4$，则由上述归约和 [Feng 推论 14.4](https://arxiv.org/pdf/2612.21913#page=103) 可知最优损失趋于 1。此处依赖该预印本的均匀下界及其引用的[算术张量几何](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026)结果，未在此重证。更一般地，只要密度有正常数下界，$R_{b+q'}\le d^{\tau+o(1)}$，且 $\rho^2+(\sigma+\tau)^2<4$、$1+b/q'=d^{o(1)}$，同样成立。

## 只用交叉库时的精确分界

令 $m=0$，固定 $0\le\tau\le1$ 和一个严格介于 0、1 之间的密度下限。在符合 $R_{b+q}(E)\le d^{\tau+o(1)}$ 的掩码中允许选择最有利者。若宽度上限 $v=\lfloor d^a\rfloor$、$a\ge0$，则取得固定幅度改进所需的 $1+b/q$ 的最小指数为

$$
\gamma_*=\max(0,2-\tau-a).
$$

**必要性。** 用 $q'=q$ 做筛选，回绕前的矩阵在 $(i,l)\mid(j,k)$ 方向上秩至多为 $v R_{b+q}$。重排列后，目标是 $d^2$ 阶单位阵。由密度条件，支持上的固定改进会变成均匀查询的固定改进。[单矩阵行列式界](https://arxiv.org/pdf/2612.21913#page=24)给出 $v R_{b+q}(1+b/q)=\Omega(d^2)$。

**充分性。** 把每个标签拆成大小为 $D=2^{\lfloor\tau n\rfloor}$ 的前缀和大小为 $s=d/D$ 的后缀。$\tau>0$ 时在前缀上使用[正则诱导匹配构造](INDUCED.zh.md)，掩码忽略后缀。其密度趋于 1，且只有至多 $D$ 种不同的行，普通秩至多为 $D$。任何精度下的整数代表最小秩也不超过该值。$\tau=0$ 时前缀只有一个取值，保留它对应的唯一边。

每种前缀颜色和每对后缀 $(u,w)$ 使用一个交叉乘积。第一个因子在 $(i,l)$ 上查前缀颜色与后缀 $(u,w)$，第二个因子在 $(k,j)$ 上按同样顺序查同一颜色和同一后缀对。这要求 $i,k$ 的后缀相同，$j,l$ 的后缀相同。整张表仍为二值，且在掩码内精确。乘积数至多为 $D^{1+o(1)}s^2=d^{2-\tau+o(1)}$。[按目标宽度分组压缩](PRECISION.zh.md)，即得到所述精度指数和趋零的误差。固定 $q=1$ 也成立。

## 复核具体掩码

[局部 Smith 标准形算法](https://www-ljk.imag.fr/membres/Jean-Guillaume.Dumas/Publications/Valence_ISSAC2000.pdf)统计模 $2^h$ 非零的不变因子。[screen.py](screen.py) 还为 $R_h$ 输出可独立复查的上下界证书。

```sh
python screen.py --parity 6 --bits 2 --save parity-proof.json
python screen.py --parity 6 --bits 2 --check parity-proof.json
python screen.py --shell --bits 2
python -m unittest -v test_screen
```

`--save` 需要新文件路径。其他整数方阵可用 `--matrix` 传入逐行排列的 JSON 数组。$n=6$ 时，精度从一到六位的奇偶筛选成本分别为 $6,21,41,56,62,63$。六位[距离带掩码](INDUCED.zh.md)在一位时已经需要 64。

对声称的成本 $r$，检查器读入 $d\times r$ 的 $L,Q$、$r\times d$ 的 $R,P$ 和非零对角系数 $w_i$。检查

$$
LR\equiv E,\qquad PEQ\equiv\operatorname{diag}(w),\qquad
2w_i\mid 2^h,
$$

其中两处同余均模 $2^h$。整数乘积 $LR$ 给出秩至多 $r$ 的代表。对任一代表 $W$，将 $PWQ$ 的第 $i$ 行除以 $w_i$，得到的整数矩阵模二是单位阵。因此 $PWQ$ 满秩。[LiftCert.lean](TensorCuts/LiftCert.lean) 证明上下两个方向。

求解时，选取能被 2 整除的次数最少的非零余数为主元。把该行乘以奇数部分的逆，再用减法消去所在行列的其他项。主元整除其余所有元素。记录可逆的行列变换和逆变换。取变换矩阵的前 $r$ 行和前 $r$ 列得到 $P,Q$，在非零对角部分上做逆变换得到 $L,R$。这说明证书总是存在。检查器无需信任选主元的过程。

求解算法、渐近估计和分布推论采用书面论证并附有限精确检验。Lean 核验范围为有限筛选恒等式、奇偶掩码公式、证书蕴含的上下界及[交叉库的有限下界](DETERMINANT.zh.md)。[测试](test_screen.py)还独立枚举相邻精度下的有限像集。每增加一位，每个有效的循环像因子大小翻倍，因此相邻像集大小的比值为 $2^{R_h}$。

# TensorCuts

[English](README.md) · [寄存器推导](PROOF.md) · [共享信号](COORDINATION.zh.md) · [Lean 公理检查](Audit.lean)

这里研究多个输出共用有限信息时的能力上限。各篇列出精确模型和只用标准库的 Python 示例，已形式化的结果附有 Lean 证明。

## 同一乘法的两个秩最多能差多少？

[每个指数和维数的精确答案](FIXED.zh.md)给出对任意域都成立的整数公式。当 $n=2$ 且 $\dim V^2=10{,}000$ 时，最大作用秩为 **273,106**。这个公式还给出固定最高次时水平代数 Hilbert 函数一次分量和倒数第二项的全部可能组合。[求极值和取等参数](fixed_extremum.py) · [测试](test_fixed_extremum.py)

[第一次失效恰在七维](EXTREMAL.zh.md)。给定 $h=\dim V^n$，允许 $n$ 变化时，$s=\dim(V/\operatorname{Ann}_V V^n)$ 的最大值在 $h\le6$ 时为 $h$，此后为 $2+\lfloor h^2/8\rfloor$。文中确定了首次取等的指数和取等张量的结构，并求出固定嵌入维数时水平代数 Hilbert 函数倒数第二项的最小值。[整数复核](test_extremal.py)

[任意域上的混合乘积](MIXED.zh.md)确定了 [Bergman 第 23 问](https://math.berkeley.edu/~gbergman/papers/Eggert.pdf#page=16)中不等式最大偏差的主项。对每个固定的 $n\ge2$，给定 $h=\dim V^n$，最大的 $\dim(V/\operatorname{Ann}_V V^n)$ 按 $h^{2-1/n}$ 增长，主项系数有显式公式。$n=2$ 时系数为 $2/(3\sqrt6)$。[复算有限界](mixed_power.py)

[子空间的中间次幂](LAYERS.zh.md)给出另一种条件下的结论。对任意域的结合代数，如果 $U$ 的每个非零元素的 $k$ 次幂均非零，则 $1\le j<k$ 时均有 $\dim U^j\ge\dim U$。两种矩阵展开的联合限制还给出了实平方和构造中独立分层存储的精确下界。两篇均为书面证明。

## 两个实平方和的乘积要多少项？

[分次代数构造](LIFT.zh.md)使节省幅度**超过任意固定对数幂**。对所有 $n\ge32$，两个各含 $n$ 项的实平方和相乘，至多用 $4n^2\,2^{-\sqrt{(\log_2 n)/2}}$ 个双线性形式的平方，系数只取 $0,1,-1$。固定小于 2 的指数仍待解决。[Lean 一般定理](TensorCuts/RealLift.lean) · [逐项计算](real_lift.py)

[实数域一般上界](TOWER.zh.md)只需 $O(n^2(\log\log n)^2/(\log n)^2)$ 个实双线性形式的平方。相对 Hurwitz–Radon 经典分块，上界之比趋于零。构造允许不可交换的对合，并给出实数奇偶表示推论。[Lean 构造](TensorCuts/RealTower.lean) · [Lean 对所有 $n\ge32$ 的证明](TensorCuts/RealBound.lean) · [复算单项](real_tower.py)

[实双线性恒等式](SQUARES.zh.md)把两个 1024 项实平方和的乘积写成 32768 个平方。每个形式含 32 个带符号单项式。在文中指定的可交换二元平移和特征标符号构造内，输入更大也不能超过 32。[Lean 恒等式](TensorCuts/RealSquares.lean) · [生成公式](real_squares.py) · [上限核验](commuting_limit.py)

## 奇偶表示的维数能有多小？

[Hrubeš 在 CCC 2024 的第 1 问](https://drops.dagstuhl.de/storage/00lipics/lipics-vol300-ccc2024/LIPIcs.CCC.2024.12/LIPIcs.CCC.2024.12.pdf#page=9)询问复数域上能否达到指数 $1/2$。在欧氏价格定理成立的前提下，[长方形双切分归约](PARITYBOUND.zh.md)给出至少 $(\sqrt5-1)/2\approx 0.618034$ 的下界。非对称矩阵也适用。另用算术张量几何给出误差界。[Lean 归约](TensorCuts/ParityBound.lean) · [检验](test_parity_bound.py)

## 三字段检索少一路配对，要付出多少代价？

查询和候选地址各有三个字段，字母表大小为 $d=2^n$。每个乘积的两侧从每对字段中各看一个，共有四种切分。[少掉任意一种](MULTICUT.zh.md)时，精确检索的临界共同宽度指数从 $\sqrt3$ 升到 2。总宽度同为 $\lfloor d^{9/5}\rfloor$ 时，四路对充分大的 $d$ 能用整数精确检索，三路受到下列限制。

| 衡量方式 | 任意三路的上界 | 四路精确表 | 可复核证据 |
|---|---:|---:|---|
| [相对全零减少的平方误差](RATE.zh.md) | $d^{-0.2+o(1)}$ | 1 | [一位 Lean](TensorCuts/OneBit.lean) · [多位 Lean](TensorCuts/WideGain.lean) · [有限界](finite_rate.py) |
| [直接输出概率，按行抽样的正确率](WEIGHTED.zh.md) | $d^{-0.1+o(1)}$ | 1 | [Lean](TensorCuts/WeightedChannels.lean) · [核验程序](weighted.py) |
| [非零候选名单的命中率](SHORTLIST.zh.md) | $d^{-0.05+o(1)}$ | 1 | [Lean](TensorCuts/ListChannels.lean) · [实际因子](shortlist.py) |

前两行要求 $1+b/q=d^{o(1)}$，其中 $b$ 为小数位，$q\ge1$ 为整数位。第三行要求 $b+q=d^{o(1)}$，平均错误候选至多 $d^{0.1+o(1)}$。名单直接由模分数的非零支撑决定。额外 softmax 或 top-k 会改变模型。各篇说明[外部定理及最强对照](MULTICUT.zh.md)。Lean 覆盖有限归约，渐近推断仍依赖上述谱定理。

在相同的四种切分、[总宽度同为 $d^2$](PROFILES.zh.md) 时，两种分配分别可精确检索和在 $b/q$ 有界时最优相对误差趋于 1。所有指数均至少为 1 时，指数平方和的精确分界为 12。[独立预算判据](COUPLED.zh.md)允许低于 1，只要两路指数相等就有精确分界。四路完全不同时，[程序](coupled.py)会分别报告构造、几何排除或两种方法都失效的证据。

只做矩阵秩检查会漏掉什么？三路每路仅宽 $d$ 时，[同一组参数](RANKTESTS.zh.md)就能通过原始分数的全部坐标子矩阵秩测试。

**第二路指数可低于 1.700。** [八叶构造](EIGHT.zh.md)只用三路，指数分别为 $2.6,1.696307,1.4$，对所有充分大的整数字母表都能在向下取整的预算内精确检索。[原七叶构造](RECROSS.zh.md)的第二路为 $1.705$，两阶段需要至少 $\sqrt{2.92}\approx1.708801$。以两线整数移位交叉定理为前提，[Lean 证明](TensorCuts/Eight.lean)覆盖新线路、整数因子和取整。八个掩码的阈值只适用于本文构造。

```sh
python recross.py
python eight.py
python gain_rate.py
python finite_rate.py
python coupled.py
```

## 精确检索能否省下第一个乘积？

[长度 1 至 32 的精确最小宽度](PATHS.zh.md)覆盖所有正整数比 $q/b$。用切点下界和 2,008 条补充路径即可[独立核验全部 528 组](verify_paths.py)。

[因果掩码的精确最小宽度](CAUSAL.zh.md)覆盖 $q\le b$ 与 $q=2b$ 时的所有长度。[偶数倍位宽的推广](STAGGERED.zh.md)还给出 $q=4b$ 时全部长度的精确值。长度 16 的 136 条查询在这三种情形下分别恰需 72、104、123 个乘积。[Lean 证明](TensorCuts/Causal.lean) · [核验构造](causal.py)

只用交叉库，长度 $d$ 的因果掩码能省下至少一个乘积，**当且仅当** $b(d-1)\ge q$。任意矩形掩码都有[完整判据](FIRST.zh.md)。[Lean 证明](TensorCuts/Nested.lean) · [构造实际因子](first_saving.py)

```sh
python first_saving.py
```

## 查询接近均匀，检索下界还成立吗？

当联合概率至多为 $C/d^2$ 时，相对零输出的收益至多为 $3C(1+b/q)(m/t+vt)/d$，对**任意** $1\le t\le d$ 成立。[线性收益界与更精确的常数](GAIN.zh.md) · [Lean 证明](TensorCuts/BlockGain.lean) · [计算下界](gain.py)

[用 Lean 验证的有限秩下界](DETERMINANT.zh.md)给出了寄存器精度、模数与检索所需乘积数之间的关系，适用于查询权重有界或带低秩掩码的情形。

**只限制每条查询的最大概率不够。** 两个边缘均匀、最大查询概率为 $(1+o(1))/d^2$ 时，单个交叉库用 $d^{1+o(1)}$ 个乘积就能在支持内全部答对。即使每条查询都可能出现，也能让损失趋零。这给出 [Feng 第 20.1 节](https://arxiv.org/pdf/2612.21913#page=133) 的逐点概率问题的否定答案。[反例与有利分布下的精度分界](INDUCED.zh.md) · [正则构造的 Lean 证明](TensorCuts/Torus.lean) · [有限测试](test_induced.py)

```sh
python induced.py
python fold_induced.py --sparse
```

若只保留两个二进制字段内积为奇数的查询，在小数位数相对地址位数次线性增长时，可由文中引用的均匀定理推出整个下界区域仍成立。对单个交叉库，掩码整数代表最小秩上限为 $d^{\tau+o(1)}$、宽度为 $d^a$ 时，选择有利掩码所需的精度指数恰为 $\max(0,2-\tau-a)$。[归约和分界](SCREEN.zh.md) · [奇偶公式的 Lean 证明](TensorCuts/Parity.lean) · [证书核验](TensorCuts/LiftCert.lean)

```sh
python screen.py --parity 6 --bits 2
python screen.py --shell --bits 2
```

## 双库模检索需要多少精度？

$q=2$、两路宽度均为 $\lfloor d^{6/5}\rfloor$ 时，**精度指数 $\sqrt2-6/5\approx0.214214$ 已经足够**，低于 [Feng 第 20.1 节](https://arxiv.org/pdf/2612.21913#page=133) 列出的 $0.8$。最差一条查询的绝对误差之和也趋零。最小指数仍待确定。[证明与不等宽推广](PRECISION.zh.md) · [有限变换的 Lean 证明](TensorCuts/Banks.lean) · [有限精确检验](test_fold.py)

**若总和与任意一路都落在网格上，以上指数恰好最优。** 即使实数精度无限，只限制各路取模前绝对值，临界指数也相同。各路独立选绝对值或公分母计量位数，[两路的精确分界](BANKBITS.zh.md)为 $(\rho_1+\gamma_1)^2+(\rho_2+\gamma_2)^2=4$。[下界归约的 Lean 证明](TensorCuts/BitBudget.lean) · [构造的 Lean 证明](TensorCuts/MixedPacking.lean)

**若只有总和受网格约束**，想在更低指数下保持固定改善，至少一种切分中必须有大量互不同行、互不同列的[异常表项](DESCENT.zh.md)。奇数分母因子不限大小，另有整数关系证书检验无理数抵消。[Lean 归约](TensorCuts/Descent.lean) · [复算](descent.py)

```sh
python fold.py
python bankbits.py
python descent.py
```

## 从 softmax 输出检索高位

**四个字节能装下八个四位数，写入时用什么算术有影响吗？** 固定二进制位置编码，输入八个独立均匀字节，缓存为四个字节寄存器。若每次写入都是整系数多项式对 256 取余，均匀随机询问一个位置的高四位，正确率最高为 **17/32**。先右移再打包则能全部答对。解码器可以是任意函数。

```sh
python retrieval.py
```

[模型与完整证明](RETRIEVAL.zh.md) · [从 softmax 到 17/32 的 Lean 证明](TensorCuts/Attention.lean) · [所需额外信息](TensorCuts/Side.lean)

### 无损装下所有高位要几次右移？

只计单字右移，掩码、左移及保持低位相等的操作都免费。上例中**至少四次，四次就够**。只用三次时，均匀输入整张表全对的概率至多 1/16。[一般公式与证书](ROUTING.zh.md) · [任意非线性程序的 Lean 最优性证明](TensorCuts/Greedy.lean) · [联合预算的 Lean 证明](TensorCuts/ShiftBudget.lean)

```sh
python routing.py nibbles.json --values 6 30 47 50 64 99 170 255
```

## 流式补全缺失位

保留所有已知位，不另加随机数，输出能有多均匀？缺失率一半、已知比特独立公平时，立即输出的最小总变差为 **1/4**，允许前视一位就降至 **$2^{-n-1}$**。[证明与读取图](ERASURES.zh.md) · [凸代价最优性](TensorCuts/ConvexLoad.lean) · [精确距离的 Lean 证明](TensorCuts/Variation.lean)

```sh
python erasures.py --enumerate "0*1**01*"
```

## 共享信号与多方同步

**既要保持每个动作的出现频率，又希望几个决策者同步，能做到多好？** 三人、动作权重 4、3、2、1、两种共享信号时，总同步率最高为 50%。换一种分组能让最稀有动作的条件同步率从 1/36 增至 1/25，总同步率则降至 40%。

```sh
python coordination.py 4 3 2 1 --signals 2 --agents 3
```

即便各人可以采用不同的条件策略，[最低相对提升的最优化](TensorCuts/Signals.lean)也精确等价于相同机器上的负载调度。[完整推导与验证范围](COORDINATION.zh.md)还给出总同步率上限和所有三人及以上最优策略的形状。

### 哪些信号允许哪些动作？

两套系统的动作频率和各自可选数都相同。三人、两步时，最优最低同步提升倍数分别为 10,000 和 5,625。[任意长度的精确公式](MASKS.zh.md) · [各人动作掩码的 Lean 证明](TensorCuts/Masks.lean) · [多项式证书](TensorCuts/MassTable.lean)

```sh
python masked_cycle.py --extra 6 --layout cross --word 2 7
python masked_cycle.py --extra 6 --layout split --word 2 7
```

### 多走几步能消除损失吗？

归一化峰值的超额要么指数趋零，要么每个长度都高于同一个正常数。两套系统的**单步最优分数分配完全相同**，128 步后的峰值超额却分别至多 0.001237% 和恰好 1/3。[二分定理与有限上界](POWERS.zh.md) · [Lean 分数运输](TensorCuts/Transport.lean) · [Lean 前后缀估计](TensorCuts/Reserve.lean)

```sh
python powers.py forced.json --length 128
python powers.py locked.json --length 128
```

只改一条边的去向，连前两步的最优峰值都可以相同。从第三步起，一套系统的超额为 $13^{-n}$，另一套恒为 $1/13$。[每个长度的精确解](SHORTCUT.zh.md) · [Lean 递归编码](TensorCuts/Binary.lean) · [Lean 单向边障碍](TensorCuts/Obstruction.lean)

```sh
python shortcut.py uvb
python shortcut.py uvb --slow
```

### 从单步图直接判定长期损失

超额会趋零吗？[有限判据](DECISION.zh.md)结合了整除条件、连通分量大小和部分标签能否同处。下面两例可行份数的最大公约数都为 3。六个辅助字母成环时足够，两个全连接的辅助字母则使每个长度的损失至少为 1/165。[整数证书](replication.py) · [Lean 整除证明](TensorCuts/Period.lean) · [匹配估计](TensorCuts/Leak.lean)

```sh
python catalyst.py --family 3 --helpers 6 --mode cycle
python catalyst.py --family 3 --helpers 2
```

### 固定公共随机比特

若共享信号必须**等概率**，整除限制会改变答案。五个等概率动作、三个人、三位公平公共比特时，最差动作的条件同步率最优为 563/800。[闭式解及一般阈值判据](UNIFORM.zh.md) · [Lean 上界](TensorCuts/Uniform.lean)

```sh
python uniform_signal.py --labels 5 --signals 8 --agents 3 --rows
```

### 一次协调多轮动作

[跨轮调度与回路判据](BLOCKS.zh.md)适用于有限状态模型下相互依赖的动作，也适用于不等概率的独立选择。抽样保持每人整条路径的分布。64 步示例用 65 种权重和 66 个连续信号区间表示 $2^{64}$ 条路径的调度。

```sh
python blocks.py --iid 3 2 --length 64 --signals 157877403574267
python blocks.py --source equal-cycles.json --length 40 --signals 879609302220
```

[调度上界](TensorCuts/Balance.lean)和[乘积分布保证](TensorCuts/Product.lean)已用 Lean 证明。回路判据和压缩算法有书面证明与可运行的测试。

## 量化输入的重建

**整数寄存器的总位数够用，为什么还会丢信息？** 当输入按不同步长取值时，寄存器可能有好几位始终不变。这个工具能找出这样的输入集合，证明某些寄存器布局无论配什么解码器都达不到目标。

例如，两个输入 x、y 都是 0 到 3 的整数。一个寄存器保存 y 除以 2 的余数，另一个保存 2x+y 除以 8 的余数。乍看能存 16 种状态。只让 y 取偶数，第一格就只能是 0，第二格也只能取偶数，8 组输入只剩 4 种状态。把第一格加宽一位，直接存下 y，就能由第二格减去 y 的模 8 余数恢复 2x。[不可能性和修复构造都用 Lean 证明](TensorCuts/Repair.lean)。

### 检查自己的设计

使用 Python 3.10 或更新版本，无需第三方库。

```sh
python check.py alias.json
python -m unittest -v
```

按 [alias.json](alias.json) 填入输入位宽 `inputs`、寄存器位宽 `registers` 和整数系数矩阵 `taps`。每一行对应一个寄存器。输入从 0 开始，乘加结果按寄存器位宽回绕。若省略 `scales` 与 `error` 两项，默认要求精确恢复输入。指定两项时，第 i 个输出必须在模 $D_i 2^{b_i}$ 下等于 $D_i x_i + \sum_j E_{ij} x_j$，其中 $b_i$ 为输入位宽，$D_i$ 为正整数缩放系数，$E$ 为给定的有符号整数残差矩阵。示例要求在模 16 下恢复 $(4x+y,4y+2x)$。

示例应报告缺 1 位。步长指数为 `[0, 1]`，对应 x 取全部值、y 只取偶数。剩下的两个寄存器最多分别提供 0 位、2 位信息，输出按第 0 行、第 1 行的顺序可区分输入。

- `impossible` 表示找到反证，换解码器也无法补回缺失的信息。
- `inconclusive` 表示未能判定。检查器只对一个位数缺口最大的输入集合核对残差。其他集合仍可能给出反证，不同寄存器间的重复信息也可能漏检。

适用范围是整型乘加后回绕，以及仅依赖寄存器的任意解码器。饱和截断、浮点舍入、动态路由或额外可见的输入需要另作分析。

## 复验证明

安装 Elan 后，在仓库根目录运行

```sh
lake exe cache get
lake build TensorCuts
lake env lean Audit.lean
```

Lean 文件证明了双误差条件下的输入区分、任意步长与进制下的容量不等式、一般反例族和具体修复。Python 搜索算法另有[书面推导](PROOF.md)和小规模穷举对照。灵感来自[算术张量几何原文](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026)对普通误差和整除误差的分别控制。这里的有限计数证明可以独立阅读。

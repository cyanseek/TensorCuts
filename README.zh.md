# TensorCuts

[English](README.md) · [数学推导](PROOF.md) · [Lean 公理检查](Audit.lean)

**整数寄存器的总位数够用，为什么还会丢信息？** 当输入按不同步长取值时，寄存器可能有好几位始终不变。这个工具能找出这样的输入集合，证明某些寄存器布局无论配什么解码器都达不到目标。

例如，两个输入 x、y 都是 0 到 3 的整数。一个寄存器保存 y 除以 2 的余数，另一个保存 2x+y 除以 8 的余数。乍看能存 16 种状态。只让 y 取偶数，第一格就只能是 0，第二格也只能取偶数，8 组输入只剩 4 种状态。把第一格加宽一位，直接存下 y，就能由第二格减去 y 的模 8 余数恢复 2x。[不可能性和修复构造都用 Lean 证明](TensorCuts/Repair.lean)。

## 检查自己的设计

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

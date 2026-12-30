# TwoPoint 的 Lean 证明导读（12 月 26 日版）

> 本文保留 12 月 26 日版的定理编号。12 月 30 日版请读[修订稿证明导读](REVISION.zh-CN.md)或打开[新版总定理](TwoPoint/UniformStatements.lean)。[离线索引](ProofGuide.html)同时收录两个版本。

对应 Yi Han 的 *Repeated singular values of a random symmetric matrix and decoupled singular value estimates*，2026 年 12 月 26 日修订版。

[离线证明索引](ProofGuide.html) · [引理 2.1 和 4.1 的替代证明](ProofRoutes.zh-CN.md) · [第 1 节的六项结果](TwoPoint/MainTheorems.lean) · [全谱短证明](TwoPoint/DirectSimplicity.lean) · [分节对照](STATUS.md) · [编译与公理审计](VERIFICATION.txt) · [内核回放](KERNEL_REPLAY.txt)

## 从哪条证明开始读

要核对单重性，先打开 [DirectSimplicity.lean](TwoPoint/DirectSimplicity.lean)，看 `TwoPoint.Paper.direct_simple`。要核对体区的两点乘积界，从 [MainTheorems.lean](TwoPoint/MainTheorems.lean) 的 `TwoPoint.Paper.theorem12` 开始。两条证明都需要定理 3.1。它们对局部谱信息的要求不同。

| 入口 | 定理 3.1 | 引理 4.1 | 六轮指数改进 |
| --- | --- | --- | --- |
| 全谱间隙和单重性的短证明 `direct_gap`、`direct_simple` | 用到 | 未引用 | 未引用 |
| 体区两点估计 `theorem12` | 用到 | 用到 | 用到 |
| 全部结果的汇总证明 `statements` | 用到 | 用到 | 用到 |
| 第 4 节局部计数 `lemma41` | 未引用 | 本身 | 未引用 |

表中记录的是这套 Lean 证明实际引用的结论。不同的数学证明可能需要不同条件。[Audit.lean](Audit.lean) 末尾会遍历两条短证明的证明项，检查它们对引理 2.1、定理 3.1 的引用，并检查没有引用引理 4.1、复数误差估计、汇总证明或六轮迭代。

### 全谱短证明

这条推导沿用论文第 8 节的分解。可以依次阅读 [BoundedEqual](TwoPoint/BoundedEqual.lean)、[Reduction](TwoPoint/Reduction.lean)、[Full](TwoPoint/Full.lean) 和 [Powers](TwoPoint/Powers.lean)。

1. 用矩阵范数尾界限制谱的范围。对同号特征值直接用引理 8.1。
2. 在异号情形取 $u=\max(\varepsilon,e^{-bn})$，以 $v/\sqrt n$ 为原点附近窗口。命题 6.1 在零处给出主项 $C n^{4/3}v^{8/15}$。
3. 对窗口外的异号对取网并应用命题 6.2，主项为 $C n^{18/5}v^{-2}u^{1/15}$。
4. 令 $v^{8/15}=v^{-2}u^{1/15}$，得到 $v=u^{1/38}$。两个主项里的 $u$ 次数均为 $4/285$。把指数截断的代价并入余项就得到式 (1.7)。取 $\varepsilon=0$ 得到重奇异值的概率上界。

这解释了为什么起始估计就能给出单重性。体区两点估计需要对两个半径分别线性，证明还要控制局部计数和随机宽度。

### 体区两点估计

[删除一行一列](TwoPoint/CommonDeletion.lean) 后，两处移位约束同一个随机列。[算术正则性](TwoPoint/ArithmeticProof.lean) 同时控制一维和二维解空间，进而给出 [加权估计](TwoPoint/WeightedTests.lean)。[体区选边](TwoPoint/Cancellation.lean) 和 [局部计数](TwoPoint/LocalCounts.lean) 保证有足够多的有效方向。[条件估计](TwoPoint/BulkCharges.lean) 经 [分格求和](TwoPoint/Averaging.lean) 和 [六轮迭代](TwoPoint/Iteration.lean) 改进指数。对两个半径的乘积，起始指数为 $1/2$，每轮更新为 $\min(1,9\alpha/8)$。

## 第 1 节的精确入口

以下名称均位于 `TwoPoint.Paper`。定义 $g=\min(1,\sqrt n|a-b|)$。表中给出主项，概率界还包含统一的 $C e^{-cn}$ 余项。常数先于维数、共同分布、中心和半径选取。

| 论文 | Lean 名称 | 结论或主项 |
| --- | --- | --- |
| 命题 1.1 | `proposition11`、`proposition11_bounded` | $Ct$、$Cn^{38}t$ |
| 定理 1.2 | `theorem12` | $Cg^{-36}tu$ |
| 推论 1.3 | `corollary13`、`separated_pair` | $Ctu$，后者直接假设间距至少 $\Delta/\sqrt n$ |
| 定理 1.4 | `theorem14` | $C(n/g)^{74}tu$ |
| 推论 1.5 | `corollary15`、`direct_gap`、`direct_simple` | 体区 $C\varepsilon$，全谱 $Cn^{18/5}\varepsilon^{4/285}$，重值概率只剩指数余项 |
| 推论 1.6 | `corollary16` | $C\varepsilon$，对平移参数 $D$ 一致 |

[Consequences.lean](TwoPoint/Consequences.lean) 给出区间命中、拉伸指数余项、移动下端点和中观分离版本。[Intermediate.lean](TwoPoint/Intermediate.lean) 给出引理 2.1、定理 3.1、引理 3.2、命题 6.1、命题 6.2 和引理 8.1 的独立入口。

## 假设和归一化

- [EntryLaw 与 Sample](TwoPoint/Model.lean) 将式 (1.1) 写成均值零、二阶矩一，以及对每个实数 $p\geq 1$ 都有 $\lVert\xi\rVert_p\leq B\sqrt p$。正整数维数包含 $n=1$。
- 样本空间给每个有序下标对一个独立坐标，矩阵只读取上三角。下三角由对称性确定。[Transfer](TwoPoint/Transfer.lean) 证明可将概率换到任意满足同一独立同分布条件的上三角样本。[Bernoulli](TwoPoint/Bernoulli.lean) 给出 $B=1$ 的独立公平正负号例子。
- 中间计算把特征值、移位和仿射偏移乘以 $\sqrt n$，间隙阈值相应写成 $\varepsilon/n$。[Original](TwoPoint/Original.lean) 把量纲恢复到论文的 $\varepsilon n^{-3/2}$。
- [LeastShift](TwoPoint/LeastShift.lean) 证明移位算子的最小奇异值等于到实谱的距离。下标从 0 开始，所以最后一项是 $n-1$。[Singular](TwoPoint/Singular.lean) 用置换匹配带重数的两个列表。
- [GapMinimum](TwoPoint/GapMinimum.lean) 用 `WithTop ℝ` 表示空集的最小值 $+\infty$。对区间，最小间隙为零等价于出现重复奇异值。
- [SpectralBorel](TwoPoint/SpectralBorel.lean) 证明主要事件可测。辅助并集上界允许使用外概率，从而无须对每个特征向量的选取证明可测性。

## 和论文证明的关系

工程覆盖第 1 至 13 节的主证明链。带前提的中间引理保留了各自使用的局部条件。最终结果通过 [ArithmeticProof](TwoPoint/ArithmeticProof.lean) 将其逐一落实，`ArithmeticInput` 也有证明。没有把定理 3.1、引理 4.1 或其他论文结论声明为公理。

| 位置 | 这里采用的推导 |
| --- | --- |
| 引理 2.1 | 从引理 10.2 选一小块中等大小的系数。条件化后保留至少 $15n/16$ 个独立行检验，用来控制至多 $7n/8$ 个坐标上的网。 |
| 引理 4.1 | 用二次方程残差直接控制虚部，在两个高度上得到计数。另见 [式 (4.2)](TwoPoint/LocalSemicircle.lean) 的复数误差证明，它允许任意固定正精度。 |
| 式 (5.8) | 用逐坐标积分和 Bessel 不等式得到所需投影衰减。 |
| 第 7 节 | 主链直接对两个距离分格求和。另有 [引理 7.1](TwoPoint/TruncatedMoment.lean) 和 [引理 7.2](TwoPoint/ProductTail.lean) 的证明，允许倒数取无穷大。 |
| 引理 11.1 | 使用带零原子的随机符号差和高斯平方矩得到统一正速率。数值常数与论文不同。 |
| 引理 12.1、12.3、12.5 | 分别使用确定性方向网、有限傅里叶核、截断后交换积分。 |
| 第 13 节 | 把违反正则性的方向指定为第一列，再补全正交基。选择最后一个非空的二进尺度区间，避免假设上确界能取到。 |

部分辅助结论拆成多条 Lean 声明，部分估计改用足以推出主结果的版本。历史比较、插图和所有行间等式没有逐句转录。此处没有对证明方法的原创性作判断。

## 其余编号结果的索引

下表的页码使用 PDF 正文页码。点击名称可在离线导读中定位。表内列出与原文对应的声明或拆分后的证明，具体假设和常数以 Lean 类型为准。第 13 节没有新的编号定理，主要任务是证明定理 3.1 和引理 2.1。

| 编号 | 页 | 相关声明 | 读法 |
| --- | --- | --- | --- |
| 2.1 | 12 | [`Paper.lemma21`](ProofGuide.html#Paper.lemma21)、[`lemma21`](ProofGuide.html#lemma21) | 每个单位特征向量至少有 7n/8 个合格坐标。 |
| 2.2 | 12 | [`Sample.test_linear`](ProofGuide.html#Sample.test_linear)、[`Sample.test_quadratic`](ProofGuide.html#Sample.test_quadratic) | 删除后的线性和二次检验分开证明。 |
| 3.1 | 13 | [`Paper.theorem31`](ProofGuide.html#Paper.theorem31)、[`theorem31`](ProofGuide.html#theorem31) | 对固定单位右端方向一致，允许解线性相关。 |
| 3.2 | 13 | [`Paper.lemma32`](ProofGuide.html#Paper.lemma32) | 掩码、两份独立拷贝和强迫方程的共同控制。 |
| 3.3 | 14 | [`Sample.lemma33_one`](ProofGuide.html#Sample.lemma33_one)、[`Sample.lemma33_two`](ProofGuide.html#Sample.lemma33_two) | 分一个和两个方向，保留加权检验与频率范围。 |
| 4.1 | 15 | [`Paper.lemma41`](ProofGuide.html#Paper.lemma41)、[`Paper.local_semicircle`](ProofGuide.html#Paper.local_semicircle) | 局部计数用两个高度。另证复数误差界。 |
| 5.1 | 19 | [`bulk_directions`](ProofGuide.html#bulk_directions)、[`Sample.macro_directions`](ProofGuide.html#Sample.macro_directions) | 体区向外选边，有界窗口使用两个宏观区间。 |
| 5.2 | 20 | [`frequency_integral_one`](ProofGuide.html#frequency_integral_one)、[`frequency_integral_two`](ProofGuide.html#frequency_integral_two) | 一般积分界显式列出点态界和可积条件，KernelBoxes 验证证明所用的频率域。 |
| 5.3 | 21 | [`Sample.conditional_one`](ProofGuide.html#Sample.conditional_one)、[`Sample.conditional_two`](ProofGuide.html#Sample.conditional_two) | 保留宽度和尾界参数。体区和有界窗口分别代入。 |
| 6.1 | 22 | [`Paper.proposition61`](ProofGuide.html#Paper.proposition61)、[`Paper.proposition61_bounded`](ProofGuide.html#Paper.proposition61_bounded) | 单点起始指数 8/15。 |
| 6.2 | 22 | [`Paper.proposition62`](ProofGuide.html#Paper.proposition62) | 等半径两点起始指数 16/15。 |
| 7.1 | 23 | [`Truncation.lemma71`](ProofGuide.html#Truncation.lemma71) | 任意固定指数余量，允许无穷倒数。 |
| 7.2 | 25 | [`Truncation.lemma72`](ProofGuide.html#Truncation.lemma72) | 由矩形和边缘界推出两个乘积尾界。 |
| 8.1 | 27 | [`Paper.lemma81`](ProofGuide.html#Paper.lemma81)、[`Paper.eigenGap_eq`](ProofGuide.html#Paper.eigenGap_eq) | 有序特征值的相邻间隙。 |
| 9.1 | 28 | [`lemma93`](ProofGuide.html#lemma93)、[`lemma94_rectangular`](ProofGuide.html#lemma94_rectangular)、[`lemma94_symmetric`](ProofGuide.html#lemma94_symmetric) | 名称中的 93、94 对应式 (9.3)、(9.4)。 |
| 9.2 | 29 | [`Sample.lemma92`](ProofGuide.html#Sample.lemma92) | 固定主子块的范数尾界。 |
| 10.1 | 29 | [`lemma101`](ProofGuide.html#lemma101) | 用单位三元组表述三列的最小奇异值。 |
| 10.2 | 30 | [`lemma102`](ProofGuide.html#lemma102) | 在解空间上用线性映射表述一致换基。 |
| 11.1 | 32 | [`lemma111`](ProofGuide.html#lemma111) | 统一正速率以另一套常数表示。 |
| 11.2 | 33 | [`theorem112`](ProofGuide.html#theorem112)、[`joint_projection_small_ball`](ProofGuide.html#joint_projection_small_ball) | 高斯频率坐标下的期望界和联合小球界。 |
| 11.3 | 33 | [`proposition113`](ProofGuide.html#proposition113)、[`RectangleControl.singular`](ProofGuide.html#RectangleControl.singular) | 由小像标架转为实际奇异值的计数。 |
| 12.1 | 34 | [`lemma121`](ProofGuide.html#lemma121) | 确定性选择行集，允许正的常数损失。 |
| 12.2 | 35 | [`lemma122`](ProofGuide.html#lemma122) | 收集上三角系数后与矩形块比较。 |
| 12.3 | 35 | [`lemma123`](ProofGuide.html#lemma123) | 近原点、环带和高斯尾部分开处理。 |
| 12.4 | 36 | [`RectangleControl.proposition124`](ProofGuide.html#RectangleControl.proposition124) | 二阶矩常数在例外概率指数之前选定。 |
| 12.5 | 37 | [`RectangleControl.lemma125`](ProofGuide.html#RectangleControl.lemma125) | 先得覆盖数。第 13 节再使用上侧浓度检验。 |

## 如何复核

在安装了 elan、Lean 和 Python 3 的环境，从解压后的工程目录运行以下命令。第一次取得 Mathlib 缓存需要网络。

```sh
lake exe cache get
python3 verify.py --jobs 3
```

已有编译好的依赖时，可用 `python3 verify.py --packages /path/to/.lake/packages --jobs 3`。交付的记录使用这条路径，依赖的 Git 版本与 `lake-manifest.json` 一致。脚本从空的临时目录编译本地模块，警告按错误处理。编译前后比较源码摘要，再运行 [公理审计](Audit.lean)。检查范围包括编译器生成的声明，允许的标准公理为 `propext`、`Classical.choice`、`Quot.sound`。

如需重新执行附加内核检查，可运行以下命令。它在仅加载 Mathlib 和其依赖的环境中回放本地声明，使用同一 Lean 内核。重复生成的同名等式先核对类型和证明项，再去重。

```sh
lake build
lake env lean --run ReplayCheck.lean
```

想在 Lean 编辑器里核对关键入口，可用以下片段。

```lean
import TwoPoint

#check TwoPoint.Paper.statements
#print TwoPoint.Paper.Statements
#print TwoPoint.EntryLaw
#check TwoPoint.Paper.theorem31
#check TwoPoint.Paper.lemma41
#check TwoPoint.Paper.theorem12
#check TwoPoint.Paper.direct_simple
#print axioms TwoPoint.Paper.statements
#print axioms TwoPoint.Paper.direct_simple
```

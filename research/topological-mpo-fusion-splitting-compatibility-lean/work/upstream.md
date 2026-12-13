# 上游核对

2026-12-12 UTC。先读本机 `research-task/task/research-swarm/lean/review/{solved-core,upstream}.md`，再对[远端提交](check/upstream.tsv)及源码复查。检索范围内没有定位到以 #111 这组条件给出全部 V.2–6 的 Lean 声明。这个记录不主张优先权。

## 相似与约化

[TNLean 的相似定理](https://github.com/LionSR/TNLean/blob/4be0153a42371d519310898e7af23385dd84d729/TNLean/MPS/FundamentalTheorem/Compression/NormalizedCompressionSimilarity.lean#L175-L193)在 02:18 和 02:41 两次检查时仍属主分支头 `4be0153a`。它接受正长度词迹和按标签求和，要求每个目标块正规且维数正，源矩阵族满足 $\sum_i B_i^\dagger B_i=I$，并有正定的转移不动点。结论给出维数和及同时相似。[分块拉链构造](https://github.com/LionSR/TNLean/blob/4be0153a42371d519310898e7af23385dd84d729/TNLean/MPS/FundamentalTheorem/Zipper/CompleteZipperFusionBlocked.lean#L320-L336)另要求整族的两两乘积迹、规范相位不等价和生成代数的星封闭，本题给出的单对输入和重复标签不提供这些假设。

原堆叠 $C$ 可能有转移映射看不到的虚拟方向。例如评审中的 $X^{ia}=E_{ai},\ Y^{aj}=E_{aj}$ 给 $C^{ij}=|\Omega\rangle\langle ij|$。所有正长度积的像落在同一直线，物理维数大于一时不能在整个堆叠键上取正定平稳态。证明先切出 $S/(S\cap N)$，才对约化矩阵 $A$ 用正定右形式 $H$ 作相似变换。对 $B_i=H^{1/2} A_i H^{-1/2}$，得到 $\sum_i B_i^\dagger B_i=D I$ 和正定的左特征矩阵，$D$ 是分块后物理维数。相似定理如直接使用，尚须把源和每个通道同乘 $D^{-1/2}$，适配词序和坐标。这里的 [Stationary.lean](../output/MPO/Stationary.lean) 保留因子 $D$，直接证明不变补空间存在。

TNLean 锁 [QICLean 3dd75e73](https://github.com/LionSR/TNLean/blob/4be0153a42371d519310898e7af23385dd84d729/lake-manifest.json)、Lean `4.37.0-rc2`、Mathlib `0c200c9b`。从相似定理的文件按导入行递归计数，得到 50 个 TNLean 和 128 个 QICLean 模块，约 5.54 万行。该数为源码静态估计。题面使用 rc1，故仅移植所需引理，没有编译或认证整套 rc2 库。比对 [QICLean 当前头](https://github.com/LionSR/QICLean/tree/905b6d54f2563f144e7ee7ebc703ff0a5fa7d785)，所用的词代数、迹配对、规范与幂等分解证明相同。投影文件增添导入并调整后段的重编号。分块文件的差异从第 72 行开始，未涉及所移植的第 56–60 行。

## 正词与标签

[Google DeepMind 的 Brauer–Nesbitt 接口](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/RepresentationTheory/AlgebraRepresentation/BrauerNesbitt.lean#L611-L631)在特征零、有限维且半单前提下调用 [TauCeti d91980bd 的迹判同](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/RingTheory/Semisimple/Trace/Basic.lean#L106-L116)。[TauCeti 当前版](https://github.com/TauCetiProject/TauCeti/blob/e0c9948c9a026d0ec4127fb1b9869c43aac2c83c/TauCeti/RingTheory/Semisimple/Trace/Basic.lean#L111-L142)使用同一核心判据，并包含其它结果。前一版为 Lean 4.36.0、Mathlib `fc4f59e5`，当前版为 4.37.0-rc1、Mathlib `9a422c5b`。两版都需要整个代数上的迹。

[Trace.lean](../output/MPO/Trace.lean)从 d91980bd 移植同型分量投影、分块迹和特征零计重证明，直接配对两个有限简单分解。[Word.lean](../output/MPO/Word.lean)移植 QICLean 的增广映射和 TNLean 的词表示。[Character.lean](../output/MPO/Character.lean)在两个表示的直积上，用有限基元组和不变补空间构造增广为零且作用为恒等的元素。由此补得空词迹，再用半单迹判同。最后等价到按原标签取的直积，矩阵表达取自 TNLean 的坐标变换。没有假定不同标签给出不同表示。

## 检索与复用边界

* 本机 Topic、Lean、LeanRef 的 Lean 源中按声明名、`TwoSidedZipper`、`2602.12053` 和题面命名空间查重。相邻单元提供手稿。检查了协调端提供的索引和原始源码。
* [OpenAI 231fff3d](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/CONTENTS.md#L6654) 的第 265 项处理面积律和 PEPS 近似。在 [Lean 题录](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/formalization.yaml)及模块路径中未定位目标。工具链 4.34.1，Mathlib `d13f23b7`。没有导入挑战或解答代码。
* [GDM 公开题录](https://google-deepmind.github.io/formal-papers/data/manifest.json)的 2026-12-11T23:24:31Z 版本列 24,807 项。查题号、作者、MPO、matrix product operator、matrix product state、zipper 和 non-invertible symmetry，命中的矩阵乘积态动力学、压缩和量子层析等条目没有对应的 #111 题名或 arXiv 号。另查 [PaperLib](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib)、[Alphaproof Nexus](https://github.com/google-deepmind/alphaproof-nexus-results/tree/0647711a71183c1ea492ad60860776617ce1ea88) 和 [Quantum Computation](https://github.com/google-deepmind/formal-quantum-computation/tree/a88de8ff65d78af564b2373088ca369dc95f6547) 的公开索引。GDM 只用于定位迹判据，解答未导入其论文声明。
* 实际引入的第三方片段均在 [Word](../output/provenance/Word)、[Tensor](../output/provenance/Tensor)、[TauCeti](../output/provenance/TauCeti) 逐项列出。出处摘要针对上游整文件。修改后的代码在锁定的 Atlas 环境中编译，公理核查针对实际使用的传递闭包，见[实测输出](check/axiom.log)。未使用的上游声明没有据此获得核验结论。

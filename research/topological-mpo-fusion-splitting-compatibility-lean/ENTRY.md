# Lean 形式化

## 任务

### 形式化目标

在 [Atlas #111 的锁定声明](input/atlas/lean/ResearchAtlas/Atlas0111TopologicalMpoFusionSplittingCompatibility/Challenge.lean) 和[原定义](input/atlas/lean/ResearchAtlas/Atlas0111TopologicalMpoFusionSplittingCompatibility/Definition.lean) 下，证明 `fusion_splitting_compatibility`。题面取 `research-atlas-comparator@72201c4`，推导取[双站点原稿](input/manuscript/output/proof.md) `8af373e`。目标是给出统一的进一步分块长度 $b=2$ 以及同一组融合、分裂映射，保留所有正长度的 V.2、相邻两站点间插入的 V.3、两个 V.4 和保留自由指标的四个 V.5–6。通道可以重复。两个输入已满足 IV.10–11，形成输入前的分块没有统一界的要求。

### 已有材料

* **已完成。** [主定理](output/Solution.lean)以 $b=2$ 通过[六个检查器的本地重放](work/verification.md)。运行环境为 macOS，Comparator 显式关闭沙箱。重建方法见[工程说明](output/README.md)。
* [中英引理索引](output/Guide.md)按原稿式号列出实现、端点系数和独立附录。[上游核对](work/upstream.md)说明移植范围及许可。
* [输入与版本](input/README.md)及[原题](input/atlas/problem/0111-topological-mpo-fusion-splitting-compatibility/source/entry.md)。
* [工作状态](work/STATE.md)记录当前可复用的结果、编译范围和接续点。正式工程在 [output/](output/)。

### 资源和权限

* 仅在本单元写入。只读项目规则、相邻原稿、锁定题面、评审、相关上游、工具和本机依赖。允许联网检索和下载。仅在里程碑、实质阻塞和完成时向指定协调端简报。
* Git 提交仅含本目录，保留其它改动和所有 remote，不推送或对外发布。
* 使用 elan、Lake 和共享缓存，`LEAN_NUM_THREADS=1`，大型全编前先协调。与其它任务共享 M2 和 24 GiB，Ising 优先。按 Owner 指令在 codex1 周额度低于 1% 时保留接续点。

## 证明推进

围绕目标定理补齐关键缺口，复用适用的证明和库。开始大型实现前，先查找已有的形式化结果，核对其实际声明、假设、版本、许可和公理。日常采用增量构建、复用编译结果。额外检查围绕具体问题展开，解决后继续推进证明。

禁用附加公理和占位证明，解答不导入含占位的 Challenge。将未完成的 Lean 草稿、辅助程序和必要数据保存在持久的 `draft/` 中。在 [work/STATE.md](work/STATE.md) 记录当前进展、剩余条件和材料用途。目标或工作方式发生变化时，同步修订对应说明。

## 交付

正式项目放在 `output/`，交付前确认构建通过。项目应有清楚的架构，并随附必要源码、修改过的第三方代码、工具链和依赖的版本及恢复说明。参考原文与采用版本保存在 `input/`。

将最终定理的实际完整 Lean 类型整理成便于 Owner 阅读的形式，保留全部参数、隐式参数、类型类参数和假设。说明自定义概念、原稿引理到 Lean 声明的映射及实际公理依赖。按锁定版本核查 Comparator 并注明核验边界。

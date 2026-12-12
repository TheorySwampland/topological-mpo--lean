# 核验记录

**结论成立。** `research-atlas-comparator@72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b` 的 #111 在给定输入后统一取 $b=2$。双站点定理 [MPO.compatible_two](../output/MPO/Fusion.lean#L113) 给出同一组映射。[Solution.lean](../output/Solution.lean) 仅把长度见证放回题面所需的存在量词。

## 最终类型

命名空间为 `ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility`。下列声明头逐字取自锁定的 [Challenge.lean](../input/atlas/lean/ResearchAtlas/Atlas0111TopologicalMpoFusionSplittingCompatibility/Challenge.lean#L14)。顶层定理没有额外隐式参数、类型类参数或宇宙参数。可对照[实际的 `#check @` 与 `#print`](check/axiom.log) 和[原样复制的定义](../output/ResearchAtlas/Atlas0111TopologicalMpoFusionSplittingCompatibility/Definition.lean)。

```lean
theorem fusion_splitting_compatibility (d x y m : ℕ) (dim : Fin (m + 1) → ℕ)
    (X : InjectiveTensor (Fin d) (Fin x)) (Y : InjectiveTensor (Fin d) (Fin y))
    (Z : (z : Fin (m + 1)) → InjectiveTensor (Fin d) (Fin (dim z)))
    (hX : Topological X) (hY : Topological Y)
    (periodic : ∀ n, 0 < n → ∀ i j, (block (stack X.tensor Y.tensor) n i j).trace =
      ∑ z, (block (Z z).tensor n i j).trace) :
    ∃ b : ℕ, 0 < b ∧ ∃ f g,
      Compatible (block (stack X.tensor Y.tensor) b) (fun z => block (Z z).tensor b)
        (X.leftBoundary ⊗ₖ Y.leftBoundary) (X.rightBoundary ⊗ₖ Y.rightBoundary)
        (fun z => (Z z).leftBoundary) (fun z => (Z z).rightBoundary) f g
```

* `d` 是作为输入给定的单站点物理维数。双站点的物理维数是 $d^2$。没有断言输入成为拓扑单射张量前所需的分块次数，也没有最小性声明。
* `InjectiveTensor` 给出虚拟展平单射、左右正定迹一矩阵、共同非负转移本征值及谱界。`Topological` 只加在 $X,Y$ 上。每个 $Z_z$ 的维数与给定的两个 Perron 边界均保留。`bond_nonempty` 与 `physical_nonempty` 在证明中推导需要的非空性。
* `periodic` 取正长度、任意两个物理词，按 `Fin (m+1)` 的原标签求和。重复与同构标签均保留。正长度的迹不延伸成对原堆叠空词迹的假设。
* `f z` 的类型是 `Matrix (Fin (dim z)) (Fin x × Fin y) ℂ`，`g z` 的行列类型相反。`Compatible` 同时包含 V.2 的任意正长度等式、V.3 的相邻插入、V.4 的两式及 V.5–6 的四式。四个常数属于 `ℂˣ`，量词位于所有自由指标之前。详见[中英引理索引](../output/Guide.md)。

## 实际检查

| 范围 | 实测 | 证据 |
| --- | --- | --- |
| 题面身份 | Definition 和输入副本逐字节相同，声明头相同。解答相对 Challenge 多导入 `MPO.Fusion` 并用具体证明代替占位。 | [输入哈希](../input/SHA256) · [工程哈希](check/source.sha256) · [核对程序](../script/check.py) |
| 源码提交 | 叶仓 `0aec72d8eed3a5860091e50226f292057b75487d`。独立抽取 `output` 和 `input/atlas/lean`，无旧的本单元编译产物，使用共享 Mathlib 覆盖。 | [重建输出](check/rebuild.log) |
| 环境 | Lean 4.37.0-rc1，提交 `0b77e12952ad39077d80d8bd6b66d601f225c321`，Lake 5.0.0-src+0b77e12，arm64 macOS。9 个 Lake 包的 Git 提交与文件许可均匹配。 | [依赖核对](../output/provenance/Lake.tsv) · [许可](../output/license/README.md) |
| 解答构建 | 16 个本地模块含锁定定义，Lake 报告 5695 项，含缓存依赖。第二次构建的核查输出与第一次逐字节相同。 | [审计入口](../output/Audit.lean) · [类型与 25 项传递公理输出](check/axiom.log) |
| 默认沙箱 | 未启动。macOS 不提供 `bwrap` 所需的 Linux 命名空间，退出码 2。 | [原始错误](check/sandbox.log) |
| Comparator | 本地显式关闭沙箱，退出 0，`accepted`。解析依赖、构建、导出、比对声明、公理检查与默认 Lean 核均成功。 | [JSON](check/comparator.json) · [资源记录](check/comparator.time) |
| Comparator 加强重放 | 从重建目录运行 `--paranoid`，退出 0，`accepted`。Lean default、Lean paranoid、lean4lean、nanoda、con-leche、con-ron 六项均为 `success`。 | [JSON](check/paranoid.json) · [资源记录](check/paranoid.time) |
| 补充推论 | `b541077` 增加的 `MPO.Endpoint`、`MPO.Channel` 单独实编，五项公理检查通过。 | [构建](check/supplement-build.log) · [类型与公理](check/supplement.log) |

主定理的公理集合恰为 `propext`、`Classical.choice`、`Quot.sound`。[Comparator 配置](../output/comparator.json)只允许这三项。两份报告内的 `sorry` 警告来自原题 Challenge 的第 14 行。解答只在另一个环境中导入 Definition 和证明模块，没有导入 Challenge。加强重放中 con-leche 与 con-ron 各报告将两个 Nat 声明提前处理，结果均为成功。两者各报告 40,466 条，lean4lean 报告 40,463 条，保留各工具原有计数。

## 可恢复性

另取 `b541077` 的全部源码，在没有本地构建文件的副本上运行 [check.py](../script/check.py) 生成共享依赖配置。第二次调用也能识别相同的配置。运行 `lake build Solution` 和 `lake build MPO`，分别导入两套核查文件，主定理和附录的输出均与归档逐字节相同。见[恢复日志](check/restore.log)和[静态摘要核对](check/consistency.log)。恢复测试复用了锁定的依赖缓存，未重新下载整套 Mathlib。

## 复核边界

两次 Comparator 报告均为 `sandboxed: false`。构建使用已经核对版本的外部编译缓存。结论是本地类型一致、公理白名单与内核重放通过。安全隔离和全依赖从零重建均未测试。Comparator 的目标只有原题主定理。附录的两个后续定理不在这一目标的依赖中。形式核验也不能代替对原论文图式到坐标定义的人工审阅。

所有时间按 UTC。首次默认重放 71.22 秒。独立构建于 02:38:02 开始，02:38:48 完成类型与公理复查，随后加强重放耗时 256.07 秒，于 02:43:04 结束。所有 Lean/Lake 命令设置 `LEAN_NUM_THREADS=1`，六个内核顺次执行。con-leche 另有自己的工作线程池，记录为 8 个工作线程。时间和用量取自本单元命令，未将共享账号消耗归算为本任务成本。

## Reproduction boundary

The original declaration is proved with the common further block length two. The ordinary and paranoid Comparator runs on macOS accepted the solution, with the sandbox explicitly disabled. The second run used a fresh project build and shared, revision-checked dependencies. All six kernel reports passed. Only the original theorem was submitted to Comparator. The downstream formulas and channel corollary were checked by Lean separately. The translation from the source diagrams to the locked matrix definitions remains a matter of mathematical review. See the [build instructions](../output/README.md).

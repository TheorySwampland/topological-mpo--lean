# 证明索引 · Proof guide

[原稿 / Manuscript](../input/manuscript/output/proof.md) · [锁定定义 / Definitions](ResearchAtlas/Atlas0111TopologicalMpoFusionSplittingCompatibility/Definition.lean) · [解答 / Solution](Solution.lean) · [核验 / Verification](../work/verification.md)

**给定输入后再分两站。** 设 $d$ 是题面输入的物理维数，$D=d^2$ 是双站点维数。取 $C=(X\,Y)^{[2]}$、$B_z=Z_z^{[2]}$、$L=L_X\otimes L_Y$、$R=R_X\otimes R_Y$。这里的 $D$ 对应原稿引理 1 之后的 $d$。虚拟矩阵从左键作用到右键，因而物理词 $p_1,\ldots,p_n$ 对应 $C_{p_n}\cdots C_{p_1}$。

**Block two sites of the supplied datum.** The physical dimension changes from $d$ to $D=d^2$. The two inputs have already met IV.10–11. The proof places no bound on the earlier preparation of the datum. All channel labels, including repetitions, remain in the same finite sum. A site farther to the right multiplies on the left. The word algebra uses multiplication order, and `periodic_two` performs the reversal explicitly.

## 引理对应 · Lemma map

以下名称均相对 `ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility.MPO`，主声明除外。The module links point to the relevant source locations. Private helper names identify proof steps inside a module.

| 原稿 / Manuscript | Lean | 核心内容 / Role |
| --- | --- | --- |
| (1)–(3), IV.10–11 | [`Detaches`, `Topological`](ResearchAtlas/Atlas0111TopologicalMpoFusionSplittingCompatibility/Definition.lean#L71), [`block_stack`](MPO/Product/Block.lean#L35) | 两个物理方向和两个端点。Both orientations and both boundaries. Blocking commutes with stacking at all lengths. |
| Lemma 1, (4)–(5) | [`expand_stack`, `pass_site`, `detach_three`, `detach_pair`, `stack_detaches`](MPO/Product.lean#L56) | 用三、四站的特例完成双站点推导。Expansion and two successive detachments give all four identities, with no injectivity hypothesis on the stack. |
| (6)–(8) | [`factor_idempotent`, `Cut`, `exists_cut`](MPO/Compression.lean#L36), [`Cut.insert`](MPO/Cut.lean#L33) | 沿公共核约化。A split idempotent on the observable part of the virtual range suffices. |
| (2), (9)–(10) | [`transfer_pd`, `stationary_left`, `Cut.stationary`](MPO/Cut.lean#L88), [`Metric.transport_sum`](MPO/Metric/Boundary.lean#L62) | 从带自由指标的脱开等式直接得到正定平稳形式。Both stationary equations follow from boundary transport on the cut. |
| Lemma 2, complete reducibility | [`kernel_zero`, `stationary_commutes`, `stationary_complement`](MPO/Stationary.lean#L41), [`semisimple_wordModule`](MPO/Word.lean#L272) | 在约化键上变换基底。An invariant subspace has an invariant complement. The dual equation excludes a common kernel. |
| (11)–(12) | [`Cut.trace_word`, `Cut.extract`, `Cut.fusion`, `Cut.splitting`](MPO/Cut.lean#L38) | 正词迹含长度一。Cyclicity closes the insertion. Compression also gives both broken identities. |
| (13) | [`periodic_two`, `eigen_two`, `perron_two`](MPO/Blocking.lean#L49), [`flattening_two`, `span_two`](MPO/Injectivity.lean#L72) | 两站点仍满张成，沿用原边界。Two tests of the flattening give injectivity after blocking. The original eigenvalue is squared. |
| Lemma 3, (14) | [`simple_wordModule`](MPO/Word.lean#L238), [`positive_identity`, `positive_trace_iso`](MPO/Character.lean#L37), [`trace_iso`](MPO/Trace.lean#L314) | 先补空词，再按同型类计重。A polynomial with zero constant term acts as the identity on both modules. Isotypic traces recover multiplicities. |
| (15)–(17), V.2–4 | [`split_letters`](MPO/Character.lean#L153), [`pullback`, `fusion`](MPO/Fusion.lean#L38) | 同一同构给出全部标签的投影与嵌入。One isomorphism supplies simultaneous maps. The channel sum acts between adjacent letters. |
| (18)–(20) | [`Metric.boundary_ray`](MPO/Metric/Boundary.lean#L103), [`Metric.perron_ray`](MPO/Metric/Perron.lean#L131) | 正的对偶迹配对确定本征值，交换子确定射线。A positive trace pairing fixes the eigenvalue. A weighted commutator identity fixes the Perron ray. |
| (21)–(23), V.5–6 | [`Metric.transport`, `Metric.transport_ray`](MPO/Metric/Boundary.lean#L49), [`metric_values`, `metric`](MPO/Metric.lean#L56) | 全部自由指标保留。The same two positive coefficients work for both choices of the summed physical leg. |
| Conclusion | [`compatible_two`](MPO/Fusion.lean#L113), [`fusion_splitting_compatibility`](Solution.lean#L15) | 先证 $b=2$，再引入存在量词。The two-site witness proves the unmodified Atlas statement. |

## 证明细节 · Proof details

### 虚拟空间 · Virtual space

令 $S=\sum_p\operatorname{im}C_p$，$N=\bigcap_p\ker C_p$。原稿取正交补。Lean 先用投影 $Q$ 到 $S$，再沿 $S\cap N$ 投影到它在全空间中的某个补空间 $T$。复合 $P$ 的像为 $S\cap T$。令 $P=gf$、$fg=I$，有 $QC_p=C_p$ 与 $C_pPQ=C_pQ$。因而

$$
C_qPC_p=C_qC_p,\qquad
\operatorname{tr}(C_wP)=\operatorname{tr}(C_wPQ)
=\operatorname{tr}(C_wQ)=\operatorname{tr}(C_w)\quad (|w|\ge1).
$$

For a nonempty word the leftmost matrix ensures $QC_w=C_w$, and the rightmost matrix ensures $C_wPQ=C_wQ$. This also handles one letter. No equality of dimensions is presumed for the original stack. The full ambient projection need not be the identity. The code proves the kernel tests needed for strict positivity in (9) directly, bypassing the separate support calculations for $L_1,R_1$.

### 平稳性 · Stationarity

对 $A_i=f C_i g$ 取正定形式 $J=f\mathcal E_C(L) f^\dagger$、$H=g^\dagger\mathcal E_C^*(R)g$，相应本征值都是 $D$。在 $S_0=H^{1/2}$ 所给的基底中，$T_i=S_0 A_i S_0^{-1}$，$\rho=S_0 J S_0^\dagger$。此时 $\sum_i T_i^\dagger T_i=DI$，$\sum_i T_i \rho T_i^\dagger=D\rho$。

For the orthogonal projection $E$ onto a common invariant subspace of this transformed family, put $U_i=ET_i(1-E)$. Invariance gives
$$
\sum_i U_i^\dagger U_i=\sum_i T_i^\dagger E T_i-DE.
$$
Pairing with $\rho$ gives zero. Faithfulness forces each $U_i$ to vanish. This version preserves the common factor $D$ throughout and transports the complement back through $S_0$. The positive forms are obtained on the cut bond before this step.

### 正词 · Positive words

若 $M$ 是约化表示，$N'$ 是带标签通道的直和，则 $M\oplus N'$ 半单且没有被所有字母杀死的非零向量。令 $v$ 为它的一组基组成的元组，$I$ 为零常数项多项式的理想。子模 $Iv$ 有不变补空间。把 $v$ 分解到这两个空间，每个生成元都把 $v$ 送入 $Iv$，故必杀其补空间分量。共同核为零，因而 $v\in Iv$。

Thus a single polynomial in $I$ acts as the identity on the entire basis, simultaneously on both modules. Equality of positive traces gives equality on this polynomial, hence on the identity and the whole algebra. The finite product over $z$ is the coordinate realization of the direct sum. Equivalent representations in distinct positions contribute separately.

### 端点 · Endpoints

取某个标签的最终映射 $u=f_z$，$v=g_z$。记
$$
G_l=u\mathcal E_C(L)u^\dagger,\qquad
G_r=v^\dagger\mathcal E_C^*(R)v,\qquad
a=\frac{\operatorname{tr}G_l}{D},\quad b=\frac{\operatorname{tr}G_r}{D}.
$$
迹一归一化下，$a_z^l=b_z^l=a>0$，$a_z^r=b_z^r=b>0$。令 $\mathcal L^A_{jk}$ 和 $\mathcal R^A_{jk}$ 分别表示 `fromLeft` 和 `fromRight`，$A^\tau$ 表示交换物理槽。对每个 $j,k$ 同时成立

$$
\begin{aligned}
u\mathcal L^C_{jk}(L)u^\dagger&=a\mathcal L^{B_z}_{jk}(L_z),&
v^\dagger\mathcal R^C_{jk}(R)v&=b\mathcal R^{B_z}_{jk}(R_z),\\
u\mathcal L^{C^\tau}_{jk}(L)u^\dagger&=a\mathcal L^{B_z^\tau}_{jk}(L_z),&
v^\dagger\mathcal R^{C^\tau}_{jk}(R)v&=b\mathcal R^{B_z^\tau}_{jk}(R_z).
\end{aligned}
$$

The proof pairs $G_l$ with $R_z$ before invoking uniqueness. Put $K=G_l L_z^{-1}$. The transfer equation makes the weighted sum of squared commutators $K B_{z,p}-B_{z,p}K$ vanish. Each commutator vanishes, and the channel letters span the full matrix algebra, so $K$ is scalar. Reflection exchanges the free indices in the right contraction. Swapping physical slots preserves the diagonal sum, hence the coefficient on each side.

## 附录 · Corollary

* [`endpoint_two`](MPO/Endpoint.lean#L22) 直接以迹一边界和任意满足双站点 `Compatible` 的映射给出上式及通道转移本征值 $D$。It recovers the trace-normalized formula for any compatible pair of maps.
* [`pair_perron`](MPO/Channel.lean#L34) 验证分块后的谱界。[`channel_topological_two`](MPO/Channel.lean#L136) 把四个端点单位分别消去，得到双站点通道的 `Topological`。This verifies the implication discussed in [Inamura, Section V](../input/manuscript/input/arxiv-2602.12053v3/source/Tens_Prod.tex#L1797) for the supplied datum. The corollary is separate from the proof submitted to Comparator.

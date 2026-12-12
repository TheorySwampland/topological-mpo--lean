# Atlas 111 · Two-site fusion and splitting

**The common further blocking length can be taken to be two.** For the supplied topological injective inputs, one family of maps works for all positive words, the insertion between adjacent letters, both broken identities and all four boundary identities. Equal channel tensors at different labels keep their multiplicities. This result concerns the datum after any initial blocking used to satisfy IV.10–11.

**给定输入后，统一再分两站即可。** 两个物理次序可共用同一对严格正常数。原堆叠允许退化，先约化虚拟空间，再从正长度迹识别通道。原题没有要求原键上的投影恒等于单位阵。

| Entry | Role |
| --- | --- |
| [`Solution.lean`](Solution.lean) | Exact theorem `ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility.fusion_splitting_compatibility` from [Atlas 72201c4](../input/atlas/lean/ResearchAtlas/Atlas0111TopologicalMpoFusionSplittingCompatibility/Challenge.lean). |
| [`MPO.Fusion`](MPO/Fusion.lean#L113) | `compatible_two` fixes the witness at two, using the [unaltered definitions](ResearchAtlas/Atlas0111TopologicalMpoFusionSplittingCompatibility/Definition.lean). |
| [`MPO.Endpoint`](MPO/Endpoint.lean) and [`MPO.Channel`](MPO/Channel.lean) | Optional corollaries for the manuscript. These specialize the trace formula and prove that the two-site channels themselves satisfy `Topological`. |
| [Guide](Guide.md) | 中英引理索引、原稿式号、证明差异及四个端点。Bilingual map to the manuscript and formulas. |
| [Verification](../work/verification.md) | Exact Lean type, proof closure, [default](../work/check/comparator.json) and [six-kernel](../work/check/paranoid.json) Comparator reports. |
| [Provenance](../work/upstream.md) and [license](license/README.md) | Revision comparison, ported passages, digests and license texts. |

## Build

The proof needs elan with [Lean 4.37.0-rc1](lean-toolchain) and the packages in [lake-manifest.json](lake-manifest.json). Mathlib is pinned to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The other eight entries match the original Atlas manifest exactly. The unrelated constructive QFT comparator is absent from the dependency graph of #111 and omitted from this package. No TNLean, QICLean or TauCeti checkout is needed. All ported source is in `MPO/`.

In a standalone copy with network access, start inside `output/`. Install the pinned toolchain through elan if necessary and populate the binary cache for the locked packages.

```sh
export LEAN_NUM_THREADS=1
elan toolchain install "$(cat lean-toolchain)"
lake exe cache get
lake build Solution
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false Audit.lean
```

The optional supplement has its own entry.

```sh
lake build MPO
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false Supplement.lean
```

The default build excludes the challenge. `Audit.lean` imports only `Solution`. The challenge is a separate target reserved for Comparator. Preserve `../input/atlas/lean/` with its original layout when comparing.

## Shared cache

To use an existing Mathlib checkout, start at the **unit root**, one level above this file. The checkout must have its Lake dependencies in its own `.lake/packages/` and a populated build cache. The optional helper checks all nine revisions, tracked changes and license digests, and writes only the local ignored `output/.lake/package-overrides.json`. An existing, different override file is preserved.

```sh
uv run --no-project python script/check.py --mathlib <mathlib-directory>
draft/run lake build Solution
draft/run lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false Audit.lean
draft/run lake build MPO
draft/run lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false Supplement.lean
```

`draft/run` is a POSIX convenience wrapper that changes to `output/` and serializes commands with a file lock. Running `uv run --no-project python script/check.py` without an argument checks the archived sources and reports offline. The consistency check reads evidence and does not perform kernel replay.

## Comparator

[comparator.json](comparator.json) targets only the original theorem. The allowed axioms are `propext`, `Quot.sound` and `Classical.choice`. Run from `output/`. For the standard sandboxed mode, use Linux with bubblewrap, an unprivileged user, and a fresh project. The sibling input directory must be readable in the sandbox. Lake masks home and temporary directories, so choose a visible parent for the entire unit and follow `lake help comparator`.

```sh
export LEAN_NUM_THREADS=1
lake comparator --json
lake comparator --paranoid --json
```

The recorded macOS runs used the following commands on inspected local source. They disable isolation and require trust in the source, builds and dependencies. Keep the sandbox enabled for untrusted input.

```sh
export LEAN_NUM_THREADS=1
lake comparator --inadvisably-no-sandbox --json
lake comparator --inadvisably-no-sandbox --paranoid --json
```

Both reports give `accepted` and `sandboxed: false`. The original placeholder warning is confined to the challenge build. The second run used a newly extracted source tree with the same revision-checked external cache and no previous project object files. Only the two-site solution is in the target's proof closure. The downstream corollaries have their own [Lean audit](../work/check/supplement.log).

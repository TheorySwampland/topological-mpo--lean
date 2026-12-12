/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors of the trace pairing criteria: TNLean and QICLean contributors.

Adapted from QICLean 3dd75e7331b4fd7d5473d3ab213692556afd15a6,
QICLean/Algebra/Matrix/{MatrixTracePairing,TraceFormDuality}.lean.
We specialize to a single matrix space, keeping the pairing private.
-/
module

public import MPO.Cut
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The specified flattening and the algebra spanned by blocked letters

The trace pairing identifies the dual of the bond matrix space. After
two sites we can test the same flattening twice, in the Atlas word order.
-/

public section

namespace ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility.MPO

open Matrix

variable {P V : Type} [Fintype V]

private noncomputable def traceForm (n : Type) [Fintype n] :
    LinearMap.BilinForm ℂ (Matrix n n ℂ) :=
  LinearMap.mk₂ ℂ (fun X Y ↦ Matrix.trace (X * Y))
    (by intros; simp [Matrix.add_mul, Matrix.trace_add])
    (by intros; simp [Matrix.trace_smul])
    (by intros; simp [Matrix.mul_add, Matrix.trace_add])
    (by intros; simp [Matrix.trace_smul])

private theorem traceForm_nondegenerate : (traceForm V).Nondegenerate := by
  classical
  constructor
  · intro X hX
    exact (Matrix.ext_iff_trace_mul_right (A := X) (B := 0)).2 (by
      intro Y
      simpa using (show Matrix.trace (X * Y) = 0 from hX Y))
  · intro Y hY
    exact (Matrix.ext_iff_trace_mul_right (A := Y) (B := 0)).2 (by
      intro X
      rw [Matrix.trace_mul_comm Y X]
      simpa using (show Matrix.trace (X * Y) = 0 from hY X))

/-- QICLean's trace separation argument specialized to the Atlas coordinates. -/
theorem span_of_flattening (A : Tensor P V) (h : FlatteningInjective A) :
    Submodule.span ℂ (Set.range (letters A)) = ⊤ := by
  classical
  rw [← Submodule.dualAnnihilator_eq_bot_iff, eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  let e := (traceForm V).toDual traceForm_nondegenerate
  have hv : e.symm f = 0 := by
    apply h
    funext i j
    simp only [Matrix.mul_zero, Matrix.trace_zero]
    rw [Matrix.trace_mul_comm]
    change traceForm V (e.symm f) (A i j) = 0
    rw [show e = _ from rfl, LinearMap.BilinForm.apply_toDual_symm_apply]
    exact (Submodule.mem_dualAnnihilator f).mp hf _ (Submodule.subset_span ⟨(i,j), rfl⟩)
  simpa using congrArg e hv

/-- A two-site test first detects AᵢM and then M. -/
theorem flattening_two [DecidableEq V] (A : Tensor P V) (h : FlatteningInjective A) :
    FlatteningInjective (block A 2) := by
  intro X Y hXY
  apply h
  funext i j
  have he : A i j * X = A i j * Y := by
    apply h
    funext k l
    simpa [block, List.ofFn_succ, Matrix.mul_assoc] using
      congrFun (congrFun hXY ![i,k]) ![j,l]
  exact congrArg Matrix.trace he

/-- The channel hypothesis in the positive-word decomposition. -/
theorem span_two [DecidableEq V] (A : Tensor P V) (h : FlatteningInjective A) :
    Submodule.span ℂ (Set.range (letters (block A 2))) = ⊤ :=
  span_of_flattening _ (flattening_two A h)

/-- The trace-one hypothesis already excludes a zero-dimensional bond. -/
theorem bond_nonempty [DecidableEq V] [Fintype P] (X : InjectiveTensor P V) : Nonempty V := by
  by_contra! h
  have ht := X.perron.2.2.1
  simp [Matrix.trace] at ht

/-- No nonempty physical alphabet is assumed in the challenge. It follows
from the specified flattening and the boundary normalization. -/
theorem physical_nonempty [DecidableEq V] [Fintype P] (X : InjectiveTensor P V) :
    Nonempty P := by
  have := bond_nonempty X
  by_contra! h
  refine one_ne_zero (α := Matrix V V ℂ) (X.injective ?_)
  funext i
  exact isEmptyElim i

end ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility.MPO

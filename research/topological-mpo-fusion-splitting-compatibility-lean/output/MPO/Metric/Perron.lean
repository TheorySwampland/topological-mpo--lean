/-
Copyright (c) 2025 TNLean contributors. All rights reserved.
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors

Changes for Atlas 111. The marked passages use arbitrary finite index types,
the local transfer map and specified complex eigenvalues. Sources:
* QICLean 3dd75e7331b4fd7d5473d3ab213692556afd15a6
  QICLean/Channel/KrausMap/KrausAction.lean:109–124
  QICLean/Channel/Irreducible/PerronFrobenius.lean:179–192
* TNLean 4be0153a42371d519310898e7af23385dd84d729
  TNLean/MPS/Tensor/GroundSpace/PeriodicBoundaryReduction.lean:63–78
-/
module

public import ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility.Definition
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.Basis

/-! # Perron rays for spanning matrix families

A weighted sum of squares detects the commutator of a ratio of eigenmatrices
with every generator. This avoids a spectral gap or any choice of normalization.
-/

@[expose] public section

namespace ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility.MPO.Metric

open scoped Matrix ComplexOrder Kronecker

variable {I V W : Type} [Fintype I] [Fintype V] [Fintype W]

/-- The sum of all sandwiches, also for rectangular families. -/
noncomputable def transfer (A : I → Matrix V W ℂ) (L : Matrix W W ℂ) : Matrix V V ℂ :=
  ∑ i, A i * L * (A i)ᴴ

/-- Vectorization realizes the two-sided weighted trace as a positive definite form. -/
theorem weighted_pos {L : Matrix W W ℂ} {R : Matrix V V ℂ} (hL : L.PosDef) (hR : R.PosDef)
    {X : Matrix V W ℂ} (hX : X ≠ 0) : 0 < (R * (X * L * Xᴴ)).trace := by
  have h := (hL.transpose.kronecker hR).dotProduct_mulVec_pos
    (x := X.vec) (mt Matrix.vec_eq_zero_iff.mp hX)
  rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose, Matrix.star_vec_dotProduct_vec,
    Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc] at h
  simpa only [Matrix.mul_assoc] using h

theorem weighted_nonneg {L : Matrix W W ℂ} {R : Matrix V V ℂ} (hL : L.PosDef) (hR : R.PosDef)
    (X : Matrix V W ℂ) : 0 ≤ (R * (X * L * Xᴴ)).trace := by
  by_cases hX : X = 0
  · simp [hX]
  · exact (weighted_pos hL hR hX).le

theorem transfer_pos {L : Matrix W W ℂ} {R : Matrix V V ℂ} (hL : L.PosDef) (hR : R.PosDef)
    {A : I → Matrix V W ℂ} (hA : ∃ i, A i ≠ 0) : 0 < (R * transfer A L).trace := by
  obtain ⟨i, hi⟩ := hA
  rw [transfer, Matrix.mul_sum, Matrix.trace_sum]
  exact Finset.sum_pos' (fun _ _ => weighted_nonneg hL hR _)
    ⟨i, Finset.mem_univ i, weighted_pos hL hR hi⟩

theorem zero_of_transfer_zero {L : Matrix W W ℂ} {R : Matrix V V ℂ}
    (hL : L.PosDef) (hR : R.PosDef) {A : I → Matrix V W ℂ}
    (hz : (R * transfer A L).trace = 0) (i : I) : A i = 0 :=
  by_contra fun hi => (transfer_pos hL hR ⟨i, hi⟩).ne' hz

/-- QICLean's `trace_mul_map_eq_trace_adjointMap_mul` with rectangular Kraus operators. -/
theorem transfer_adjoint (K : I → Matrix V W ℂ) (X : Matrix W W ℂ) (ρ : Matrix V V ℂ) :
    (ρ * transfer K X).trace = (transfer (fun i => (K i)ᴴ) ρ * X).trace := by
  simp only [transfer, Matrix.conjTranspose_conjTranspose, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.trace_sum, Matrix.mul_assoc]
  refine Finset.sum_congr rfl ?_
  intro i _
  calc
    Matrix.trace (ρ * (K i * (X * (K i)ᴴ)))
        = Matrix.trace ((ρ * K i) * X * (K i)ᴴ) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((K i)ᴴ * (ρ * K i) * X) := Matrix.trace_mul_cycle _ _ _
    _ = Matrix.trace ((K i)ᴴ * (ρ * (K i * X))) := by simp only [Matrix.mul_assoc]

/-- QICLean's weighted cancellation in `eigenvalue_unique_of_irreducible_cp`.
The dual eigenmatrix and the nonvanishing pairing are supplied directly. -/
theorem eigenvalue_eq (K : I → Matrix V V ℂ) (X τ : Matrix V V ℂ) (s t : ℂ)
    (hX_eig : transfer K X = s • X)
    (hτ_eig : transfer (fun i => (K i)ᴴ) τ = t • τ)
    (htr_ne : Matrix.trace (τ * X) ≠ 0) : s = t := by
  have hscalar : s * Matrix.trace (τ * X) = t * Matrix.trace (τ * X) := by
    calc
      s * Matrix.trace (τ * X) = Matrix.trace (τ * (s • X)) := by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      _ = Matrix.trace (τ * transfer K X) := by rw [hX_eig]
      _ = Matrix.trace (transfer (fun i => (K i)ᴴ) τ * X) := transfer_adjoint K X τ
      _ = Matrix.trace ((t • τ) * X) := by rw [hτ_eig]
      _ = t * Matrix.trace (τ * X) := by rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  exact mul_right_cancel₀ htr_ne hscalar

/-- The matrix-valued variance identity before pairing with the dual eigenmatrix. -/
theorem transfer_commutator (A : I → Matrix V V ℂ) (L K : Matrix V V ℂ)
    (hK : (K * L).IsHermitian) (hL : L.IsHermitian)
    (μ : ℂ) (hμ : transfer A L = μ • L) (hμK : transfer A (K * L) = μ • (K * L)) :
    transfer (fun i => K * A i - A i * K) L =
      transfer A (K * L * Kᴴ) - μ • (K * L * Kᴴ) := by
  have hLK : L * Kᴴ = K * L := by
    simpa only [Matrix.conjTranspose_mul, hL.eq] using hK.eq
  calc
    _ = (K * transfer A L * Kᴴ - transfer A (K * L) * Kᴴ) -
        (K * transfer A (L * Kᴴ) - transfer A (K * L * Kᴴ)) := by
      simp only [transfer, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.mul_sub,
        Matrix.sub_mul, Matrix.mul_sum, Matrix.sum_mul, Finset.sum_sub_distrib, Matrix.mul_assoc]
    _ = _ := by
      rw [hLK, hμ, hμK, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        sub_self, zero_sub, neg_sub, Matrix.mul_assoc K L, hLK]

omit [Fintype I] in
/-- The center argument from TNLean's `chainGroundSpace_eq_mpvSubmodule`,
isolated from its periodic ground-space setting. -/
theorem scalar_of_commuting [DecidableEq V] {A : I → Matrix V V ℂ}
    (hspan : Submodule.span ℂ (Set.range A) = ⊤)
    {X : Matrix V V ℂ} (hComm : ∀ i, X * A i = A i * X) :
    ∃ c : ℂ, X = c • (1 : Matrix V V ℂ) := by
  have hCenter : X ∈ Set.center (Matrix V V ℂ) := by
    rw [Semigroup.mem_center_iff]
    intro M
    have hext : LinearMap.mulLeft ℂ X = LinearMap.mulRight ℂ X :=
      LinearMap.ext_on_range hspan hComm
    exact (LinearMap.congr_fun hext M).symm
  rw [Matrix.center_eq_range] at hCenter
  obtain ⟨c, hc⟩ := hCenter
  exact ⟨c, by rw [← hc, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]⟩

/-- A Hermitian eigenmatrix with strictly positive dual pairing lies on the
positive Perron ray. No rescaling of the generators or spectral bound is used. -/
theorem perron_ray [DecidableEq V] [Nonempty V] (A : I → Matrix V V ℂ)
    (hspan : Submodule.span ℂ (Set.range A) = ⊤)
    {L R G : Matrix V V ℂ} (hL : L.PosDef) (hR : R.PosDef) (hG : G.IsHermitian)
    (htr : 0 < (R * G).trace) {μ ν : ℂ}
    (hμL : transfer A L = μ • L) (hμR : transfer (fun i => (A i)ᴴ) R = μ • R)
    (hν : transfer A G = ν • G) :
    ν = μ ∧ ∃ c : ℂ, 0 < c ∧ G = c • L := by
  have he := eigenvalue_eq A G R ν μ hν hμR htr.ne'
  refine ⟨he, ?_⟩
  rw [he] at hν
  let K := G * L⁻¹
  have hKL : K * L = G := L.nonsing_inv_mul_cancel_right G (L.isUnit_iff_isUnit_det.mp hL.isUnit)
  have hD : (R * transfer (fun i => K * A i - A i * K) L).trace = 0 := by
    rw [transfer_commutator A L K (hKL.symm ▸ hG) hL.isHermitian μ hμL (by rw [hKL, hν]),
      Matrix.mul_sub, Matrix.trace_sub, transfer_adjoint, hμR, Matrix.smul_mul,
      Matrix.mul_smul, sub_self]
  obtain ⟨c, hc⟩ := scalar_of_commuting (X := K) hspan fun i =>
    sub_eq_zero.mp (zero_of_transfer_zero hL hR hD i)
  have hGc : G = c • L := by rw [← hKL, hc, Matrix.smul_mul, Matrix.one_mul]
  have htrL : 0 < (R * L).trace := by
    simpa using weighted_pos hL hR (X := 1) one_ne_zero
  have hc_eq : c = (R * G).trace / (R * L).trace := by
    rw [eq_div_iff htrL.ne', hGc, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  exact ⟨c, hc_eq.symm ▸ div_pos htr htrL, hGc⟩

end ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility.MPO.Metric

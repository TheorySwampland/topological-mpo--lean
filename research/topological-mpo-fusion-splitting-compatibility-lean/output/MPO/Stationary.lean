/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors of the adapted arguments: TNLean contributors and QICLean contributors.

Modified for Atlas 111. Sources in TNLean 4be0153a and QICLean 3dd75e73:
* TNLean/MPS/CanonicalForm/NormalBlocks/FaithfulStationaryClosure.lean
* TNLean/MPS/FundamentalTheorem/Compression/StationarySplitting.lean
* QICLean/Analysis/Projection/MatrixStarProjection.lean
* QICLean/Analysis/FunctionalCalculus/MatrixSqrt.lean
* QICLean/Channel/KrausMap/KrausGauge.lean

We retain the common transfer eigenvalue in the two stationary equations,
use a direct sum of squares for the projection defect, and transport the
invariant complement back to the original coordinates.
-/
module

public import MPO.Metric.Perron

/-!
# Complete reducibility from two faithful stationary forms

Here the family lives on the cut bond. Only its virtual basis changes.
In particular we do not assume there is a faithful stationary state on
the bond of the original product.
-/

public section

namespace ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility.MPO

open scoped Matrix MatrixOrder ComplexOrder
open Matrix MPO.Metric

variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq K]

omit [DecidableEq K] in
/-- The adjoint eigenmatrix excludes a summand carrying zero letters. -/
theorem kernel_zero (A : I → Matrix K K ℂ) {H : Matrix K K ℂ} (hH : H.PosDef)
    {μ : ℂ} (hμ : μ ≠ 0)
    (hA : transfer (fun i => (A i)ᴴ) H = μ • H) (x : K → ℂ)
    (hx : ∀ i, A i *ᵥ x = 0) : x = 0 := by
  have he := congrArg (fun M => M *ᵥ x) hA
  simp only [transfer, conjTranspose_conjTranspose, Matrix.sum_mulVec,
    ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero, Finset.sum_const_zero,
    Matrix.smul_mulVec] at he
  apply hH.mulVec_injective
  rw [Matrix.mulVec_zero]
  exact (smul_eq_zero.mp he.symm).resolve_left hμ

/-- A normalized adjoint eigenmatrix makes invariant projections reducing.
This is the stationary projection argument with the common scalar left in. -/
theorem stationary_commutes (A : I → Matrix K K ℂ) {J : Matrix K K ℂ}
    {μ : ℂ} (hJ : J.PosDef) (hFix : transfer A J = μ • J)
    (hA : (∑ i, (A i)ᴴ * A i) = μ • (1 : Matrix K K ℂ))
    {P : Matrix K K ℂ} (hP : IsStarProjection P)
    (hAP : ∀ i, A i * P = P * A i * P) :
    ∀ i, P * A i = A i * P := by
  have hPstar : Pᴴ = P := hP.isSelfAdjoint.star_eq
  have hPP : P * P = P := hP.isIdempotentElem
  have hPAstar (i : I) : P * (A i)ᴴ = P * (A i)ᴴ * P := by
    have h := congrArg Matrix.conjTranspose (hAP i)
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hPstar, Matrix.mul_assoc] using h
  let T := transfer (fun i => (A i)ᴴ) P
  have hPadj : P * T = μ • P := by
    calc
      P * T = ∑ i, P * (A i)ᴴ * P * A i := by
        simp only [T, transfer, Matrix.mul_sum, Matrix.mul_assoc, conjTranspose_conjTranspose]
      _ = ∑ i, P * (A i)ᴴ * A i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← hPAstar i]
      _ = P * (∑ i, (A i)ᴴ * A i) := by
        simp only [Matrix.mul_sum, Matrix.mul_assoc]
      _ = μ • P := by rw [hA, Matrix.mul_smul, Matrix.mul_one]
  have hadjP : T * P = μ • P := by
    calc
      T * P = ∑ i, (A i)ᴴ * (P * A i * P) := by
        simp only [T, transfer, Matrix.sum_mul, Matrix.mul_assoc, conjTranspose_conjTranspose]
      _ = (∑ i, (A i)ᴴ * A i) * P := by
        simp_rw [← hAP]
        simp only [Matrix.sum_mul, Matrix.mul_assoc]
      _ = μ • P := by rw [hA, Matrix.smul_mul, Matrix.one_mul]
  have hgap : (1 - P) * T * (1 - P) = T - μ • P := by
    rw [Matrix.sub_mul, Matrix.one_mul, hPadj, Matrix.mul_sub, Matrix.mul_one,
      Matrix.sub_mul, hadjP, Matrix.smul_mul, hPP, sub_self, sub_zero]
  let D := fun i => P * A i * (1 - P)
  have hgram : transfer (fun i => (D i)ᴴ) 1 = T - μ • P := by
    rw [← hgap]
    have oneSub : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, hPstar]
    simp only [T, D, transfer, Matrix.mul_one, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul, oneSub, hPstar,
      Matrix.mul_assoc, ← Matrix.mul_assoc P P, hPP]
  have htrace : Matrix.trace (J * transfer (fun i => (D i)ᴴ) 1) = 0 := by
    rw [hgram, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_mul_comm J T,
      ← transfer_adjoint A J P, hFix, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_mul_comm P J, sub_self]
  intro i
  have hd := zero_of_transfer_zero Matrix.PosDef.one hJ htrace i
  have hz : P * A i * (1 - P) = 0 := by
    simpa only [D, conjTranspose_conjTranspose, conjTranspose_zero] using
      congrArg Matrix.conjTranspose hd
  rw [Matrix.mul_sub, Matrix.mul_one, ← hAP] at hz
  exact sub_eq_zero.mp hz

/-- The `H`-orthogonal complement is invariant. The proof uses ordinary
orthogonality after a virtual change of coordinates with Gram matrix `H`. -/
theorem stationary_complement (A : I → Matrix K K ℂ) {J H : Matrix K K ℂ}
    {μ : ℂ} (hJ : J.PosDef) (hH : H.PosDef)
    (hL : transfer A J = μ • J) (hR : transfer (fun i => (A i)ᴴ) H = μ • H)
    (U : Submodule ℂ (K → ℂ)) (hinv : ∀ i x, x ∈ U → A i *ᵥ x ∈ U) :
    ∃ W : Submodule ℂ (K → ℂ), IsCompl U W ∧ ∀ i x, x ∈ W → A i *ᵥ x ∈ W := by
  classical
  let S := CFC.sqrt H
  have hs : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian.eq
  have hu : IsUnit S := (CFC.isUnit_sqrt_iff H hH.posSemidef.nonneg).2 hH.isUnit
  have gram : Sᴴ * S = H := by
    rw [hs]
    exact CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg
  have hdet := (Matrix.isUnit_iff_isUnit_det S).mp hu
  have hSI : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hdet
  have hIS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hdet
  let B := fun i => S * A i * S⁻¹
  have norm : (∑ i, (B i)ᴴ * B i) = μ • (1 : Matrix K K ℂ) := by
    have term (i : I) : (B i)ᴴ * B i = (S⁻¹)ᴴ * ((A i)ᴴ * H * A i) * S⁻¹ := by
      simp only [B, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← gram]
    have hsum : (∑ i, (A i)ᴴ * H * A i) = μ • H := by
      simpa only [transfer, Matrix.conjTranspose_conjTranspose] using hR
    have hstar : (S⁻¹)ᴴ * Sᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hSI, conjTranspose_one]
    simp_rw [term]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, ← gram, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_assoc, hstar, Matrix.one_mul, hSI]
  have fix : transfer B (S * J * Sᴴ) = μ • (S * J * Sᴴ) := by
    have eq (i : I) : B i * S = S * A i := by
      simp only [B, Matrix.mul_assoc, hIS, Matrix.mul_one]
    calc
      _ = ∑ i, (B i * S) * J * (B i * S)ᴴ := by
        simp only [transfer, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = S * transfer A J * Sᴴ := by
        simp only [eq, transfer, Matrix.conjTranspose_mul, Matrix.mul_sum,
          Matrix.sum_mul, Matrix.mul_assoc]
      _ = _ := by rw [hL, Matrix.mul_smul, Matrix.smul_mul]
  have pos : (S * J * Sᴴ).PosDef :=
    hJ.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr hu)
  let E := EuclideanSpace ℂ K
  let e : (K → ℂ) ≃ₗ[ℂ] E := (Matrix.toLinearEquiv' S hu.invertible).trans
    (WithLp.linearEquiv 2 ℂ (K → ℂ)).symm
  let p : Submodule ℂ E := U.map e.toLinearMap
  have heletter (i : I) (x : K → ℂ) :
      e (A i *ᵥ x) = Matrix.toEuclideanLin (B i) (e x) := by
    change WithLp.toLp 2 (S *ᵥ (A i *ᵥ x)) = WithLp.toLp 2 (B i *ᵥ (S *ᵥ x))
    simp only [B, Matrix.mulVec_mulVec, Matrix.mul_assoc, hIS, Matrix.mul_one]
  have inv (i : I) {v : E} (hv : v ∈ p) : Matrix.toEuclideanLin (B i) v ∈ p := by
    obtain ⟨x, hx, rfl⟩ := hv
    exact ⟨A i *ᵥ x, hinv i _ hx, heletter i x⟩
  let P := Matrix.toEuclideanLin.symm p.starProjection.toLinearMap
  have hPlin : Matrix.toEuclideanLin P = p.starProjection.toLinearMap :=
    Matrix.toEuclideanLin.apply_symm_apply _
  have hmul (X Y : Matrix K K ℂ) :
      Matrix.toEuclideanLin (X * Y) =
        (Matrix.toEuclideanLin X).comp (Matrix.toEuclideanLin Y) :=
    Matrix.toLpLin_mul_same 2 X Y
  have hP : IsStarProjection P :=
    (isStarProjection_starProjection (U := p)).map
      (A := EuclideanSpace ℂ K →L[ℂ] EuclideanSpace ℂ K)
      (B := Matrix K K ℂ) (Matrix.toEuclideanCLM (n := K) (𝕜 := ℂ)).symm.toStarAlgHom
  have hAP (i : I) : B i * P = P * B i * P := by
    apply Matrix.toEuclideanLin.injective
    rw [hmul (B i) P, hmul (P * B i) P, hmul P (B i), hPlin]
    apply LinearMap.ext
    intro x
    symm
    exact (Submodule.starProjection_eq_self_iff).2 (inv i (p.starProjection_apply_mem x))
  have hComm := stationary_commutes B pos fix norm hP hAP
  have hperp (i : I) {v : E} (hv : v ∈ pᗮ) : Matrix.toEuclideanLin (B i) v ∈ pᗮ := by
    have hv0 : p.starProjection v = 0 := by
      have hv' : v ∈ p.starProjection.toLinearMap.ker := by
        rw [Submodule.ker_starProjection]
        exact hv
      exact hv'
    have h := congrArg (fun X => Matrix.toEuclideanLin X v) (hComm i)
    simp only [hmul, hPlin, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hv0,
      map_zero] at h
    rw [← Submodule.ker_starProjection]
    exact h
  refine ⟨pᗮ.comap e.toLinearMap, ?_, ?_⟩
  · have hU : U = p.comap e.toLinearMap :=
      (Submodule.comap_map_eq_of_injective e.injective _).symm
    rw [hU]
    exact (Submodule.orderIsoMapComap e).symm.isCompl (Submodule.isCompl_orthogonal (K := p))
  · intro i x hx
    change e (A i *ᵥ x) ∈ pᗮ
    rw [heletter]
    exact hperp i hx

end ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility.MPO

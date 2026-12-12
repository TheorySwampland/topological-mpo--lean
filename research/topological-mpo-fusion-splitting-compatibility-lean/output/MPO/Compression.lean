/-
Portions copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors of the rank factorization: QICLean contributors.

The idempotent factorization below adapts QICLean at
3dd75e7331b4fd7d5473d3ab213692556afd15a6,
QICLean/Algebra/MatrixAlgebra/MatrixUnitFactorization.lean, lines 58–94.
The ambient index is arbitrary and the field is specialized to ℂ.
-/
module

public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Projection

/-!
# Cutting out the observable part of the virtual range

The range sum S and the common kernel N are taken on the original bond.
We project onto S along an arbitrary complement, then remove S ∩ N inside S.
Neither of these choices needs to be orthogonal. The resulting split
idempotent factors through a coordinate space of exactly its rank.
-/

@[expose] public section

namespace ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility.MPO

open Matrix Submodule
open scoped Matrix ComplexOrder

variable {I V K : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]

/-- Minimal port of QICLean's `Matrix.exists_rankFactorization_of_idempotent`. -/
theorem factor_idempotent (P : Matrix V V ℂ) (hP : P * P = P) :
    ∃ (W : Matrix V (Fin P.rank) ℂ) (H : Matrix (Fin P.rank) V ℂ),
      H * W = 1 ∧ W * H = P := by
  classical
  let f := P.mulVecLin
  let e : (Fin P.rank → ℂ) ≃ₗ[ℂ] LinearMap.range f :=
    (Module.finBasisOfFinrankEq ℂ (LinearMap.range f)
      (Matrix.finrank_range_mulVecLin P)).equivFun.symm
  let W := LinearMap.toMatrix' ((LinearMap.range f).subtype.comp e.toLinearMap)
  let H := LinearMap.toMatrix' (e.symm.toLinearMap.comp f.rangeRestrict)
  have hW (x : Fin P.rank → ℂ) : W *ᵥ x = (e x : V → ℂ) := by
    simp [W]
  have hH (x : V → ℂ) : e (H *ᵥ x) = f.rangeRestrict x := by
    simp [H]
  have hfix (x : LinearMap.range f) : f (x : V → ℂ) = x := by
    obtain ⟨y, hy⟩ := x.property
    change P *ᵥ (x : V → ℂ) = x
    rw [← hy]
    change P *ᵥ (P *ᵥ y) = P *ᵥ y
    rw [mulVec_mulVec, hP]
  refine ⟨W, H, ?_, ?_⟩
  · apply Matrix.ext_iff_mulVec.2
    intro x
    rw [← mulVec_mulVec, one_mulVec, hW]
    apply e.injective
    rw [hH]
    apply Subtype.ext
    exact hfix (e x)
  · apply Matrix.ext_iff_mulVec.2
    intro x
    rw [← mulVec_mulVec, hW, hH]
    rfl

/-- A cut inserts `g * f` between adjacent letters. The auxiliary projection
`Q` lets us close even a word of length one. The last two fields give
faithfulness of the compressed boundary forms. -/
structure Cut (C : I → Matrix V V ℂ) (K : Type) [Fintype K] [DecidableEq K] where
  f : Matrix K V ℂ
  g : Matrix V K ℂ
  Q : Matrix V V ℂ
  fg : f * g = 1
  image : ∀ i, Q * C i = C i
  keep : ∀ i, C i * (g * f) * Q = C i * Q
  left : ∀ x, (∀ i, (f * C i)ᴴ *ᵥ x = 0) → x = 0
  right : ∀ x, (∀ i, (C i * g) *ᵥ x = 0) → x = 0

/-- Equations (6)–(8). The projection onto S ∩ T along the discarded
directions works for any ambient complement T of S ∩ N. -/
theorem exists_cut (C : I → Matrix V V ℂ) : ∃ k : ℕ, Nonempty (Cut C (Fin k)) := by
  let S := ⨆ i, LinearMap.range (C i).mulVecLin
  let N := ⨅ i, LinearMap.ker (C i).mulVecLin
  have im (i : I) (x : V → ℂ) : C i *ᵥ x ∈ S :=
    (le_iSup (fun j => LinearMap.range (C j).mulVecLin) i)
      (LinearMap.mem_range_self _ x)
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl S
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl (S ⊓ N)
  let Q := LinearMap.toMatrix' (S.projection D hD)
  let P := LinearMap.toMatrix' ((T.projection (S ⊓ N) hT.symm).comp (S.projection D hD))
  have qS (x : V → ℂ) : Q *ᵥ x ∈ S := by
    simp only [Q, LinearMap.toMatrix'_mulVec]
    exact projection_apply_mem hD x
  have qfix {x : V → ℂ} (hx : x ∈ S) : Q *ᵥ x = x := by
    simpa only [Q, LinearMap.toMatrix'_mulVec] using projection_apply_of_mem_left hD hx
  have rem (x : V → ℂ) : Q *ᵥ x - P *ᵥ x ∈ S ⊓ N := by
    simpa only [Q, P, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply] using
      sub_projection_mem hT.symm (S.projection D hD x)
  have pS (x : V → ℂ) : P *ᵥ x ∈ S := by
    simpa using S.sub_mem (qS x) (rem x).1
  have pT (x : V → ℂ) : P *ᵥ x ∈ T := by
    simpa only [P, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply] using
      projection_apply_mem hT.symm (S.projection D hD x)
  have pp : P * P = P := by
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    rw [← mulVec_mulVec]
    change LinearMap.toMatrix' _ *ᵥ (P *ᵥ x) = P *ᵥ x
    rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply,
      projection_apply_of_mem_left hD (pS x), projection_apply_of_mem_left hT.symm (pT x)]
  obtain ⟨g, f, fg, gf⟩ := factor_idempotent P pp
  have pg (x : Fin P.rank → ℂ) : P *ᵥ (g *ᵥ x) = g *ᵥ x := by
    have h := congrArg (fun M : Matrix V V ℂ => M * g) gf
    simp only [Matrix.mul_assoc, fg, Matrix.mul_one] at h
    rw [mulVec_mulVec, ← h]
  have gs (x : Fin P.rank → ℂ) : g *ᵥ x ∈ S := pg x ▸ pS (g *ᵥ x)
  have gt (x : Fin P.rank → ℂ) : g *ᵥ x ∈ T := pg x ▸ pT (g *ᵥ x)
  have qC (i : I) : Q * C i = C i := by
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    rw [← mulVec_mulVec, qfix (im i x)]
  refine ⟨P.rank, ⟨⟨f, g, Q, fg, qC, ?_, ?_, ?_⟩⟩⟩
  · intro i
    rw [gf]
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    have h := (Submodule.mem_iInf _).mp (rem (Q *ᵥ x)).2 i
    change C i *ᵥ (Q *ᵥ (Q *ᵥ x) - P *ᵥ (Q *ᵥ x)) = 0 at h
    rw [qfix (qS x), Matrix.mulVec_sub, sub_eq_zero] at h
    simpa only [mulVec_mulVec, Matrix.mul_assoc] using h.symm
  · intro x hx
    have orth (y : V → ℂ) (hy : y ∈ S) : star x ⬝ᵥ (f *ᵥ y) = 0 := by
      refine Submodule.iSup_induction (fun i => (C i).mulVecLin.range)
        (motive := fun z => star x ⬝ᵥ (f *ᵥ z) = 0) hy ?_ (by simp) ?_
      · intro i y hy
        obtain ⟨v, rfl⟩ := hy
        change star x ⬝ᵥ (f *ᵥ (C i *ᵥ v)) = 0
        rw [mulVec_mulVec, dotProduct_mulVec]
        have ht := congrArg star (hx i)
        rw [star_mulVec, conjTranspose_conjTranspose, star_zero] at ht
        rw [ht, zero_dotProduct]
      · intro a b ha hb
        rw [Matrix.mulVec_add, dotProduct_add, ha, hb, add_zero]
    have h := orth _ (gs x)
    rw [mulVec_mulVec, fg, one_mulVec] at h
    exact dotProduct_star_self_eq_zero.mp h
  · intro x hx
    have hN : g *ᵥ x ∈ N := by
      refine (Submodule.mem_iInf _).mpr fun i => ?_
      change C i *ᵥ (g *ᵥ x) = 0
      rw [mulVec_mulVec, hx i]
    have hz := Submodule.disjoint_def.mp hT.disjoint _ ⟨gs x, hN⟩ (gt x)
    simpa only [mulVec_mulVec, fg, one_mulVec, mulVec_zero] using
      congrArg (fun y => f *ᵥ y) hz

end ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility.MPO

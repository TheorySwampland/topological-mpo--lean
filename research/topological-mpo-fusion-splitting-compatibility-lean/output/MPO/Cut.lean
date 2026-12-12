module

public import MPO.Compression
public import MPO.Metric.Boundary
public import MPO.Product.Block

/-!
# Word traces and stationary forms on a cut

Only the insertion between two letters survives compression on the original
bond. For traces we may close this insertion around the end of the word.
The dual calculation uses the given right boundary and reverses the order
of the two free indices.
-/

@[expose] public section

namespace ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility.MPO

open scoped Matrix ComplexOrder
open Matrix MPO.Metric

variable {I V K : Type} [Fintype V] [Fintype K]

namespace Cut

variable [DecidableEq K] {C : I → Matrix V V ℂ} (c : Cut C K)

/-- The letters on the reduced bond. -/
noncomputable def letter (i : I) : Matrix K K ℂ := c.f * C i * c.g

/-- Equation (6). -/
theorem insert (i j : I) : C i * (c.g * c.f) * C j = C i * C j := by
  simpa only [Matrix.mul_assoc, c.image] using
    congrArg (fun M => M * C j) (c.keep i)

/-- Equation (12), fusion side. -/
theorem fusion (i j : I) : c.f * C i * C j = c.letter i * c.f * C j := by
  simpa only [letter, Matrix.mul_assoc] using
    congrArg (fun M => c.f * M) (c.insert i j).symm

/-- Equation (12), splitting side. -/
theorem splitting (i j : I) : C i * C j * c.g = C i * c.g * c.letter j := by
  simpa only [letter, Matrix.mul_assoc] using
    congrArg (fun M => M * c.g) (c.insert i j).symm

/-- The split maps also extract the empty word on the reduced bond. -/
theorem extract [DecidableEq V] (w : List I) :
    c.f * (w.map C).prod * c.g = (w.map c.letter).prod := by
  induction w with
  | nil => simpa using c.fg
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← ih]
    cases w with
    | nil => simp [letter, c.fg]
    | cons j w =>
      simpa only [List.map_cons, List.prod_cons, Matrix.mul_assoc] using
        congrArg (fun M => M * (w.map C).prod * c.g) (c.fusion i j)

/-- Equation (11). The auxiliary projection onto S justifies closure of
one letter without assuming equality of the two ambient dimensions. -/
theorem trace_word [DecidableEq V] (w : List I) (hw : w ≠ []) :
    (w.map c.letter).prod.trace = (w.map C).prod.trace := by
  have hQ : c.Q * (w.map C).prod = (w.map C).prod := by
    cases w with
    | nil => contradiction
    | cons i w => rw [List.map_cons, List.prod_cons, ← Matrix.mul_assoc, c.image]
  have hP : (w.map C).prod * (c.g * c.f) * c.Q = (w.map C).prod * c.Q := by
    clear hQ
    induction w with
    | nil => contradiction
    | cons i w ih =>
      cases w with
      | nil => simpa using c.keep i
      | cons j w =>
        simpa only [List.map_cons, List.prod_cons, Matrix.mul_assoc] using
          congrArg (fun M => C i * M) (ih (List.cons_ne_nil _ _))
  rw [← c.extract, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  calc
    _ = ((w.map C).prod * (c.g * c.f) * c.Q).trace := by
      rw [Matrix.trace_mul_comm _ c.Q, ← Matrix.mul_assoc c.Q, hQ]
    _ = _ := by rw [hP, Matrix.trace_mul_comm, hQ]

end Cut

/-- Strict positivity of a Kraus sum is detected by the common kernel
of the adjoint family. No one summand needs to be invertible. -/
theorem transfer_pd [Fintype I] (A : I → Matrix K V ℂ) {L : Matrix V V ℂ}
    (hL : L.PosDef) (hk : ∀ x, (∀ i, (A i)ᴴ *ᵥ x = 0) → x = 0) :
    (transfer A L).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨(Matrix.posSemidef_sum _ fun _ _ =>
    hL.posSemidef.mul_mul_conjTranspose_same _).isHermitian, ?_⟩
  intro x hx
  have hn : ∃ i, (A i)ᴴ *ᵥ x ≠ 0 := by
    by_contra! h
    exact hx (hk _ h)
  obtain ⟨i, hi⟩ := hn
  rw [transfer, Matrix.sum_mulVec, dotProduct_sum]
  have ident (j : I) : star x ⬝ᵥ (A j * L * (A j)ᴴ) *ᵥ x =
      star ((A j)ᴴ *ᵥ x) ⬝ᵥ L *ᵥ ((A j)ᴴ *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  simp_rw [ident]
  exact Finset.sum_pos' (fun j _ => hL.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨i, Finset.mem_univ _, hL.dotProduct_mulVec_pos hi⟩

section Tensor

variable {P : Type} [Fintype P] [DecidableEq P]

/-- Open variables in the physical basis, paired to make one letter. -/
abbrev letters {D : Type} (C : Tensor P D) (p : P × P) := C p.1 p.2

/-- A variant of (19) which also works for the possibly reducible core. -/
theorem stationary_left (C : Tensor P V) (A : Tensor P K) (L : Matrix V V ℂ)
    (f : Matrix K V ℂ) (hC : Detaches (fromLeft C) L)
    (hb : ∀ i j k l, f * C k l * C i j = A k l * f * C i j) :
    transfer (letters A) (boundary C L f) = (Fintype.card P : ℂ) • boundary C L f := by
  rw [← sum_fromLeft]
  simp_rw [transport_sum C A L f hC hb]
  simp only [boundary, Finset.smul_sum, Matrix.mul_sum, Matrix.sum_mul]

/-- Equations (9)–(10) for a cut. The positive input matrices need not be
fixed by the composite transfer map. -/
theorem Cut.stationary [DecidableEq K] {C : Tensor P V} (c : Cut (letters C) K)
    {L R : Matrix V V ℂ} (hL : L.PosDef) (hR : R.PosDef)
    (hCL : Detaches (fromLeft C) L) (hCR : Detaches (fromRight C) R) :
    ∃ J H : Matrix K K ℂ, J.PosDef ∧ H.PosDef ∧
      transfer c.letter J = (Fintype.card P : ℂ) • J ∧
      transfer (fun i => (c.letter i)ᴴ) H = (Fintype.card P : ℂ) • H := by
  let A : Tensor P K := fun i j => c.letter (i,j)
  refine ⟨boundary C L c.f, boundary (reflect C) R c.gᴴ, ?_, ?_, ?_, ?_⟩
  · rw [boundary_transfer]
    exact transfer_pd _ hL c.left
  · rw [boundary_transfer]
    apply transfer_pd _ hR
    simpa only [reflect, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      letters] using c.right
  · exact stationary_left C A L c.f hCL fun i j k l => c.fusion (k,l) (i,j)
  · refine stationary_left (reflect C) (reflect A) R c.gᴴ (reflect_detaches hCR) ?_
    intro i j k l
    simpa only [reflect, A, letters, Matrix.conjTranspose_mul, Matrix.mul_assoc] using
      congrArg Matrix.conjTranspose (c.splitting (i,j) (k,l))

end Tensor

end ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility.MPO

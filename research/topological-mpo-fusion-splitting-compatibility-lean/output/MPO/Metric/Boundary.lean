module

public import MPO.Metric.Perron

/-! # Transport of one boundary through a broken zipper

The virtual map is applied only after the first contraction. The reversed
physical slots use the same sum over the diagonal, hence the same constant.
-/

@[expose] public section

namespace ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility.MPO.Metric

open scoped Matrix ComplexOrder

variable {P V W : Type} [Fintype P] [Fintype V] [Fintype W]

/-- The left member of (18), formed before any Perron normalization. -/
noncomputable def boundary (C : Tensor P W) (L : Matrix W W ℂ) (f : Matrix V W ℂ) :
    Matrix V V ℂ :=
  f * (∑ j, fromLeft C j j L) * fᴴ

omit [Fintype V] in
theorem boundary_swap (C : Tensor P W) (L : Matrix W W ℂ) (f : Matrix V W ℂ) :
    boundary (Function.swap C) L f = boundary C L f := by
  unfold boundary fromLeft
  rw [Finset.sum_comm]

omit [Fintype V] in
theorem boundary_transfer (C : Tensor P W) (L : Matrix W W ℂ) (f : Matrix V W ℂ) :
    boundary C L f = transfer (fun p : P × P => f * C p.1 p.2) L := by
  unfold boundary transfer fromLeft
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem sum_fromLeft (B : Tensor P V) (L : Matrix V V ℂ) :
    (∑ j, fromLeft B j j L) = transfer (fun p : P × P => B p.1 p.2) L := by
  unfold fromLeft transfer
  rw [Fintype.sum_prod_type, Finset.sum_comm]

theorem sum_fromRight (B : Tensor P V) (R : Matrix V V ℂ) :
    (∑ j, fromRight B j j R) = transfer (fun p : P × P => (B p.1 p.2)ᴴ) R := by
  unfold fromRight transfer
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.conjTranspose_conjTranspose]

/-- The first equality of (21), before summing the inner physical input. -/
theorem transport (C : Tensor P W) (B : Tensor P V) (L : Matrix W W ℂ) (f : Matrix V W ℂ)
    (hb : ∀ i j k l, f * C k l * C i j = B k l * f * C i j) (a j k : P) :
    fromLeft B j k (f * fromLeft C a a L * fᴴ) =
      f * fromLeft C j k (fromLeft C a a L) * fᴴ := by
  simp only [fromLeft, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
  calc
    _ = (B i j * f * C t a) * L * (B i k * f * C t a)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (f * C i j * C t a) * L * (f * C i k * C t a)ᴴ := by rw [hb, hb]
    _ = _ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- In (21) only the inner site is detached. Both external indices stay free. -/
theorem transport_sum [DecidableEq P] (C : Tensor P W) (B : Tensor P V) (L : Matrix W W ℂ)
    (f : Matrix V W ℂ) (hC : Detaches (fromLeft C) L)
    (hb : ∀ i j k l, f * C k l * C i j = B k l * f * C i j) (j k : P) :
    fromLeft B j k (boundary C L f) =
      (Fintype.card P : ℂ) • (f * fromLeft C j k L * fᴴ) := by
  calc
    _ = ∑ a, fromLeft B j k (f * fromLeft C a a L * fᴴ) := by
      simp only [boundary, fromLeft, Matrix.mul_sum, Matrix.sum_mul]
      exact Finset.sum_comm
    _ = ∑ _ : P, f * fromLeft C j k L * fᴴ := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [transport C B L f hb, hC, ite_eq_left rfl]
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]

/-- Given a Perron multiple for (18), (21) yields one open-index identity. -/
theorem transport_ray [DecidableEq P] [Nonempty P] (C : Tensor P W) (B : Tensor P V)
    (L : Matrix W W ℂ) (Lz : Matrix V V ℂ) (f : Matrix V W ℂ) (hC : Detaches (fromLeft C) L)
    (hb : ∀ i j k l, f * C k l * C i j = B k l * f * C i j)
    {c : ℂ} (hc : boundary C L f = c • Lz) (j k : P) :
    f * fromLeft C j k L * fᴴ = (c / (Fintype.card P : ℂ)) • fromLeft B j k Lz := by
  have hd : (Fintype.card P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply smul_right_injective _ hd
  dsimp only
  rw [← transport_sum C B L f hC hb, hc, smul_smul, mul_div_cancel₀ _ hd]
  simp only [fromLeft, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

omit [Fintype P] [Fintype V] in
theorem extracted_nonzero [Nonempty V] (C : Tensor P W) (B : Tensor P V)
    (f : Matrix V W ℂ) (g : Matrix W V ℂ)
    (hspan : Submodule.span ℂ (Set.range (fun p : P × P => B p.1 p.2)) = ⊤)
    (hext : ∀ i j, f * C i j * g = B i j) : ∃ p : P × P, f * C p.1 p.2 ≠ 0 := by
  by_contra! h
  have hz : Submodule.span ℂ (Set.range (fun p : P × P => B p.1 p.2)) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p, rfl⟩
    change B p.1 p.2 ∈ (⊥ : Submodule ℂ (Matrix V V ℂ))
    rw [Submodule.mem_bot, ← hext, h p, Matrix.zero_mul]
  exact top_ne_bot (le_bot_iff.mp (hspan ▸ hz))

/-- Equations (18)–(20). The scalar is the ratio of traces, so for the
trace-one representative it is precisely the trace of (18). -/
theorem boundary_ray [DecidableEq P] [DecidableEq V] [Nonempty V]
    (C : Tensor P W) (B : Tensor P V) (L : Matrix W W ℂ) (Lz Rz : Matrix V V ℂ)
    (f : Matrix V W ℂ) (g : Matrix W V ℂ) (hL : L.PosDef) (hLz : Lz.PosDef) (hRz : Rz.PosDef)
    (hspan : Submodule.span ℂ (Set.range (fun p : P × P => B p.1 p.2)) = ⊤)
    (μ : ℂ) (hμL : (∑ j, fromLeft B j j Lz) = μ • Lz)
    (hμR : (∑ j, fromRight B j j Rz) = μ • Rz)
    (hC : Detaches (fromLeft C) L) (hext : ∀ i j, f * C i j * g = B i j)
    (hb : ∀ i j k l, f * C k l * C i j = B k l * f * C i j) :
    (Fintype.card P : ℂ) = μ ∧ (boundary C L f).PosDef ∧
      0 < (boundary C L f).trace / Lz.trace ∧
      boundary C L f = ((boundary C L f).trace / Lz.trace) • Lz := by
  have hG : (boundary C L f).IsHermitian := by
    rw [boundary_transfer, transfer]
    exact (Matrix.posSemidef_sum _ fun _ _ => hL.posSemidef.mul_mul_conjTranspose_same _).isHermitian
  have ht : 0 < (Rz * boundary C L f).trace := by
    rw [boundary_transfer]
    exact transfer_pos hL hRz (extracted_nonzero C B f g hspan hext)
  have hν : (∑ j, fromLeft B j j (boundary C L f)) = (Fintype.card P : ℂ) • boundary C L f := by
    simp_rw [transport_sum C B L f hC hb]
    simp only [boundary, Finset.smul_sum, Matrix.mul_sum, Matrix.sum_mul]
  rw [sum_fromLeft] at hν hμL
  rw [sum_fromRight] at hμR
  obtain ⟨he, c, hc, hGc⟩ := perron_ray _ hspan hLz hRz hG ht hμL hμR hν
  have heq : (boundary C L f).trace / Lz.trace = c := by
    rw [hGc, Matrix.trace_smul, smul_eq_mul, mul_div_cancel_right₀ _ hLz.trace_pos.ne']
  rw [heq]
  exact ⟨he, hGc.symm ▸ hLz.smul hc, hc, hGc⟩

end ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility.MPO.Metric

module

public import MPO.Metric.Boundary
import MPO.Product.Block

/-! # The four open-index identities for one labelled channel

The right contraction is the left contraction for the adjoint family with
the two free indices reversed. Neither a topological condition on the channel
nor an adjoint relationship between the two maps is used.
-/

@[expose] public section

namespace ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility.MPO

open scoped Matrix ComplexOrder
namespace Metric

/-- Both physical orientations at the left boundary use the same multiple. -/
theorem left_values {P V W : Type} [Fintype P] [DecidableEq P] [Nonempty P]
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype W]
    (C : Tensor P W) (B : Tensor P V) (L : Matrix W W ℂ) (Lz Rz : Matrix V V ℂ)
    (f : Matrix V W ℂ) (g : Matrix W V ℂ)
    (hL : L.PosDef) (hLz : Lz.PosDef) (hRz : Rz.PosDef)
    (hspan : Submodule.span ℂ (Set.range (fun p : P × P => B p.1 p.2)) = ⊤)
    (μ : ℂ) (hμL : (∑ j, fromLeft B j j Lz) = μ • Lz)
    (hμR : (∑ j, fromRight B j j Rz) = μ • Rz)
    (hCL : Detaches (fromLeft C) L) (hCL' : Detaches (fromLeft (Function.swap C)) L)
    (hext : ∀ i j, f * C i j * g = B i j)
    (hb : ∀ i j k l, f * C k l * C i j = B k l * f * C i j) :
    let a := (boundary C L f).trace / Lz.trace / (Fintype.card P : ℂ)
    0 < a ∧ ∀ j k,
      f * fromLeft C j k L * fᴴ = a • fromLeft B j k Lz ∧
      f * fromLeft (Function.swap C) j k L * fᴴ = a • fromLeft (Function.swap B) j k Lz := by
  obtain ⟨_, _, hc, hGc⟩ := boundary_ray C B L Lz Rz f g hL hLz hRz hspan μ hμL hμR hCL hext hb
  refine ⟨div_pos hc (Nat.cast_pos.mpr Fintype.card_pos), fun j k =>
    ⟨transport_ray C B L Lz f hCL hb hGc j k, ?_⟩⟩
  exact transport_ray (Function.swap C) (Function.swap B) L Lz f hCL'
    (fun i j k l => hb j i l k) ((boundary_swap C L f).trans hGc) j k

theorem span_adjoint {P V : Type} (B : Tensor P V)
    (hspan : Submodule.span ℂ (Set.range (fun p : P × P => B p.1 p.2)) = ⊤) :
    Submodule.span ℂ (Set.range (fun p : P × P => (B p.1 p.2)ᴴ)) = ⊤ := by
  let e := Matrix.conjTransposeLinearEquiv V V ℂ ℂ
  have h := congrArg (Submodule.map e.toLinearMap) hspan
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top,
    LinearMap.range_eq_top.mpr e.surjective] at h
  exact h

end Metric

/-- Formula (23) and all four open-index equalities. For the prescribed
trace-one Perron representatives, the two denominators involving their
traces reduce to one. Positivity uses the real-axis order on `ℂ`. -/
theorem metric_values {P V W : Type} [Fintype P] [DecidableEq P] [Nonempty P]
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype W]
    (C : Tensor P W) (B : Tensor P V) (L R : Matrix W W ℂ) (Lz Rz : Matrix V V ℂ)
    (f : Matrix V W ℂ) (g : Matrix W V ℂ)
    (hL : L.PosDef) (hR : R.PosDef) (hLz : Lz.PosDef) (hRz : Rz.PosDef)
    (hspan : Submodule.span ℂ (Set.range (fun p : P × P => B p.1 p.2)) = ⊤)
    (μ : ℂ) (hμL : (∑ j, fromLeft B j j Lz) = μ • Lz)
    (hμR : (∑ j, fromRight B j j Rz) = μ • Rz)
    (hCL : Detaches (fromLeft C) L) (hCR : Detaches (fromRight C) R)
    (hCL' : Detaches (fromLeft (Function.swap C)) L)
    (hCR' : Detaches (fromRight (Function.swap C)) R)
    (hext : ∀ i j, f * C i j * g = B i j) (hb : BrokenZipper C B f g) :
    let aL := (f * (∑ j, fromLeft C j j L) * fᴴ).trace / Lz.trace / (Fintype.card P : ℂ)
    let aR := (gᴴ * (∑ j, fromRight C j j R) * g).trace / Rz.trace / (Fintype.card P : ℂ)
    0 < aL ∧ 0 < aR ∧ ∀ j k,
      f * fromLeft C j k L * fᴴ = aL • fromLeft B j k Lz ∧
      gᴴ * fromRight C j k R * g = aR • fromRight B j k Rz ∧
      f * fromLeft (Function.swap C) j k L * fᴴ = aL • fromLeft (Function.swap B) j k Lz ∧
      gᴴ * fromRight (Function.swap C) j k R * g = aR • fromRight (Function.swap B) j k Rz := by
  have hl := Metric.left_values C B L Lz Rz f g hL hLz hRz hspan μ hμL hμR hCL hCL' hext
    (fun i j k l => (hb i j k l).1)
  have hr := Metric.left_values (reflect C) (reflect B) R Rz Lz gᴴ fᴴ hR hRz hLz
    (Metric.span_adjoint B hspan) μ
    (by simpa only [reflect_contract] using hμR)
    (by simpa only [fromRight, fromLeft, reflect, Matrix.conjTranspose_conjTranspose] using hμL)
    (reflect_detaches hCR) (reflect_detaches hCR')
    (fun i j => by
      simpa only [reflect, Matrix.conjTranspose_mul, Matrix.mul_assoc] using
        congrArg Matrix.conjTranspose (hext i j))
    (fun i j k l => by
      simpa only [reflect, Matrix.conjTranspose_mul, Matrix.mul_assoc] using
        congrArg Matrix.conjTranspose (hb k l i j).2)
  have hswap {T : Type} (A : Tensor P T) :
      Function.swap (reflect A) = reflect (Function.swap A) := rfl
  simp only [Metric.boundary, hswap, reflect_contract, Matrix.conjTranspose_conjTranspose] at hr
  exact ⟨hl.1, hr.1, fun j k => ⟨(hl.2 j k).1, (hr.2 k j).1, (hl.2 j k).2, (hr.2 k j).2⟩⟩

/-- The same maps and the same two units work in both V.5 and V.6. -/
theorem metric {P V W : Type} [Fintype P] [DecidableEq P] [Nonempty P]
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype W] [DecidableEq W]
    (C : Tensor P W) (B : Tensor P V) (L R : Matrix W W ℂ) (Lz Rz : Matrix V V ℂ)
    (f : Matrix V W ℂ) (g : Matrix W V ℂ)
    (hL : L.PosDef) (hR : R.PosDef) (hLz : Lz.PosDef) (hRz : Rz.PosDef)
    (hspan : Submodule.span ℂ (Set.range (fun p : P × P => B p.1 p.2)) = ⊤)
    (μ : ℂ) (hμL : (∑ j, fromLeft B j j Lz) = μ • Lz)
    (hμR : (∑ j, fromRight B j j Rz) = μ • Rz)
    (hCL : Detaches (fromLeft C) L) (hCR : Detaches (fromRight C) R)
    (hCL' : Detaches (fromLeft (Function.swap C)) L)
    (hCR' : Detaches (fromRight (Function.swap C)) R)
    (hext : ∀ i j, f * C i j * g = B i j) (hb : BrokenZipper C B f g) :
    TwoSidedZipper C B L R Lz Rz f g := by
  obtain ⟨hl, hr, h⟩ := metric_values C B L R Lz Rz f g hL hR hLz hRz hspan μ hμL hμR
    hCL hCR hCL' hCR' hext hb
  exact ⟨Units.mk0 _ hl.ne', Units.mk0 _ hr.ne', Units.mk0 _ hl.ne', Units.mk0 _ hr.ne', h⟩

end ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility.MPO


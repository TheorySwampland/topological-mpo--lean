/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors

The word lemma adapts Kraus.evalWord_block from LionSR/QICLean,
3dd75e7331b4fd7d5473d3ab213692556afd15a6, QICLean/Kraus/Blocking.lean,
lines 56–60. Atlas 111 indexes each physical site by a pair and multiplies
from right to left. The block letters are reversed before concatenation.
-/
module

public import MPO.Product.Block

/-!
# Transport of the periodic identity and Perron equations

Use only nonempty words for the periodic identity. In the transfer equations
the eigenvalue squares while the boundary matrices stay unchanged.
-/

namespace ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility.MPO

variable {P V : Type} [Fintype V] [DecidableEq V]

/-- Concatenate the sites in matrix multiplication order. -/
private def sites {b : ℕ} (w : List ((Fin b → P) × (Fin b → P))) : List (P × P) :=
  w.flatMap fun p => (List.ofFn fun i => (p.1 i, p.2 i)).reverse

private theorem block_word (A : Tensor P V) {b : ℕ}
    (w : List ((Fin b → P) × (Fin b → P))) :
    (w.map (fun p => block A b p.1 p.2)).prod =
      ((sites w).map (fun p => A p.1 p.2)).prod := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rw [List.map_cons, List.prod_cons, ih]
    simp only [sites, List.flatMap_cons, List.map_append, List.prod_append,
      List.map_reverse, List.map_ofFn]
    rfl

private theorem block_of_list (A : Tensor P V) (w : List (P × P)) :
    block A w.reverse.length (fun i => (w.reverse.get i).1) (fun i => (w.reverse.get i).2) =
      (w.map (fun p => A p.1 p.2)).prod := by
  change (List.ofFn ((fun p : P × P => A p.1 p.2) ∘ w.reverse.get)).reverse.prod = _
  rw [← List.map_ofFn, List.ofFn_get, List.map_reverse, List.reverse_reverse]

/-- V.1 for every positive word of pairs, keeping each channel label. -/
public theorem periodic_two {P W S : Type} [Fintype W] [DecidableEq W] [Fintype S]
    {dim : S → ℕ} (C : Tensor P W) (Z : (z : S) → Tensor P (Fin (dim z)))
    (h : ∀ n, 0 < n → ∀ i j, (block C n i j).trace = ∑ z, (block (Z z) n i j).trace)
    (w : List ((Fin 2 → P) × (Fin 2 → P))) (hw : w ≠ []) :
    (w.map (fun p => block C 2 p.1 p.2)).prod.trace =
      ∑ z, (w.map (fun p => block (Z z) 2 p.1 p.2)).prod.trace := by
  have hlen : 0 < (sites w).reverse.length := by
    cases w with
    | nil => contradiction
    | cons p w => simp [sites, List.ofFn_succ]
  simpa only [block_of_list, block_word] using
    h _ hlen (fun i => ((sites w).reverse.get i).1) (fun i => ((sites w).reverse.get i).2)

variable [Fintype P]

omit [DecidableEq V] in
private theorem eigen_twice (A : Tensor P V) (L : Matrix V V ℂ) (ρ : ℂ)
    (h : (∑ j, fromLeft A j j L) = ρ • L) :
    (∑ i, ∑ j, fromLeft A i i (fromLeft A j j L)) = ρ ^ 2 • L := by
  simp_rw [← fromLeft_sum_boundary, h]
  conv_rhs => rw [pow_two, mul_smul, ← h]
  simp only [fromLeft, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- Both eigenmatrix equations survive two-site blocking with eigenvalue squared. -/
public theorem eigen_two (A : Tensor P V) (L R : Matrix V V ℂ) (ρ : ℂ)
    (hL : (∑ j, fromLeft A j j L) = ρ • L)
    (hR : (∑ j, fromRight A j j R) = ρ • R) :
    (∑ j, fromLeft (block A 2) j j L) = ρ ^ 2 • L ∧
    (∑ j, fromRight (block A 2) j j R) = ρ ^ 2 • R := by
  constructor
  · rw [← (finTwoArrowEquiv P).symm.sum_comp, Fintype.sum_prod_type_right]
    simp only [fromLeft_block_pair]
    exact eigen_twice A L ρ hL
  · rw [← (finTwoArrowEquiv P).symm.sum_comp, Fintype.sum_prod_type]
    simp only [fromRight_block_pair]
    have h := eigen_twice (reflect A) R ρ (by simpa only [reflect_contract] using hR)
    simp only [reflect_contract] at h
    exact h

/-- Use the original trace-one representatives of the supplied channel. -/
public theorem perron_two {P V : Type} [Fintype P] [Fintype V] [DecidableEq V]
    (Z : InjectiveTensor P V) :
    ∃ μ : ℂ, (∑ j, fromLeft (block Z.tensor 2) j j Z.leftBoundary) = μ • Z.leftBoundary ∧
      (∑ j, fromRight (block Z.tensor 2) j j Z.rightBoundary) = μ • Z.rightBoundary := by
  obtain ⟨ρ, _, hL, hR, _⟩ := Z.perron.2.2.2.2
  exact ⟨(ρ : ℂ) ^ 2, eigen_two _ _ _ _ hL hR⟩

end ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility.MPO

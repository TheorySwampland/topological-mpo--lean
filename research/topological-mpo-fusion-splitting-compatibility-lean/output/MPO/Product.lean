module

public import MPO.Product.Block
public import ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility.Definition

/-!
# Two-site detachment for a stacked tensor

Lemma 1 of the manuscript. A contraction through two adjacent sites of the stack
passes the first site through the outer layer. At the third site the inner layer
can detach it. Applying this twice yields all four relations for two-site blocks.

The bilinear product below handles both orders of the Kronecker factors. This
keeps the original virtual ordering even when summing physical inputs.
-/

namespace ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility.MPO

open scoped Kronecker Matrix
open Matrix

variable {P V W T : Type} [Fintype P]
  [Fintype V] [Fintype W] [Fintype T]

private theorem contract_zero (A : Tensor P V) (i j : P) :
    fromLeft A i j 0 = 0 := by
  simp [fromLeft]

/-- Both choices of the physical end of a two-site block. -/
private theorem detach_pair [DecidableEq P] (A : Tensor P V) (L : Matrix V V ℂ)
    (step : ∀ i j u v s t,
      fromLeft A s t (fromLeft A u v (fromLeft A i j L)) =
        if i = j then fromLeft A s t (fromLeft A u v L) else 0)
    (p q : Fin 2) (order : ∀ i j : Fin 2 → P, i = j ↔ i p = j p ∧ i q = j q)
    (i j u v : Fin 2 → P) :
    fromLeft A (u q) (v q) (fromLeft A (u p) (v p)
      (fromLeft A (i q) (j q) (fromLeft A (i p) (j p) L))) =
      if i = j then fromLeft A (u q) (v q) (fromLeft A (u p) (v p) L) else 0 := by
  rw [step (i p) (j p)]
  simp only [order i j]
  by_cases h : i p = j p
  · simp only [h, ite_true, true_and, step]
  · simp only [h, false_and, ite_false, contract_zero]

section Layer

variable (X : Tensor P V) (Y : Tensor P W) (C : Tensor P T)
    (G : Matrix V V ℂ →ₗ[ℂ] Matrix W W ℂ →ₗ[ℂ] Matrix T T ℂ)
    (hmul : ∀ x x' y y', G (x * x') (y * y') = G x y * G x' y')
    (hstar : ∀ x y, (G x y)ᴴ = G xᴴ yᴴ)
    (hC : ∀ i j, C i j = ∑ a, G (X i a) (Y a j))

include hmul hstar hC

/-- Expand one contraction first in the intermediate physical labels. -/
private theorem expand_stack (i j : P) (M : Matrix V V ℂ) (N : Matrix W W ℂ) :
    fromLeft C i j (G M N) =
      ∑ a, ∑ b, G (fromLeft X a b M) (Y a i * N * (Y b j)ᴴ) := by
  simp only [fromLeft, hC, conjTranspose_sum, Matrix.sum_mul, hstar]
  simp only [Matrix.mul_sum, ← hmul, LinearMap.map_sum₂]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]

/-- The earlier physical pair has been propagated solely through Y.
The outer X contraction carries just the later site. -/
private theorem pass_site [DecidableEq P] {L : Matrix V V ℂ} (hX : Detaches (fromLeft X) L)
    (i j u v : P) (N : Matrix W W ℂ) :
    fromLeft C u v (fromLeft C i j (G L N)) =
      fromLeft C u v (G L (fromLeft Y i j N)) := by
  have expand := expand_stack X Y C G hmul hstar hC
  have collapse (a b : P) (M : Matrix W W ℂ) :
      fromLeft C u v (G (fromLeft X a b L) M) =
        if a = b then fromLeft C u v (G L M) else 0 := by
    rw [expand, expand u v L]
    by_cases hab : a = b
    · simp only [hX a b, ite_eq_left hab]
    · simp only [hX a b, ite_eq_right hab, map_zero, LinearMap.zero_apply, Finset.sum_const_zero]
  rw [expand i j]
  simp only [fromLeft_sum_boundary, collapse, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  conv in fromLeft Y i j N => unfold fromLeft
  rw [map_sum, fromLeft_sum_boundary]

/-- The first of three sites detaches from the product, even if the product
itself has a degenerate transfer operator. -/
private theorem detach_three [DecidableEq P] {L : Matrix V V ℂ} {M : Matrix W W ℂ}
    (hX : Detaches (fromLeft X) L) (hY : Detaches (fromLeft Y) M)
    (i j u v s t : P) :
    fromLeft C s t (fromLeft C u v (fromLeft C i j (G L M))) =
      if i = j then fromLeft C s t (fromLeft C u v (G L M)) else 0 := by
  have step := pass_site X Y C G hmul hstar hC hX
  rw [step i j, step u v, hY i j]
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left h, step u v]
  · rw [ite_eq_right h, ite_eq_right h, map_zero, contract_zero]

/-- Left and reflected right contractions propagate in opposite orders. -/
private theorem detach_blocks [DecidableEq P] [DecidableEq T]
    {L R : Matrix V V ℂ} {L' R' : Matrix W W ℂ}
    (hL : Detaches (fromLeft X) L) (hR : Detaches (fromRight X) R)
    (hL' : Detaches (fromLeft Y) L') (hR' : Detaches (fromRight Y) R') :
    Detaches (fromLeft (block C 2)) (G L L') ∧
    Detaches (fromRight (block C 2)) (G R R') := by
  constructor
  · intro i j u v
    simp only [fromLeft_block_pair]
    exact detach_pair C _ (detach_three X Y C G hmul hstar hC hL hL') 0 1
      (fun i j => by rw [funext_iff, Fin.forall_fin_two]) i j u v
  · have hC' (i j) : reflect C i j = ∑ a, G (reflect X i a) (reflect Y a j) := by
      simp only [reflect, hC, conjTranspose_sum, hstar]
    have step := detach_three _ _ _ G hmul hstar hC'
      (reflect_detaches hR) (reflect_detaches hR')
    intro i j u v
    simp only [fromRight_block_pair]
    simpa only [reflect_contract, eq_comm (a := j) (b := i)] using
      detach_pair _ _ step 1 0
        (fun i j => by rw [funext_iff, Fin.forall_fin_two, and_comm]) j i v u

end Layer

/-- Lemma 1. Two-site blocks of the stack satisfy both boundary orientations
of IV.10 and IV.11 with the given product boundaries. -/
public theorem stack_detaches {P V W : Type} [Fintype P] [DecidableEq P]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (X : InjectiveTensor P V) (Y : InjectiveTensor P W) (hX : Topological X)
    (hY : Topological Y) :
    let C := block (stack X.tensor Y.tensor) 2
    let L := X.leftBoundary ⊗ₖ Y.leftBoundary
    let R := X.rightBoundary ⊗ₖ Y.rightBoundary
    Detaches (fromLeft C) L ∧ Detaches (fromRight C) R ∧
    Detaches (fromLeft (Function.swap C)) L ∧ Detaches (fromRight (Function.swap C)) R := by
  let G : Matrix V V ℂ →ₗ[ℂ] Matrix W W ℂ →ₗ[ℂ] Matrix (V × W) (V × W) ℂ :=
    kroneckerBilinear
  have direct := detach_blocks X.tensor Y.tensor (stack X.tensor Y.tensor) G
    mul_kronecker_mul conjTranspose_kronecker (fun _ _ => rfl)
    hX.1 hX.2.1 hY.1 hY.2.1
  have swapped := detach_blocks (Function.swap Y.tensor) (Function.swap X.tensor)
    (Function.swap (stack X.tensor Y.tensor)) G.flip
    (fun y y' x x' => mul_kronecker_mul x x' y y')
    (fun y x => conjTranspose_kronecker x y) (fun _ _ => rfl)
    hY.2.2.1 hY.2.2.2 hX.2.2.1 hX.2.2.2
  exact ⟨direct.1, direct.2, swapped⟩

end ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility.MPO

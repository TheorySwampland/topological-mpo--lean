/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors

Modified for Atlas 111. Source at LionSR/TNLean commit
4be0153a42371d519310898e7af23385dd84d729, file
TNLean/MPS/Operator/Product/OperatorProduct.lean, theorem
MPOTensor.evalWord_mulTensor (lines 176–206). Use arbitrary finite bond
types and product indices, Atlas's curried slots and reversed word order.
-/
module

public import ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility.Definition

/-!
# Literal blocking commutes with stacking

This gives the physical interpretation of the tensor in Lemma 1. The rightmost
site acts on the left, so the first site is the last factor in the induction.
-/

namespace ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility.MPO

open scoped Kronecker

variable {P V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Split off the first physical site in the word convention of Atlas 111. -/
public theorem block_succ_first (A : Tensor P V) {n : ℕ} (i j : Fin (n + 1) → P) :
    block A (n + 1) i j = block A n (i ∘ Fin.succ) (j ∘ Fin.succ) * A (i 0) (j 0) := by
  simp [block, List.ofFn_succ]

/-- Literal blocking commutes with stacking at every length, before taking traces. -/
public theorem block_stack [Fintype P] (X : Tensor P V) (Y : Tensor P W) (n : ℕ) :
    block (stack X Y) n = stack (block X n) (block Y n) := by
  classical
  induction n with
  | zero =>
    funext i j
    simp only [stack, block, List.ofFn_zero, List.reverse_nil, List.prod_nil,
      Fintype.sum_unique, Matrix.one_kronecker_one]
  | succ n ih =>
    funext i j
    rw [block_succ_first, ih, stack, stack, stack]
    rw [Finset.mul_sum]
    simp_rw [Finset.sum_mul, ← Matrix.mul_kronecker_mul]
    have reindex (F : (Fin (n + 1) → P) → Matrix (V × W) (V × W) ℂ) :
        ∑ a, F a = ∑ k : P, ∑ a : Fin n → P, F (Fin.cons k a) := by
      rw [← Fintype.sum_prod_type']
      exact ((Fin.consEquiv (fun _ : Fin (n + 1) => P)).sum_comp F).symm
    symm
    rw [reindex]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
    simp only [block_succ_first, Function.comp_def, Fin.cons_zero, Fin.cons_succ]

open Matrix

private theorem block_pair (A : Tensor P V) (i j : Fin 2 → P) :
    block A 2 i j = A (i 1) (j 1) * A (i 0) (j 0) := by
  simp [block, List.ofFn_succ]

variable [Fintype P]

omit [DecidableEq V] in
/-- The resolved transfer is additive in its virtual boundary. -/
public theorem fromLeft_sum_boundary {I : Type} [Fintype I] (A : Tensor P V)
    (i j : P) (B : I → Matrix V V ℂ) :
    fromLeft A i j (∑ k, B k) = ∑ k, fromLeft A i j (B k) := by
  simp only [fromLeft, Matrix.mul_sum, Matrix.sum_mul]
  rw [Finset.sum_comm]

/-- The left contraction on a pair meets site zero first. -/
public theorem fromLeft_block_pair (A : Tensor P V) (i j : Fin 2 → P)
    (M : Matrix V V ℂ) :
    fromLeft (block A 2) i j M =
      fromLeft A (i 1) (j 1) (fromLeft A (i 0) (j 0) M) := by
  rw [fromLeft, ← (finTwoArrowEquiv P).symm.sum_comp, Fintype.sum_prod_type_right]
  simp only [fromLeft, Matrix.mul_sum, Matrix.sum_mul, block_pair,
    conjTranspose_mul, Matrix.mul_assoc]
  rfl

/-- The right contraction on a pair meets site one first. -/
public theorem fromRight_block_pair (A : Tensor P V) (i j : Fin 2 → P)
    (M : Matrix V V ℂ) :
    fromRight (block A 2) i j M =
      fromRight A (i 0) (j 0) (fromRight A (i 1) (j 1) M) := by
  rw [fromRight, ← (finTwoArrowEquiv P).symm.sum_comp, Fintype.sum_prod_type]
  simp only [fromRight, Matrix.mul_sum, Matrix.sum_mul, block_pair,
    conjTranspose_mul, Matrix.mul_assoc]
  rfl

/-- Reverse the virtual orientation while retaining both physical labels. -/
@[expose] public noncomputable def reflect (A : Tensor P V) : Tensor P V :=
  fun i j => (A i j)ᴴ

omit [DecidableEq V] in
/-- Reflection interchanges the free labels in the right contraction. -/
public theorem reflect_contract (A : Tensor P V) (i j : P) (M : Matrix V V ℂ) :
    fromLeft (reflect A) i j M = fromRight A j i M := by
  simp only [fromLeft, fromRight, reflect, conjTranspose_conjTranspose]

variable [DecidableEq P]

omit [DecidableEq V] in
/-- A right detachment is a reflected left detachment. -/
public theorem reflect_detaches {A : Tensor P V} {R : Matrix V V ℂ}
    (h : Detaches (fromRight A) R) : Detaches (fromLeft (reflect A)) R := by
  intro i j u v
  simp only [reflect_contract, h j i, eq_comm (a := j) (b := i)]

end ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility.MPO

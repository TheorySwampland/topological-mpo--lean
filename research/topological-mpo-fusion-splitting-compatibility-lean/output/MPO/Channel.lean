module

public import MPO.Fusion
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A consequence for the channel at the same two-site length

Inamura, Section V, "Fusion channels are topological". This module is downstream
of the solution. It tests the two broken identities and all four endpoint
equalities by transferring the four detachment identities to every output.
-/

@[expose] public section

namespace ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility.MPO

open scoped Matrix ComplexOrder Kronecker

variable {P V W : Type} [Fintype P] [Fintype V] [Fintype W]

private theorem transfer_pair [DecidableEq V] (A : Tensor P V) (M : Matrix V V ℂ) :
    (∑ j, fromLeft (block A 2) j j M) = ∑ j, fromLeft A j j (∑ i, fromLeft A i i M) := by
  rw [← (finTwoArrowEquiv P).symm.sum_comp, Fintype.sum_prod_type_right]
  simp only [fromLeft_block_pair]
  change (∑ j, ∑ i, fromLeft A j j (fromLeft A i i M)) = _
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [fromLeft, Matrix.mul_sum, Matrix.sum_mul]
  rw [Finset.sum_comm]

/-- Transfer the spectral bound as well as the two eigenmatrix equations.
For an eigenmatrix of T² with eigenvalue c², (T+c)M is a c-eigenmatrix
unless M is already a (−c)-eigenmatrix. -/
theorem pair_perron [DecidableEq V] (Z : InjectiveTensor P V) :
    PerronPair (block Z.tensor 2) Z.leftBoundary Z.rightBoundary := by
  obtain ⟨hl, hr, tl, tr, ρ, hρ, hL, hR, bound⟩ := Z.perron
  have he := eigen_two _ _ _ _ hL hR
  refine ⟨hl, hr, tl, tr, ρ ^ 2, sq_nonneg _, ?_, ?_, ?_⟩
  · rw [Complex.ofReal_pow]
    exact he.1
  · rw [Complex.ofReal_pow]
    exact he.2
  intro μ M hn hM
  rw [transfer_pair] at hM
  obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq μ zero_lt_two
  let T := fun X => ∑ j, fromLeft Z.tensor j j X
  change T (T M) = c ^ 2 • M at hM
  have hc : ‖c‖ ≤ ρ := by
    by_cases hz : T M + c • M = 0
    · have hm : T M = -c • M := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hz
      simpa only [norm_neg] using bound (-c) M hn hm
    · apply bound c (T M + c • M) hz
      change T (T M + c • M) = c • (T M + c • M)
      have hadd : T (T M + c • M) = T (T M) + c • T M := by
        simp only [T, fromLeft, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
          Matrix.smul_mul, Finset.sum_add_distrib, Finset.smul_sum]
      rw [hadd, hM, smul_add, smul_smul, pow_two, add_comm]
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hc _

/-- Two adjacent sites with the supplied trace-one boundaries. -/
noncomputable def pairChannel [DecidableEq V] (Z : InjectiveTensor P V) :
    InjectiveTensor (Fin 2 → P) V where
  tensor := block Z.tensor 2
  leftBoundary := Z.leftBoundary
  rightBoundary := Z.rightBoundary
  injective := flattening_two Z.tensor Z.injective
  perron := pair_perron Z

variable [DecidableEq P]

private theorem detach_left (C : Tensor P W) (B : Tensor P V)
    (L : Matrix W W ℂ) (Lz : Matrix V V ℂ) (f : Matrix V W ℂ)
    (hC : Detaches (fromLeft C) L)
    (hb : ∀ i j k l, f * C k l * C i j = B k l * f * C i j)
    (a : ℂˣ) (ha : ∀ i j, f * fromLeft C i j L * fᴴ = (a : ℂ) • fromLeft B i j Lz) :
    Detaches (fromLeft B) Lz := by
  intro i j u v
  have bridge : fromLeft B u v (f * fromLeft C i j L * fᴴ) =
      f * fromLeft C u v (fromLeft C i j L) * fᴴ := by
    simp only [fromLeft, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    calc
      _ = (B s u * f * C t i) * L * (B s v * f * C t j)ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (f * C s u * C t i) * L * (f * C s v * C t j)ᴴ := by rw [hb, hb]
      _ = _ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have scale (M : Matrix V V ℂ) :
      fromLeft B u v ((a : ℂ) • M) = (a : ℂ) • fromLeft B u v M := by
    simp only [fromLeft, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  apply smul_right_injective (Matrix V V ℂ) a.ne_zero
  dsimp only
  rw [ha, scale, hC] at bridge
  by_cases hij : i = j
  · rw [ite_eq_left hij, ha] at bridge
    rw [ite_eq_left hij]
    exact bridge
  · rw [ite_eq_right hij, Matrix.mul_zero, Matrix.zero_mul] at bridge
    rw [ite_eq_right hij, smul_zero]
    exact bridge

private theorem detach_right (C : Tensor P W) (B : Tensor P V)
    (R : Matrix W W ℂ) (Rz : Matrix V V ℂ) (g : Matrix W V ℂ)
    (hC : Detaches (fromRight C) R)
    (hb : ∀ i j k l, C k l * C i j * g = C k l * g * B i j)
    (a : ℂˣ) (ha : ∀ i j, gᴴ * fromRight C i j R * g = (a : ℂ) • fromRight B i j Rz) :
    Detaches (fromRight B) Rz := by
  have step := detach_left (reflect C) (reflect B) R Rz gᴴ (reflect_detaches hC)
    (fun i j k l => by
      simpa only [reflect, Matrix.conjTranspose_mul, Matrix.mul_assoc] using
        congrArg Matrix.conjTranspose (hb k l i j)) a
    (fun i j => by simpa only [reflect_contract, Matrix.conjTranspose_conjTranspose] using ha j i)
  intro i j u v
  simpa only [reflect_contract, eq_comm (a := j) (b := i)] using step j i v u

/-- Each of the four units cancels separately. This implication also works
when the two left or the two right constants have not been identified. -/
theorem channel_detaches (C : Tensor P W) (B : Tensor P V) (L R : Matrix W W ℂ)
    (Lz Rz : Matrix V V ℂ) (f : Matrix V W ℂ) (g : Matrix W V ℂ)
    (hL : Detaches (fromLeft C) L) (hR : Detaches (fromRight C) R)
    (hL' : Detaches (fromLeft (Function.swap C)) L)
    (hR' : Detaches (fromRight (Function.swap C)) R)
    (hb : BrokenZipper C B f g) (ht : TwoSidedZipper C B L R Lz Rz f g) :
    Detaches (fromLeft B) Lz ∧ Detaches (fromRight B) Rz ∧
    Detaches (fromLeft (Function.swap B)) Lz ∧ Detaches (fromRight (Function.swap B)) Rz := by
  obtain ⟨a, b, d, e, he⟩ := ht
  exact ⟨detach_left C B L Lz f hL (fun i j k l => (hb i j k l).1) a (fun i j => (he i j).1),
    detach_right C B R Rz g hR (fun i j k l => (hb i j k l).2) b (fun i j => (he i j).2.1),
    detach_left (Function.swap C) (Function.swap B) L Lz f hL'
      (fun i j k l => (hb j i l k).1) d (fun i j => (he i j).2.2.1),
    detach_right (Function.swap C) (Function.swap B) R Rz g hR'
      (fun i j k l => (hb j i l k).2) e (fun i j => (he i j).2.2.2)⟩

/-- All four identities of Definition IV.1 hold for each two-site channel
as a consequence of the periodic hypothesis and the two topological inputs. -/
theorem channel_topological_two {S : Type} [Fintype S] [DecidableEq V] [DecidableEq W]
    {dim : S → ℕ} (X : InjectiveTensor P V) (Y : InjectiveTensor P W)
    (Z : (z : S) → InjectiveTensor P (Fin (dim z))) (hX : Topological X) (hY : Topological Y)
    (periodic : ∀ n, 0 < n → ∀ i j, (block (stack X.tensor Y.tensor) n i j).trace =
      ∑ z, (block (Z z).tensor n i j).trace) (z : S) : Topological (pairChannel (Z z)) := by
  obtain ⟨f, g, _, _, H⟩ := compatible_two X Y Z hX hY periodic
  obtain ⟨hl, hr, hl', hr'⟩ := stack_detaches X Y hX hY
  exact channel_detaches _ _ _ _ _ _ (f z) (g z) hl hr hl' hr' (H z).1 (H z).2

end ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility.MPO

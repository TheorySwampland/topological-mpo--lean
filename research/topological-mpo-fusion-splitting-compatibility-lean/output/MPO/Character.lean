/-
Portions copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
See the module documentation for the adapted matrix conversion.
-/
module

public import MPO.Trace
public import MPO.Word

/-!
# Identification of a core from its positive word traces

A polynomial with zero constant term can act as the identity on a semisimple module
when the letters have no common kernel. Applying this to the two modules together
allows trace comparison on the whole algebra without assuming an empty-word identity.
We then split the resulting equivalence along the given labels.

The conversion of an intertwiner to a rectangular matrix adapts the calculation
in TNLean's `GaugeWordModule.lean` at 4be0153a42371d519310898e7af23385dd84d729,
`isGaugeRelated_of_linearEquiv`, to an arbitrary module map in one direction.
-/

public section

namespace ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility.MPO

open WordAlgebra Matrix

section Augmentation

variable {I : Type}

/-- On a finite-dimensional semisimple module with zero common kernel, the positive
ideal contains an element acting as the identity. The element fixes an entire basis
at once because we apply the complement argument to the tuple of basis vectors. -/
theorem positive_identity (X : Type) [AddCommGroup X] [Module ℂ X]
    [Module (WordAlgebra I) X] [IsScalarTower ℂ (WordAlgebra I) X]
    [FiniteDimensional ℂ X] [IsSemisimpleModule (WordAlgebra I) X]
    (hker : ∀ x : X, (∀ i : I, ofWord [i] • x = 0) → x = 0) :
    ∃ p : WordAlgebra I, aug p = 0 ∧ ∀ x : X, p • x = x := by
  let b := Module.finBasis ℂ X
  let v : Fin (Module.finrank ℂ X) → X := fun i => b i
  let J : Ideal (WordAlgebra I) := RingHom.ker aug
  let P := Submodule.map (LinearMap.toSpanSingleton (WordAlgebra I) _ v) J
  obtain ⟨Q, hPQ⟩ := exists_isCompl P
  have hv : v ∈ P ⊔ Q := by rw [hPQ.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hv
  have hzero (i : I) : ofWord [i] • z = 0 := by
    have hpos : ofWord [i] • v ∈ P :=
      ⟨ofWord [i], RingHom.mem_ker.mpr (by simp [aug_ofWord]), rfl⟩
    rw [← hyz, smul_add] at hpos
    exact Submodule.disjoint_def.mp hPQ.disjoint _
      ((P.add_mem_iff_right (P.smul_mem _ hy)).mp hpos) (Q.smul_mem _ hz)
  have hz0 : z = 0 := funext fun j => hker (z j) (fun i => congrFun (hzero i) j)
  rw [hz0, add_zero] at hyz
  obtain ⟨p, hp, hpv⟩ := Submodule.mem_map.mp (hyz ▸ hy : v ∈ P)
  refine ⟨p, RingHom.mem_ker.mp hp, ?_⟩
  have he : Algebra.lsmul ℂ ℂ X p = LinearMap.id := b.ext fun j => congrFun hpv j
  exact fun x => LinearMap.congr_fun he x

/-- Trace classification with only positive words tested. The two common-kernel
conditions rule out nonzero summands annihilated by every letter. -/
theorem positive_trace_iso
    (M : Type) [AddCommGroup M] [Module ℂ M] [Module (WordAlgebra I) M]
    [IsScalarTower ℂ (WordAlgebra I) M] [FiniteDimensional ℂ M]
    [IsSemisimpleModule (WordAlgebra I) M]
    (N : Type) [AddCommGroup N] [Module ℂ N] [Module (WordAlgebra I) N]
    [IsScalarTower ℂ (WordAlgebra I) N] [FiniteDimensional ℂ N]
    [IsSemisimpleModule (WordAlgebra I) N]
    (hm : ∀ x : M, (∀ i : I, ofWord [i] • x = 0) → x = 0)
    (hn : ∀ x : N, (∀ i : I, ofWord [i] • x = 0) → x = 0)
    (h : ∀ w : List I, w ≠ [] → traceWord M w = traceWord N w) :
    Nonempty (M ≃ₗ[WordAlgebra I] N) := by
  have : IsSemisimpleModule (WordAlgebra I) (M × N) := semisimple_prod
  have hk (x : M × N) (hx : ∀ i : I, ofWord [i] • x = 0) : x = 0 :=
    Prod.ext (hm x.1 fun i => congrArg Prod.fst (hx i))
      (hn x.2 fun i => congrArg Prod.snd (hx i))
  obtain ⟨p, hp, hfix⟩ := positive_identity (M × N) hk
  have hpM : Algebra.lsmul ℂ ℂ M p = Algebra.lsmul ℂ ℂ M (1 : WordAlgebra I) := by
    ext x
    rw [Algebra.lsmul_apply, Algebra.lsmul_apply, one_smul]
    exact congrArg Prod.fst (hfix (x, 0))
  have hpN : Algebra.lsmul ℂ ℂ N p = Algebra.lsmul ℂ ℂ N (1 : WordAlgebra I) := by
    ext x
    rw [Algebra.lsmul_apply, Algebra.lsmul_apply, one_smul]
    exact congrArg Prod.snd (hfix (0, x))
  have h₁ : traceChar M (1 : WordAlgebra I) = traceChar N (1 : WordAlgebra I) := by
    rw [traceChar_apply, traceChar_apply, ← hpM, ← hpN]
    exact linearMap_eq_on_ker_aug (χ₁ := traceChar M) (χ₂ := traceChar N) h hp
  refine trace_iso M N fun a => sub_eq_zero.mp ?_
  rw [← traceChar_apply, ← traceChar_apply, sub_eq_aug_mul h, h₁, sub_self, zero_mul]

end Augmentation

section Module

variable {I K S : Type} [Fintype K] [DecidableEq K]

private theorem ker_wordModule (A : I → Matrix K K ℂ)
    (hker : ∀ x, (∀ i, A i *ᵥ x = 0) → x = 0)
    (v : WordModule A) (hv : ∀ i : I, ofWord [i] • v = 0) : v = 0 := by
  apply (wordRep A).asModuleEquiv.injective
  rw [map_zero]
  apply hker
  intro i
  rw [← asModuleEquiv_letter_smul, hv, map_zero]

private theorem ker_span (B : I → Matrix K K ℂ)
    (hspan : Submodule.span ℂ (Set.range B) = ⊤)
    (x : K → ℂ) (hx : ∀ i, B i *ᵥ x = 0) : x = 0 := by
  have h : ∀ Y ∈ Submodule.span ℂ (Set.range B), Y *ᵥ x = 0 := by
    intro Y hY
    induction hY using Submodule.span_induction with
    | mem Y hY => obtain ⟨i, rfl⟩ := hY; exact hx i
    | zero => simp
    | add Y Z _ _ hY hZ => rw [Matrix.add_mulVec, hY, hZ, add_zero]
    | smul c Y _ hY => rw [Matrix.smul_mulVec, hY, smul_zero]
  simpa using h 1 (hspan ▸ Submodule.mem_top)

private theorem traceWord_pi [Fintype S] (M : S → Type) [∀ s, AddCommGroup (M s)]
    [∀ s, Module ℂ (M s)] [∀ s, Module (WordAlgebra I) (M s)]
    [∀ s, IsScalarTower ℂ (WordAlgebra I) (M s)] [∀ s, FiniteDimensional ℂ (M s)]
    (w : List I) : traceWord (∀ s, M s) w = ∑ s, traceWord (M s) w :=
  trace_piMap (fun s => Algebra.lsmul ℂ ℂ (M s) (ofWord w))

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Coordinates of a word module map, with no invertibility assumption. -/
private noncomputable def coordinates (A : I → Matrix K K ℂ) (B : I → Matrix V V ℂ)
    (T : WordModule A →ₗ[WordAlgebra I] WordModule B) : Matrix V K ℂ :=
  LinearMap.toMatrix' ((WordModule.toVec B).toLinearMap ∘ₗ
    T.restrictScalars ℂ ∘ₗ (WordModule.toVec A).symm.toLinearMap)

private theorem coordinates_apply (A : I → Matrix K K ℂ) (B : I → Matrix V V ℂ)
    (T : WordModule A →ₗ[WordAlgebra I] WordModule B) (v : WordModule A) :
    coordinates A B T *ᵥ (wordRep A).asModuleEquiv v = (wordRep B).asModuleEquiv (T v) := by
  rw [coordinates, LinearMap.toMatrix'_mulVec]
  simp [WordModule.toVec]

private theorem intertwines (A : I → Matrix K K ℂ) (B : I → Matrix V V ℂ)
    (T : WordModule A →ₗ[WordAlgebra I] WordModule B) (i : I) :
    coordinates A B T * A i = B i * coordinates A B T := by
  refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
  obtain ⟨v, rfl⟩ := (wordRep A).asModuleEquiv.surjective x
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← asModuleEquiv_letter_smul, coordinates_apply, map_smul, asModuleEquiv_letter_smul,
    coordinates_apply]

/-- The core is a labelled direct sum, even with repeated or equivalent channels.
The matrices are projections and inclusions transported by one simultaneous
word-module equivalence. -/
theorem split_letters [Fintype S] {dim : S → ℕ} [∀ s, Nonempty (Fin (dim s))]
    (A : I → Matrix K K ℂ) (B : (s : S) → I → Matrix (Fin (dim s)) (Fin (dim s)) ℂ)
    (hred : ∀ U : Submodule ℂ (K → ℂ), (∀ i x, x ∈ U → A i *ᵥ x ∈ U) →
      ∃ W : Submodule ℂ (K → ℂ), IsCompl U W ∧ ∀ i x, x ∈ W → A i *ᵥ x ∈ W)
    (hker : ∀ x, (∀ i, A i *ᵥ x = 0) → x = 0)
    (hspan : ∀ s, Submodule.span ℂ (Set.range (B s)) = ⊤)
    (htr : ∀ w : List I, w ≠ [] → (w.map A).prod.trace = ∑ s, (w.map (B s)).prod.trace) :
    ∃ (f : ∀ s, Matrix (Fin (dim s)) K ℂ) (g : ∀ s, Matrix K (Fin (dim s)) ℂ),
      (∀ s, f s * g s = 1) ∧ (∑ s, g s * f s) = 1 ∧
      (∀ s i, f s * A i = B s i * f s) ∧ ∀ s i, A i * g s = g s * B s i := by
  classical
  have : IsSemisimpleModule (WordAlgebra I) (WordModule A) := semisimple_wordModule A hred
  have (s : S) : IsSimpleModule (WordAlgebra I) (WordModule (B s)) :=
    simple_wordModule (B s) (hspan s)
  obtain ⟨e⟩ : Nonempty (WordModule A ≃ₗ[WordAlgebra I] ∀ s, WordModule (B s)) := by
    refine positive_trace_iso _ _ (ker_wordModule A hker) ?_ ?_
    · intro x hx
      exact funext fun s =>
        ker_wordModule (B s) (ker_span (B s) (hspan s)) (x s) fun i => congrFun (hx i) s
    · intro w hw
      rw [traceWord_wordModule, traceWord_pi]
      simp_rw [traceWord_wordModule]
      exact htr w hw
  let F (s : S) : WordModule A →ₗ[WordAlgebra I] WordModule (B s) :=
    (LinearMap.proj s).comp e.toLinearMap
  let G (s : S) : WordModule (B s) →ₗ[WordAlgebra I] WordModule A :=
    e.symm.toLinearMap.comp (LinearMap.single (WordAlgebra I) (fun t => WordModule (B t)) s)
  have hFG (s : S) (y : WordModule (B s)) : F s (G s y) = y := by simp [F, G]
  have hGF (x : WordModule A) : ∑ s, G s (F s x) = x := by
    simp only [F, G, LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_coe,
      LinearMap.single_apply, ← map_sum]
    rw [LinearMap.sum_single_apply, LinearEquiv.symm_apply_apply]
  refine ⟨fun s => coordinates A (B s) (F s), fun s => coordinates (B s) A (G s),
    fun s => ?_, ?_, fun s i => intertwines A (B s) (F s) i,
    fun s i => (intertwines (B s) A (G s) i).symm⟩
  · refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
    obtain ⟨v, rfl⟩ := (wordRep (B s)).asModuleEquiv.surjective y
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, coordinates_apply,
      coordinates_apply, hFG, Matrix.one_mulVec]
  · refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
    obtain ⟨v, rfl⟩ := (wordRep A).asModuleEquiv.surjective x
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.sum_mulVec, Matrix.one_mulVec]
    simp only [← Matrix.mulVec_mulVec, coordinates_apply, ← map_sum, hGF]

end Module

end ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility.MPO

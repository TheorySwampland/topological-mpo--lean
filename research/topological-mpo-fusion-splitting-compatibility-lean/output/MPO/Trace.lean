/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.SimpleModule.Isotypic

/-!
# Trace classification for semisimple modules

Adapted for Atlas 111 from TauCeti at d91980bdc255e6e50506be147ad9bcb88eb9fcc0.
The source files under `TauCeti/` are `LinearAlgebra/Trace/Pi.lean`,
`Data/Fintype/BigOperators.lean`, `RingTheory/SimpleModule/{Basic,Isotypic}.lean`
and `RingTheory/Semisimple/{Trace/Basic,Multiplicity}.lean`.

Modified to use only Mathlib. We match the factors of the chosen finite decompositions
directly. This fuses the trace argument and the last part of the multiplicity argument
without constructing composition series. All declarations are local to the project
namespace. Applications only use the complex case of the characteristic-zero result.
-/

public section

namespace ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility.MPO

open Module

section Product

open LinearMap

universe u v w

variable {k : Type u} {ι : Type v} [CommSemiring k] [Fintype ι] {M : ι → Type w}
  [∀ i, AddCommMonoid (M i)] [∀ i, Module k (M i)] [∀ i, Module.Free k (M i)]
  [∀ i, Module.Finite k (M i)]

/-- The trace of an endomorphism of a finite dependent product of finite free modules is the sum
of the traces of its diagonal blocks. -/
theorem trace_pi [DecidableEq ι] (T : ((i : ι) → M i) →ₗ[k] (i : ι) → M i) :
    trace k ((i : ι) → M i) T =
      ∑ i, trace k (M i) (proj i ∘ₗ T ∘ₗ single k M i) := by
  classical
  let b (i : ι) := Module.Free.chooseBasis k (M i)
  rw [trace_eq_matrix_trace k (Pi.basis b), Matrix.trace, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [trace_eq_matrix_trace k (b i), Matrix.trace]
  simp [toMatrix_apply]

/-- The trace of the coordinatewise endomorphism `LinearMap.piMap f` of a finite dependent product
of finite free modules is the sum of the traces of the `f i`. -/
theorem trace_piMap (f : ∀ i, M i →ₗ[k] M i) :
    trace k ((i : ι) → M i) (piMap f) = ∑ i, trace k (M i) (f i) := by
  classical
  rw [trace_pi]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ext m
  simp

end Product

section Projection

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- **A product of two semisimple modules is semisimple.** -/
theorem semisimple_prod [IsSemisimpleModule R M] [IsSemisimpleModule R N] :
    IsSemisimpleModule R (M × N) := by
  -- The plan is that of Mathlib's binary-product `IsSemisimpleRing` instance, one level down:
  -- `M × N` is the join of the two coordinate copies, each of which is a semisimple submodule.
  have hsup := IsSemisimpleModule.sup
    (IsSemisimpleModule.range (LinearMap.inl R M N))
    (IsSemisimpleModule.range (LinearMap.inr R M N))
  rw [LinearMap.sup_range_inl_inr] at hsup
  exact .congr Submodule.topEquiv.symm

/-- **An isotypic component and the other isotypic components are complementary.** In a
semisimple module, the `S`-isotypic component and the sum of all the other isotypic components are
complements. This holds also when `S` does not occur, the component then being zero. -/
private theorem isCompl_isotypicComponent_sSup_sdiff [IsSemisimpleModule R M]
    (S : Type*) [AddCommGroup S] [Module R S] [IsSimpleModule R S] :
    IsCompl (isotypicComponent R M S)
      (sSup (isotypicComponents R M \ {isotypicComponent R M S})) := by
  constructor
  · by_cases hc : isotypicComponent R M S ∈ isotypicComponents R M
    · exact sSupIndep_isotypicComponents R M hc
    · -- No submodule is isomorphic to `S`, so the isotypic component is zero.
      have hbot : isotypicComponent R M S = ⊥ := sSup_eq_bot.mpr fun m ⟨e⟩ =>
        absurd ⟨m, IsSimpleModule.congr e, e.isotypicComponent_eq.symm⟩ hc
      rw [hbot]
      exact disjoint_bot_left
  · rw [codisjoint_iff, eq_top_iff, ← sSup_isotypicComponents R M]
    refine sSup_le fun d hd => ?_
    by_cases h : d = isotypicComponent R M S
    · exact h ▸ le_sup_left
    · exact (le_sSup (Set.mem_sdiff_of_mem hd h)).trans le_sup_right

open scoped Classical in
/-- **Isotypic projections are actions of ring elements.** For a semisimple module `M` finite over
its endomorphism ring and a simple module `S`, some `a : R` acts as the identity on every simple
submodule of `M` isomorphic to `S` and as zero on every other simple submodule. Its action on `M`
is the projection onto the `S`-isotypic component along the sum of the other isotypic
components. -/
private theorem exists_forall_smul_eq_ite [IsSemisimpleModule R M] [Module.Finite (Module.End R M) M]
    (S : Type*) [AddCommGroup S] [Module R S] [IsSimpleModule R S] :
    ∃ a : R, ∀ T : Submodule R M, IsSimpleModule R T → ∀ x ∈ T,
      a • x = if Nonempty (T ≃ₗ[R] S) then x else 0 := by
  classical
  set c := isotypicComponent R M S
  set c' := sSup (isotypicComponents R M \ {c})
  -- A simple submodule lies in `c` or in `c'`, according to whether it is isomorphic to `S`.
  have hle (T : Submodule R M) (hT : IsSimpleModule R T) :
      (Nonempty (T ≃ₗ[R] S) → T ≤ c) ∧ (¬ Nonempty (T ≃ₗ[R] S) → T ≤ c') := by
    refine ⟨fun h => le_sSup h, fun h => T.le_isotypicComponent.trans (le_sSup ⟨⟨T, hT, rfl⟩, ?_⟩)⟩
    intro hTc
    exact h (isIsotypicOfType_submodule_iff.mp (IsIsotypicOfType.isotypicComponent R M S) T
      (T.le_isotypicComponent.trans (Set.mem_singleton_iff.mp hTc).le))
  have hcompl : IsCompl c c' := isCompl_isotypicComponent_sSup_sdiff S
  -- Both summands are fully invariant, so the projection commutes with every endomorphism.
  have hc : c.IsFullyInvariant := .isotypicComponent R M S
  have hc' : c'.IsFullyInvariant :=
    isFullyInvariant_iff_sSup_isotypicComponents.mpr ⟨_, Set.sdiff_subset, rfl⟩
  let π := c.projection c' hcompl
  have hcomm (f : Module.End R M) (x : M) : π (f x) = f (π x) := by
    have hker : x - π x ∈ c' := by
      rw [← Submodule.projection_apply_eq_zero_iff hcompl, map_sub,
        Submodule.projection_apply_of_mem_left hcompl (Submodule.projection_apply_mem hcompl x),
        sub_self]
    have hx : f x = f (π x) + f (x - π x) := by rw [← map_add, add_sub_cancel]
    rw [hx, map_add, Submodule.projection_apply_of_mem_left hcompl
      (hc f (Submodule.projection_apply_mem hcompl x)),
      Submodule.projection_apply_of_mem_right hcompl (hc' f hker), add_zero]
  let F : Module.End (Module.End R M) M :=
    { toFun := π
      map_add' := π.map_add
      map_smul' := fun f x => hcomm f x }
  obtain ⟨a, ha⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := R) (M := M) F
  refine ⟨a, fun T hT x hx => ?_⟩
  have hax : a • x = π x := congrArg (fun t : Module.End (Module.End R M) M => t x) ha
  rw [hax]
  split_ifs with h
  · exact Submodule.projection_apply_of_mem_left hcompl ((hle T hT).1 h hx)
  · exact Submodule.projection_apply_of_mem_right hcompl ((hle T hT).2 h hx)

end Projection

open Finset in
/-- A sum of values `f i` over the indices satisfying `p`, all of which are equal to `d`, is the
number of such indices times `d`. -/
private theorem sum_ite_eq_card_nsmul {ι M : Type*} [Fintype ι] [AddCommMonoid M] {p : ι → Prop}
    [DecidablePred p] {f : ι → M} {d : M} (hf : ∀ i, p i → f i = d) :
    (∑ i, if p i then f i else 0) = Fintype.card {i // p i} • d := by
  rw [Fintype.card_subtype, ← sum_filter]
  exact sum_eq_card_nsmul fun i hi ↦ hf i (mem_filter.1 hi).2

/-- Match simple factors in two given decompositions by their isomorphism classes.
Adapted from TauCeti's `nonempty_linearEquiv_of_jordanHolderMultiplicity_eq`. -/
private theorem match_factors {A : Type*} [Ring A] {n m : ℕ}
    {P : Fin n → Type} [aP : ∀ i, AddCommGroup (P i)] [mP : ∀ i, Module A (P i)]
    [sP : ∀ i, IsSimpleModule A (P i)]
    {Q : Fin m → Type} [aQ : ∀ j, AddCommGroup (Q j)] [mQ : ∀ j, Module A (Q j)]
    [sQ : ∀ j, IsSimpleModule A (Q j)]
    (h : ∀ (S : Type) [AddCommGroup S] [Module A S] [IsSimpleModule A S],
      Nat.card {i // Nonempty (S ≃ₗ[A] P i)} = Nat.card {j // Nonempty (S ≃ₗ[A] Q j)}) :
    Nonempty ((∀ i, P i) ≃ₗ[A] ∀ j, Q j) := by
  let c : Fin n ⊕ Fin m → Type := Sum.elim P Q
  let ca : ∀ x, AddCommGroup (c x) := Sum.rec (motive := fun x => AddCommGroup (c x)) aP aQ
  let cm : ∀ x, Module A (c x) := Sum.rec (motive := fun x => Module A (c x)) mP mQ
  let cs : ∀ x, IsSimpleModule A (c x) := Sum.rec (motive := fun x => IsSimpleModule A (c x)) sP sQ
  let s : Setoid (Fin n ⊕ Fin m) :=
    { r x y := Nonempty (c y ≃ₗ[A] c x)
      iseqv := ⟨fun _ ↦ ⟨LinearEquiv.refl A _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩,
        fun ⟨e⟩ ⟨e'⟩ ↦ ⟨e'.trans e⟩⟩ }
  have hcount (x : Fin n ⊕ Fin m) :
      Nat.card {i // Quotient.mk s (.inl i) = Quotient.mk s x} =
        Nat.card {j // Quotient.mk s (.inr j) = Quotient.mk s x} := by
    simp only [Quotient.eq]
    exact @h (c x) (ca x) (cm x) (cs x)
  let e (q : Quotient s) : {i // Quotient.mk s (.inl i) = q} ≃ {j // Quotient.mk s (.inr j) = q} :=
    (Finite.card_eq.mp <| by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      exact hcount x).some
  let σ : Fin n ≃ Fin m := Equiv.ofFiberEquiv e
  have hσ (i : Fin n) : Nonempty (P i ≃ₗ[A] Q (σ i)) :=
    Quotient.exact (Equiv.ofFiberEquiv_map e i)
  exact ⟨(LinearEquiv.piCongrRight fun i ↦ (hσ i).some).trans (LinearEquiv.piCongrLeft A Q σ)⟩

section Trace

variable {k : Type*} [Field k] {A : Type} [Ring A] [Algebra k A]

open scoped Classical in
/-- An element acting as in `exists_forall_smul_eq_ite` on the simple
submodules of `X` acts in the same way on every simple module embedded in `X`. -/
private theorem smul_eq_ite_of_injective {X : Type*} [AddCommGroup X] [Module A X]
    {S : Type*} [AddCommGroup S] [Module A S] {a : A}
    (ha : ∀ T : Submodule A X, IsSimpleModule A T → ∀ x ∈ T,
      a • x = if Nonempty (T ≃ₗ[A] S) then x else 0)
    {Y : Type*} [AddCommGroup Y] [Module A Y] [IsSimpleModule A Y]
    (f : Y →ₗ[A] X) (hf : Function.Injective f) (y : Y) :
    a • y = if Nonempty (S ≃ₗ[A] Y) then y else 0 := by
  let e := LinearEquiv.ofInjective f hf
  have hT : IsSimpleModule A (LinearMap.range f) := IsSimpleModule.congr e.symm
  have hiff : Nonempty (LinearMap.range f ≃ₗ[A] S) ↔ Nonempty (S ≃ₗ[A] Y) :=
    ⟨fun ⟨e'⟩ => ⟨e'.symm.trans e.symm⟩, fun ⟨e'⟩ => ⟨(e'.trans e).symm⟩⟩
  have hy := ha _ hT (f y) (LinearMap.mem_range_self f y)
  rw [← map_smul, hiff] at hy
  apply hf
  split_ifs at hy ⊢ <;> simpa using hy

open scoped Classical in
/-- The trace of such an element on a module embedded in `X`, computed on a decomposition into
simple submodules, adds up the dimensions of the summands isomorphic to `S`. -/
private theorem trace_lsmul_eq_sum_ite {X : Type*} [AddCommGroup X] [Module A X]
    {S : Type*} [AddCommGroup S] [Module A S] {a : A}
    (ha : ∀ T : Submodule A X, IsSimpleModule A T → ∀ x ∈ T,
      a • x = if Nonempty (T ≃ₗ[A] S) then x else 0)
    {P : Type*} [AddCommGroup P] [Module k P] [Module A P] [IsScalarTower k A P]
    [FiniteDimensional k P] {n : ℕ} (Q : Fin n → Submodule A P) (e : P ≃ₗ[A] ∀ i, Q i)
    (hQ : ∀ i, IsSimpleModule A (Q i)) (j : P →ₗ[A] X) (hj : Function.Injective j) :
    LinearMap.trace k P (Algebra.lsmul k k P a) =
      ∑ i, if Nonempty (S ≃ₗ[A] Q i) then (finrank k (Q i) : k) else 0 := by
  have (i : Fin n) : Module.Finite k (Q i) :=
    .of_injective ((Q i).subtype.restrictScalars k) Subtype.val_injective
  rw [← LinearMap.trace_conj' _ (e.restrictScalars k), trace_pi]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hQa (y : Q i) : a • y = if Nonempty (S ≃ₗ[A] Q i) then y else 0 :=
    have := hQ i
    smul_eq_ite_of_injective ha (j ∘ₗ e.symm.toLinearMap ∘ₗ LinearMap.single A (fun i => Q i) i)
      (hj.comp (e.symm.injective.comp fun _ _ h => Pi.single_injective i h)) y
  have hblock : LinearMap.proj i ∘ₗ (e.restrictScalars k).conj (Algebra.lsmul k k P a) ∘ₗ
      LinearMap.single k (fun i => Q i) i =
        if Nonempty (S ≃ₗ[A] Q i) then LinearMap.id else 0 := by
    ext y
    simp only [LinearMap.comp_apply, LinearEquiv.conj_apply, LinearEquiv.coe_coe,
      LinearEquiv.restrictScalars_apply, Algebra.lsmul_coe, map_smul, LinearMap.proj_apply,
      LinearMap.coe_single, Pi.smul_apply, hQa]
    split_ifs <;> simp
  rw [hblock]
  split_ifs <;> simp

/-- **Semisimple modules are determined by their traces.** Over an algebra `A` over a field of
characteristic zero, two finite-dimensional semisimple `A`-modules on which every element of `A`
acts with the same trace are isomorphic. No finiteness is asked of `A`. -/
private theorem nonempty_linearEquiv_of_trace_eq [CharZero k]
    (M : Type) [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    [FiniteDimensional k M] [IsSemisimpleModule A M]
    (N : Type) [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
    [FiniteDimensional k N] [IsSemisimpleModule A N]
    (h : ∀ a : A, LinearMap.trace k M (Algebra.lsmul k k M a) =
      LinearMap.trace k N (Algebra.lsmul k k N a)) :
    Nonempty (M ≃ₗ[A] N) := by
  classical
  have : Module.Finite A M := Module.Finite.of_restrictScalars_finite k A M
  have : Module.Finite A N := Module.Finite.of_restrictScalars_finite k A N
  have : Module.Finite (Module.End A (M × N)) (M × N) :=
    Module.Finite.of_restrictScalars_finite k _ _
  have : IsSemisimpleModule A (M × N) := semisimple_prod
  obtain ⟨n, P, eP, hP⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp A M
  obtain ⟨m, Q, eQ, hQ⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp A N
  let _ (i : Fin n) : IsSimpleModule A (P i) := hP i
  let _ (i : Fin m) : IsSimpleModule A (Q i) := hQ i
  let eM : M ≃ₗ[A] ∀ i, P i := eP.trans DFinsupp.linearEquivFunOnFintype
  let eN : N ≃ₗ[A] ∀ i, Q i := eQ.trans DFinsupp.linearEquivFunOnFintype
  suffices Nonempty ((∀ i, P i) ≃ₗ[A] ∀ j, Q j) from
    ⟨eM.trans (this.some.trans eN.symm)⟩
  refine match_factors fun S _ _ _ => ?_
  obtain ⟨a, ha⟩ := exists_forall_smul_eq_ite (R := A) (M := M × N) S
  have htM :=
    trace_lsmul_eq_sum_ite (k := k) ha P eM hP (LinearMap.inl A M N) LinearMap.inl_injective
  have htN :=
    trace_lsmul_eq_sum_ite (k := k) ha Q eN hQ (LinearMap.inr A M N) LinearMap.inr_injective
  by_cases hS : (∃ i, Nonempty (S ≃ₗ[A] P i)) ∨ ∃ j, Nonempty (S ≃ₗ[A] Q j)
  · -- All the summands of type `S`, in `M` and in `N`, have one common positive dimension `d`.
    obtain ⟨d, hd, hdP, hdQ⟩ : ∃ d : ℕ, 0 < d ∧
        (∀ i, Nonempty (S ≃ₗ[A] P i) → finrank k (P i) = d) ∧
        ∀ j, Nonempty (S ≃ₗ[A] Q j) → finrank k (Q j) = d := by
      rcases hS with ⟨i₀, ⟨e₀⟩⟩ | ⟨j₀, ⟨e₀⟩⟩
      · have : Module.Finite k (P i₀) :=
          .of_injective ((P i₀).subtype.restrictScalars k) Subtype.val_injective
        have : Nontrivial (P i₀) := IsSimpleModule.nontrivial A _
        exact ⟨_, finrank_pos, fun i ⟨e⟩ => ((e.symm.trans e₀).restrictScalars k).finrank_eq,
          fun j ⟨e⟩ => ((e.symm.trans e₀).restrictScalars k).finrank_eq⟩
      · have : Module.Finite k (Q j₀) :=
          .of_injective ((Q j₀).subtype.restrictScalars k) Subtype.val_injective
        have : Nontrivial (Q j₀) := IsSimpleModule.nontrivial A _
        exact ⟨_, finrank_pos, fun i ⟨e⟩ => ((e.symm.trans e₀).restrictScalars k).finrank_eq,
          fun j ⟨e⟩ => ((e.symm.trans e₀).restrictScalars k).finrank_eq⟩
    have heq := (htM.symm.trans (h a)).trans htN
    rw [sum_ite_eq_card_nsmul fun i hi ↦ congrArg Nat.cast (hdP i hi),
      sum_ite_eq_card_nsmul fun j hj ↦ congrArg Nat.cast (hdQ j hj), nsmul_eq_mul,
      nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_mul] at heq
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.cast_injective heq)
  · -- If `S` occurs in neither module, both counts vanish.
    push Not at hS
    have : IsEmpty {i // Nonempty (S ≃ₗ[A] P i)} := ⟨fun i => (hS.1 i.1).false i.2.some⟩
    have : IsEmpty {j // Nonempty (S ≃ₗ[A] Q j)} := ⟨fun j => (hS.2 j.1).false j.2.some⟩
    rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty]

end Trace

/-- Two finite-dimensional semisimple complex representations of an arbitrary algebra
are isomorphic if their trace characters agree, including on the identity. -/
theorem trace_iso {A : Type} [Ring A] [Algebra ℂ A]
    (M : Type) [AddCommGroup M] [Module ℂ M] [Module A M] [IsScalarTower ℂ A M]
    [FiniteDimensional ℂ M] [IsSemisimpleModule A M]
    (N : Type) [AddCommGroup N] [Module ℂ N] [Module A N] [IsScalarTower ℂ A N]
    [FiniteDimensional ℂ N] [IsSemisimpleModule A N]
    (h : ∀ a : A, LinearMap.trace ℂ M (Algebra.lsmul ℂ ℂ M a) =
      LinearMap.trace ℂ N (Algebra.lsmul ℂ ℂ N a)) :
    Nonempty (M ≃ₗ[A] N) :=
  nonempty_linearEquiv_of_trace_eq (k := ℂ) M N h

end ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility.MPO

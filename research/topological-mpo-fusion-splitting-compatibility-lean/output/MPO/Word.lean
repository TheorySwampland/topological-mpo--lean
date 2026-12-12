/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic.Ring

/-!
# The word algebra and its matrix modules

Adapted for Atlas 111 from QICLean at 3dd75e7331b4fd7d5473d3ab213692556afd15a6,
`QICLean/Spectral/Eigenvalue/WordAlgebra.lean`, and TNLean at
4be0153a42371d519310898e7af23385dd84d729, under `TNLean/MPS/FundamentalTheorem/`
in `WordModule/{WordModule,GaugeWordModule}.lean` and `Compression/StationarySplitting.lean`.

Modified to use Mathlib directly, arbitrary alphabets and finite bond index types.
We use ordinary list products in multiplication order. The simplicity proof takes
the one-letter spanning condition and the semisimplicity proof takes invariant complements.
-/

@[expose] public section

namespace ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility.MPO

/-- The word algebra on the alphabet `ι`: the monoid algebra of the free monoid, i.e. the
free unital associative `ℂ`-algebra with one generator for each letter of `ι` and the words as a
basis. -/
abbrev WordAlgebra (ι : Type*) := MonoidAlgebra ℂ (FreeMonoid ι)

namespace WordAlgebra

variable {ι : Type*}

/-- The basis element of the word `w`. -/
noncomputable def ofWord (w : List ι) : WordAlgebra ι :=
  MonoidAlgebra.of ℂ (FreeMonoid ι) (FreeMonoid.ofList w)

@[simp] lemma ofWord_nil : ofWord ([] : List ι) = 1 :=
  map_one (MonoidAlgebra.of ℂ (FreeMonoid ι))

lemma ofWord_append (u v : List ι) : ofWord (u ++ v) = ofWord u * ofWord v := by
  simp [ofWord, FreeMonoid.ofList_append]

lemma ofWord_cons (i : ι) (w : List ι) : ofWord (i :: w) = ofWord [i] * ofWord w := by
  rw [← ofWord_append]
  rfl

/-- The augmentation: the algebra map sending every generator to zero. Its kernel is the ideal
of polynomials with zero constant term. -/
noncomputable def aug : WordAlgebra ι →ₐ[ℂ] ℂ :=
  MonoidAlgebra.lift ℂ ℂ (FreeMonoid ι) (FreeMonoid.lift fun _ => (0 : ℂ))

lemma aug_ofWord (w : List ι) : aug (ofWord w) = if w = [] then 1 else 0 := by
  unfold aug ofWord
  rw [MonoidAlgebra.lift_of, FreeMonoid.lift_apply, FreeMonoid.toList_ofList]
  cases w with
  | nil => simp
  | cons i w => simp

/-- A linear functional is determined on the kernel of the augmentation by its values on the
nonempty words: the difference of two functionals agreeing there is a multiple of the
augmentation. -/
lemma sub_eq_aug_mul {χ₁ χ₂ : WordAlgebra ι →ₗ[ℂ] ℂ}
    (h : ∀ w : List ι, w ≠ [] → χ₁ (ofWord w) = χ₂ (ofWord w)) (p : WordAlgebra ι) :
    χ₁ p - χ₂ p = (χ₁ 1 - χ₂ 1) * aug p := by
  induction p using MonoidAlgebra.induction_on with
  | of g =>
    change χ₁ (ofWord (FreeMonoid.toList g)) - χ₂ (ofWord (FreeMonoid.toList g)) =
      (χ₁ 1 - χ₂ 1) * aug (ofWord (FreeMonoid.toList g))
    rw [aug_ofWord]
    split_ifs with hw
    · rw [hw]; simp
    · rw [h _ hw]; simp
  | add f g hf hg => rw [map_add, map_add, map_add, mul_add, ← hf, ← hg]; ring
  | smul r f hf =>
    rw [map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      mul_comm _ r, mul_assoc, ← hf]
    ring

/-- Two linear functionals agreeing on every nonempty word agree on the kernel of the
augmentation. -/
lemma linearMap_eq_on_ker_aug {χ₁ χ₂ : WordAlgebra ι →ₗ[ℂ] ℂ}
    (h : ∀ w : List ι, w ≠ [] → χ₁ (ofWord w) = χ₂ (ofWord w)) {p : WordAlgebra ι}
    (hp : aug p = 0) : χ₁ p = χ₂ p := by
  have := sub_eq_aug_mul h p
  rw [hp, mul_zero, sub_eq_zero] at this
  exact this

section Module

variable (M : Type*) [AddCommGroup M] [Module ℂ M] [Module (WordAlgebra ι) M]
  [IsScalarTower ℂ (WordAlgebra ι) M]

/-- The trace character `p ↦ tr (ρ_M p)` of the module `M`, where `ρ_M = Algebra.lsmul ℂ ℂ M`
is the action of the word algebra by `ℂ`-linear endomorphisms. -/
noncomputable def traceChar : WordAlgebra ι →ₗ[ℂ] ℂ :=
  (LinearMap.trace ℂ M).comp (Algebra.lsmul ℂ ℂ M).toLinearMap

lemma traceChar_apply (p : WordAlgebra ι) :
    traceChar M p = LinearMap.trace ℂ M (Algebra.lsmul ℂ ℂ M p) := rfl

/-- The trace of the action of the word `w`. -/
noncomputable def traceWord (w : List ι) : ℂ := traceChar M (ofWord w)

lemma traceWord_def (w : List ι) :
    traceWord M w = LinearMap.trace ℂ M (Algebra.lsmul ℂ ℂ M (ofWord w : WordAlgebra ι)) := rfl

end Module

variable {M : Type*} [AddCommGroup M] [Module ℂ M] [Module (WordAlgebra ι) M]
  [IsScalarTower ℂ (WordAlgebra ι) M]

/-- A complex subspace invariant under the action of every one-letter word is invariant under the
action of the whole word algebra: the words span the algebra, and a word acts as the composite of
its letters. -/
theorem smul_mem_of_forall_ofWord_smul_mem {N : Submodule ℂ M}
    (hN : ∀ (i : ι), ∀ x ∈ N, (ofWord [i] : WordAlgebra ι) • x ∈ N) (p : WordAlgebra ι)
    {x : M} (hx : x ∈ N) : p • x ∈ N := by
  have hword : ∀ w : List ι, ∀ y ∈ N, (ofWord w : WordAlgebra ι) • y ∈ N := by
    intro w
    induction w with
    | nil => intro y hy; rwa [ofWord_nil, one_smul]
    | cons i w ih => intro y hy; rw [ofWord_cons, mul_smul]; exact hN i _ (ih y hy)
  induction p using MonoidAlgebra.induction_on with
  | of g =>
    change (ofWord (FreeMonoid.toList g) : WordAlgebra ι) • x ∈ N
    exact hword _ x hx
  | add f g hf hg => rw [add_smul]; exact N.add_mem hf hg
  | smul r f hf => rw [smul_assoc]; exact N.smul_mem r hf

/-- A complex subspace invariant under every one-letter word, read as a word-algebra
submodule. -/
def submoduleOfLetterInvariant (N : Submodule ℂ M)
    (hN : ∀ (i : ι), ∀ x ∈ N, (ofWord [i] : WordAlgebra ι) • x ∈ N) :
    Submodule (WordAlgebra ι) M where
  carrier := N
  add_mem' := N.add_mem
  zero_mem' := N.zero_mem
  smul_mem' p _ hx := smul_mem_of_forall_ofWord_smul_mem hN p hx

@[simp] theorem mem_submoduleOfLetterInvariant {N : Submodule ℂ M}
    {hN : ∀ (i : ι), ∀ x ∈ N, (ofWord [i] : WordAlgebra ι) • x ∈ N} {x : M} :
    x ∈ submoduleOfLetterInvariant N hN ↔ x ∈ N := Iff.rfl

end WordAlgebra

open WordAlgebra Matrix

variable {I V : Type} [Fintype V] [DecidableEq V]

/-- The representation of the free monoid on words attached to a tensor, sending the word `w`
to the linear map of `B^w = B^{i_1} ⋯ B^{i_N}`. -/
noncomputable def wordRep (B : I → Matrix V V ℂ) : Representation ℂ (FreeMonoid I) (V → ℂ) :=
  FreeMonoid.lift fun i => Matrix.toLin' (B i)

lemma wordRep_of (B : I → Matrix V V ℂ) (i : I) :
    (wordRep B) (FreeMonoid.of i) = Matrix.toLin' (B i) :=
  FreeMonoid.lift_eval_of _ _

lemma wordRep_ofList (B : I → Matrix V V ℂ) (w : List I) :
    (wordRep B) (FreeMonoid.ofList w) = Matrix.toLin' (w.map B).prod := by
  induction w with
  | nil => simp [FreeMonoid.ofList_nil, Module.End.one_eq_id]
  | cons i w ih =>
    rw [FreeMonoid.ofList_cons, map_mul, ih, wordRep_of, List.map_cons, List.prod_cons,
      Matrix.toLin'_mul, Module.End.mul_eq_comp]

/-- The word-algebra module `V → ℂ` of a tensor. -/
abbrev WordModule (B : I → Matrix V V ℂ) := (wordRep B).asModule

/-- Identification of the module with the coordinate space. -/
noncomputable abbrev WordModule.toVec (B : I → Matrix V V ℂ) : WordModule B ≃ₗ[ℂ] (V → ℂ) :=
  (wordRep B).asModuleEquiv

lemma asModuleEquiv_ofWord_smul (B : I → Matrix V V ℂ) (w : List I) (v : WordModule B) :
    (wordRep B).asModuleEquiv (ofWord w • v) = (w.map B).prod *ᵥ (wordRep B).asModuleEquiv v := by
  rw [Representation.asModuleEquiv_map_smul, ofWord, Representation.asAlgebraHom_of, wordRep_ofList,
    Matrix.toLin'_apply]

/-- The action of the word algebra on `V → ℂ` is conjugate to matrix-vector multiplication. -/
lemma lsmul_wordModule_ofWord (B : I → Matrix V V ℂ) (w : List I) :
    Algebra.lsmul ℂ ℂ (WordModule B) (ofWord w : WordAlgebra I) =
      (wordRep B).asModuleEquiv.symm.conj (Matrix.toLin' (w.map B).prod) := by
  ext v
  rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply, Algebra.lsmul_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_symm, LinearEquiv.eq_symm_apply,
    asModuleEquiv_ofWord_smul, Matrix.toLin'_apply]

/-- The word traces of the module are the periodic coefficients `tr (B^w)`. -/
lemma traceWord_wordModule (B : I → Matrix V V ℂ) (w : List I) :
    traceWord (WordModule B) w = Matrix.trace (w.map B).prod := by
  rw [traceWord_def, lsmul_wordModule_ofWord, LinearMap.trace_conj',
    LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ V), LinearMap.toMatrix_eq_toMatrix',
    LinearMap.toMatrix'_toLin']

lemma traceChar_wordModule_ofWord (B : I → Matrix V V ℂ) (w : List I) :
    traceChar (WordModule B) (ofWord w) = Matrix.trace (w.map B).prod :=
  traceWord_wordModule B w

/-- The action of a one-letter word is multiplication by the corresponding matrix. -/
theorem asModuleEquiv_letter_smul (B : I → Matrix V V ℂ) (i : I) (v : WordModule B) :
    (wordRep B).asModuleEquiv ((ofWord [i] : WordAlgebra I) • v) =
      B i *ᵥ (wordRep B).asModuleEquiv v := by
  rw [asModuleEquiv_ofWord_smul]
  simp

/-- Every vector is reached from a nonzero vector by some matrix. -/
lemma exists_matrix_mulVec_eq {v : V → ℂ} (hv : v ≠ 0) (u : V → ℂ) :
    ∃ X : Matrix V V ℂ, X *ᵥ v = u := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    exact hv (funext fun j => not_not.1 (not_exists.1 h j))
  refine ⟨Matrix.of fun a b => if b = j then u a / v j else 0, ?_⟩
  ext a
  simp [Matrix.mulVec, dotProduct, Finset.sum_ite_eq', div_mul_cancel₀ _ hj]

/-- A nonzero invariant subspace is invariant under the span of the letters,
so it is the full coordinate space when the letters span all matrices. -/
theorem simple_wordModule [Nonempty V] (B : I → Matrix V V ℂ)
    (hL : Submodule.span ℂ (Set.range B) = ⊤) :
    IsSimpleModule (WordAlgebra I) (WordModule B) := by
  have : Nontrivial (V → ℂ) := inferInstance
  have : Nontrivial (WordModule B) := (wordRep B).asModuleEquiv.toEquiv.nontrivial
  rw [isSimpleModule_iff]
  refine ⟨fun K => ?_⟩
  by_cases hK : K = ⊥
  · exact Or.inl hK
  right
  obtain ⟨v, hvK, hv0⟩ := (Submodule.ne_bot_iff K).1 hK
  rw [eq_top_iff]
  intro u _
  obtain ⟨X, hX⟩ := exists_matrix_mulVec_eq (v := (wordRep B).asModuleEquiv v) (by simpa using hv0)
    ((wordRep B).asModuleEquiv u)
  have hmem : ∀ Y ∈ Submodule.span ℂ (Set.range B),
      (wordRep B).asModuleEquiv.symm (Y *ᵥ (wordRep B).asModuleEquiv v) ∈ K := by
    intro Y hY
    induction hY using Submodule.span_induction with
    | mem Y hY =>
      obtain ⟨σ, rfl⟩ := hY
      have := K.smul_mem (ofWord [σ]) hvK
      rwa [← asModuleEquiv_letter_smul, LinearEquiv.symm_apply_apply]
    | zero => simp
    | add Y Z _ _ hY hZ =>
      rw [Matrix.add_mulVec, map_add]
      exact K.add_mem hY hZ
    | smul c Y _ hY =>
      rw [Matrix.smul_mulVec, map_smul, ← algebraMap_smul (WordAlgebra I) c]
      exact K.smul_mem (algebraMap ℂ (WordAlgebra I) c) hY
  have := hmem X (hL ▸ Submodule.mem_top)
  rwa [hX, LinearEquiv.symm_apply_apply] at this

/-- Transport invariant complements to submodules of the word algebra. -/
theorem semisimple_wordModule (A : I → Matrix V V ℂ)
    (hred : ∀ U : Submodule ℂ (V → ℂ), (∀ i x, x ∈ U → A i *ᵥ x ∈ U) →
      ∃ W : Submodule ℂ (V → ℂ), IsCompl U W ∧ ∀ i x, x ∈ W → A i *ᵥ x ∈ W) :
    IsSemisimpleModule (WordAlgebra I) (WordModule A) := by
  rw [isSemisimpleModule_iff]
  refine ⟨fun K => ?_⟩
  let e := WordModule.toVec A
  let p := (K.restrictScalars ℂ).map e.toLinearMap
  have hinv (i : I) (v : V → ℂ) (hv : v ∈ p) : A i *ᵥ v ∈ p := by
    obtain ⟨w, hw, rfl⟩ := hv
    exact ⟨(ofWord [i] : WordAlgebra I) • w, K.smul_mem _ hw, asModuleEquiv_letter_smul A i w⟩
  obtain ⟨q, hpq, hq⟩ := hred p hinv
  let N : Submodule ℂ (WordModule A) := q.comap e.toLinearMap
  have hN (i : I) (v : WordModule A) (hv : v ∈ N) : (ofWord [i] : WordAlgebra I) • v ∈ N := by
    change (wordRep A).asModuleEquiv (ofWord [i] • v) ∈ q
    rw [asModuleEquiv_letter_smul]
    exact hq i _ hv
  refine ⟨submoduleOfLetterInvariant N hN, ?_⟩
  rw [← Submodule.isCompl_restrictScalars_iff ℂ]
  have hK : K.restrictScalars ℂ = p.comap e.toLinearMap :=
    (Submodule.comap_map_eq_of_injective e.injective _).symm
  rw [hK]
  exact (Submodule.orderIsoMapComap e).symm.isCompl hpq

end ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility.MPO

module

public import MPO.Character
public import MPO.Injectivity
public import MPO.Stationary
public import MPO.Metric
public import MPO.Blocking
public import MPO.Product

/-!
# Simultaneous maps for all channels

Identification by positive traces takes place on the cut. Composing
the resulting projections and inclusions with the cut maps returns
to the bond of the blocked stack. All formulas below use the same maps.
-/

public section

namespace ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility.MPO

open scoped Matrix Kronecker ComplexOrder

variable {P V K S : Type} [Fintype V] [DecidableEq V] [Fintype S] {dim : S → ℕ}

/-- Equations (12), (15)–(17) after resolving the core into the labelled
channels. We keep extraction for one letter available for the metric step. -/
structure Fusion (C : Tensor P V) (B : (z : S) → Tensor P (Fin (dim z))) where
  f : ∀ z, Matrix (Fin (dim z)) V ℂ
  g : ∀ z, Matrix V (Fin (dim z)) ℂ
  single : ∀ z i j, f z * C i j * g z = B z i j
  extract : ∀ z n, ∀ i j, f z * block C n i j * g z = block (B z) n i j
  reconstruct : ∀ i j k l, C k l * C i j = C k l * (∑ z, g z * f z) * C i j
  broken : ∀ z, BrokenZipper C (B z) (f z) (g z)

/-- Pull the coordinate maps of a single module isomorphism back to the
original bond. The insertion need only act as the identity between letters. -/
theorem pullback [Fintype K] [DecidableEq K]
    (C : Tensor P V) (B : (z : S) → Tensor P (Fin (dim z))) (c : Cut (letters C) K)
    (f : ∀ z, Matrix (Fin (dim z)) K ℂ) (g : ∀ z, Matrix K (Fin (dim z)) ℂ)
    (hfg : ∀ z, f z * g z = 1) (hgf : (∑ z, g z * f z) = 1)
    (hf : ∀ z p, f z * c.letter p = letters (B z) p * f z)
    (hg : ∀ z p, c.letter p * g z = g z * letters (B z) p) :
    Nonempty (Fusion C B) := by
  let F := fun z => f z * c.f
  let G := fun z => c.g * g z
  have move (z : S) (w : List (P × P)) :
      f z * (w.map c.letter).prod = (w.map (letters (B z))).prod * f z := by
    induction w with
    | nil => simp
    | cons p w ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← Matrix.mul_assoc,
        hf, Matrix.mul_assoc, ih, Matrix.mul_assoc]
  have word (z : S) (w : List (P × P)) :
      F z * (w.map (letters C)).prod * G z = (w.map (letters (B z))).prod := by
    calc
      _ = f z * (c.f * (w.map (letters C)).prod * c.g) * g z := by
        simp only [F, G, Matrix.mul_assoc]
      _ = _ := by rw [c.extract, move, Matrix.mul_assoc, hfg, Matrix.mul_one]
  have total : (∑ z, G z * F z) = c.g * c.f := by
    calc
      _ = c.g * (∑ z, g z * f z) * c.f := by
        simp only [G, F, Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc]
      _ = _ := by rw [hgf, Matrix.mul_one]
  refine ⟨⟨F, G, ?_, ?_, ?_, ?_⟩⟩
  · intro z i j
    simpa [letters] using word z [(i,j)]
  · intro z n i j
    simpa only [block, List.map_reverse, List.map_ofFn, Function.comp_def, letters] using
      word z (List.ofFn fun t : Fin n => (i t, j t)).reverse
  · intro i j k l
    rw [total]
    exact (c.insert (k,l) (i,j)).symm
  · intro z i j k l
    constructor
    · calc
        F z * C k l * C i j = f z * (c.f * C k l * C i j) := by
          simp only [F, Matrix.mul_assoc]
        _ = (f z * c.letter (k,l)) * c.f * C i j := by
          simpa only [letters, Matrix.mul_assoc] using
            congrArg (fun M => f z * M) (c.fusion (k,l) (i,j))
        _ = B z k l * F z * C i j := by rw [hf]; simp only [letters, F, Matrix.mul_assoc]
    · calc
        C k l * C i j * G z = (C k l * C i j * c.g) * g z := by
          simp only [G, Matrix.mul_assoc]
        _ = C k l * c.g * (c.letter (i,j) * g z) := by
          simpa only [letters, Matrix.mul_assoc] using
            congrArg (fun M => M * g z) (c.splitting (k,l) (i,j))
        _ = C k l * G z * B z i j := by rw [hg]; simp only [letters, G, Matrix.mul_assoc]

/-- The common kernel of the reduced family vanishes by the dual stationary
equation. Thus positive traces already determine the representation. -/
theorem fusion [Fintype P] [DecidableEq P] [Nonempty P]
    [∀ z, Nonempty (Fin (dim z))]
    (C : Tensor P V) (B : (z : S) → Tensor P (Fin (dim z)))
    (L R : Matrix V V ℂ) (hL : L.PosDef) (hR : R.PosDef)
    (hCL : Detaches (fromLeft C) L) (hCR : Detaches (fromRight C) R)
    (hspan : ∀ z, Submodule.span ℂ (Set.range (letters (B z))) = ⊤)
    (htr : ∀ w : List (P × P), w ≠ [] →
      (w.map (letters C)).prod.trace = ∑ z, (w.map (letters (B z))).prod.trace) :
    Nonempty (Fusion C B) := by
  obtain ⟨k, ⟨c⟩⟩ := exists_cut (letters C)
  obtain ⟨J, H, hJ, hH, hleft, hright⟩ := c.stationary hL hR hCL hCR
  have hd : (Fintype.card P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨f, g, hfg, hgf, hf, hg⟩ := split_letters c.letter (fun z => letters (B z))
    (stationary_complement c.letter hJ hH hleft hright)
    (kernel_zero c.letter hH hd hright) hspan
    (fun w hw => (c.trace_word w hw).trans (htr w hw))
  exact pullback C B c f g hfg hgf hf hg

/-- The two-site result, before weakening the block length to an existential.
The physical and virtual index types can be arbitrary finite sets. -/
theorem compatible_two {W : Type} [Fintype W] [DecidableEq W] [Fintype P] [DecidableEq P]
    (X : InjectiveTensor P V) (Y : InjectiveTensor P W)
    (Z : (z : S) → InjectiveTensor P (Fin (dim z))) (hX : Topological X) (hY : Topological Y)
    (periodic : ∀ n, 0 < n → ∀ i j, (block (stack X.tensor Y.tensor) n i j).trace =
      ∑ z, (block (Z z).tensor n i j).trace) :
    ∃ f g, Compatible (block (stack X.tensor Y.tensor) 2) (fun z => block (Z z).tensor 2)
      (X.leftBoundary ⊗ₖ Y.leftBoundary) (X.rightBoundary ⊗ₖ Y.rightBoundary)
      (fun z => (Z z).leftBoundary) (fun z => (Z z).rightBoundary) f g := by
  have : Nonempty P := physical_nonempty X
  have (z : S) : Nonempty (Fin (dim z)) := bond_nonempty (Z z)
  let C := block (stack X.tensor Y.tensor) 2
  let B := fun z => block (Z z).tensor 2
  have hL := X.perron.1.kronecker Y.perron.1
  have hR := X.perron.2.1.kronecker Y.perron.2.1
  obtain ⟨hl, hr, hl', hr'⟩ := stack_detaches X Y hX hY
  have hs (z : S) : Submodule.span ℂ (Set.range (letters (B z))) = ⊤ :=
    span_two _ (Z z).injective
  obtain ⟨F⟩ := fusion C B _ _ hL hR hl hr hs
    (periodic_two _ (fun z => (Z z).tensor) periodic)
  refine ⟨F.f, F.g, fun z n _ => F.extract z n, F.reconstruct, fun z => ⟨F.broken z, ?_⟩⟩
  obtain ⟨μ, hμL, hμR⟩ := perron_two (Z z)
  exact metric C (B z) _ _ _ _ (F.f z) (F.g z) hL hR (Z z).perron.1 (Z z).perron.2.1
    (hs z) μ hμL hμR hl hr hl' hr' (F.single z) (F.broken z)

end ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility.MPO

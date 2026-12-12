module

public import ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility.Definition
public import MPO.Fusion

@[expose] public section

namespace ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility

open scoped BigOperators Kronecker

/-- Atlas 111. Every periodic fusion rule (V.1) of two topological injective MPOs
into a nonempty finite family of injective channels admits simultaneous fusion and
splitting maps satisfying (V.2)–(V.6) after one common positive literal blocking. -/
theorem fusion_splitting_compatibility (d x y m : ℕ) (dim : Fin (m + 1) → ℕ)
    (X : InjectiveTensor (Fin d) (Fin x)) (Y : InjectiveTensor (Fin d) (Fin y))
    (Z : (z : Fin (m + 1)) → InjectiveTensor (Fin d) (Fin (dim z)))
    (hX : Topological X) (hY : Topological Y)
    (periodic : ∀ n, 0 < n → ∀ i j, (block (stack X.tensor Y.tensor) n i j).trace =
      ∑ z, (block (Z z).tensor n i j).trace) :
    ∃ b : ℕ, 0 < b ∧ ∃ f g,
      Compatible (block (stack X.tensor Y.tensor) b) (fun z => block (Z z).tensor b)
        (X.leftBoundary ⊗ₖ Y.leftBoundary) (X.rightBoundary ⊗ₖ Y.rightBoundary)
        (fun z => (Z z).leftBoundary) (fun z => (Z z).rightBoundary) f g := by
  exact ⟨2, by decide, MPO.compatible_two X Y Z hX hY periodic⟩

end ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility

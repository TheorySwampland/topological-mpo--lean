module

public import MPO.Fusion

/-!
# The two positive coefficients in the coordinates of the challenge

This downstream calculation applies to any compatible maps at two sites.
It makes explicit both the blocked transfer eigenvalue and all four
free-index identities with the coefficients of manuscript equation (23).
-/

public section

namespace ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility.MPO

open scoped Kronecker Matrix ComplexOrder

/-- The two left constants can be chosen equal, as can the two right ones.
The factor in the denominator is the physical dimension after blocking.
The eigenmatrices in these identities are the supplied trace-one matrices. -/
theorem endpoint_two {P Xb Yb S : Type} [Fintype P] [DecidableEq P]
    [Fintype Xb] [DecidableEq Xb] [Fintype Yb] [DecidableEq Yb] [Fintype S]
    {dim : S → ℕ} (X : InjectiveTensor P Xb) (Y : InjectiveTensor P Yb)
    (Z : (z : S) → InjectiveTensor P (Fin (dim z))) (hX : Topological X) (hY : Topological Y)
    (f : ∀ z, Matrix (Fin (dim z)) (Xb × Yb) ℂ)
    (g : ∀ z, Matrix (Xb × Yb) (Fin (dim z)) ℂ)
    (h : Compatible (block (stack X.tensor Y.tensor) 2) (fun z => block (Z z).tensor 2)
      (X.leftBoundary ⊗ₖ Y.leftBoundary) (X.rightBoundary ⊗ₖ Y.rightBoundary)
      (fun z => (Z z).leftBoundary) (fun z => (Z z).rightBoundary) f g) (z : S) :
    let C := block (stack X.tensor Y.tensor) 2
    let B := block (Z z).tensor 2
    let L := X.leftBoundary ⊗ₖ Y.leftBoundary
    let R := X.rightBoundary ⊗ₖ Y.rightBoundary
    let D : ℂ := Fintype.card (Fin 2 → P)
    let a := (f z * (∑ j, fromLeft C j j L) * (f z)ᴴ).trace / D
    let b := ((g z)ᴴ * (∑ j, fromRight C j j R) * g z).trace / D
    (∑ j, fromLeft B j j (Z z).leftBoundary) = D • (Z z).leftBoundary ∧
    (∑ j, fromRight B j j (Z z).rightBoundary) = D • (Z z).rightBoundary ∧
    0 < a ∧ 0 < b ∧ ∀ j k,
      f z * fromLeft C j k L * (f z)ᴴ = a • fromLeft B j k (Z z).leftBoundary ∧
      (g z)ᴴ * fromRight C j k R * g z = b • fromRight B j k (Z z).rightBoundary ∧
      f z * fromLeft (Function.swap C) j k L * (f z)ᴴ =
        a • fromLeft (Function.swap B) j k (Z z).leftBoundary ∧
      (g z)ᴴ * fromRight (Function.swap C) j k R * g z =
        b • fromRight (Function.swap B) j k (Z z).rightBoundary := by
  have : Nonempty P := physical_nonempty X
  have : Nonempty (Fin (dim z)) := bond_nonempty (Z z)
  let C := block (stack X.tensor Y.tensor) 2
  let B := block (Z z).tensor 2
  have ext (i j) : f z * C i j * g z = B i j := by
    simpa [block, List.ofFn_succ, C, B] using h.1 z 1 (by decide) (fun _ => i) (fun _ => j)
  obtain ⟨hl, hr, hl', hr'⟩ := stack_detaches X Y hX hY
  obtain ⟨μ, hμl, hμr⟩ := perron_two (Z z)
  have hL := X.perron.1.kronecker Y.perron.1
  have hR := X.perron.2.1.kronecker Y.perron.2.1
  have hs := span_two _ (Z z).injective
  have hb := (h.2.2 z).1
  have hD := (Metric.boundary_ray C B _ _ _ (f z) (g z) hL (Z z).perron.1
    (Z z).perron.2.1 hs μ hμl hμr hl ext (fun i j k l => (hb i j k l).1)).1
  refine ⟨hD.symm ▸ hμl, hD.symm ▸ hμr, ?_⟩
  simpa only [(Z z).perron.2.2.1, (Z z).perron.2.2.2.1, div_one] using
    metric_values C B _ _ _ _ (f z) (g z) hL hR (Z z).perron.1 (Z z).perron.2.1
      hs μ hμl hμr hl hr hl' hr' ext hb

end ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility.MPO

module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Finite matrix contractions for Atlas 111

Coordinates in orthonormal physical and bond bases for Inamura, arXiv:2602.12053v3,
Definitions IV.1 and V.1–V.3, pp. 16–18 and 34–35. A virtual matrix acts from the
left bond to the right bond, so a site farther to the right multiplies on the left.
-/

@[expose] public section

namespace ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility

open scoped BigOperators Kronecker ComplexOrder

/-- A letter with physical output `i` and input `j` is a matrix on the virtual bond. -/
abbrev Tensor (P V : Type) : Type := P → P → Matrix V V ℂ

variable {P V W : Type} [Fintype P] [Fintype V] [DecidableEq V]

/-- Literal blocking (IV.3). The legs on the blocked site carry words of length `b`.
The periodic coefficient is the ordinary trace of the resulting matrix. -/
noncomputable def block (A : Tensor P V) (b : ℕ) : Tensor (Fin b → P) V :=
  fun i j => (List.ofFn (fun t => A (i t) (j t))).reverse.prod

/-- Stack `X` over `Y` and sum the intermediate physical index, as on the left of (V.1). -/
noncomputable def stack (X : Tensor P V) (Y : Tensor P W) : Tensor P (V × W) :=
  fun i j => ∑ k, (X i k) ⊗ₖ (Y k j)

/-- Input-resolved contraction against a left boundary, with the physical output summed.
Swapping the two physical slots gives the contraction with the input summed. -/
noncomputable def fromLeft (A : Tensor P V) (j k : P) (L : Matrix V V ℂ) : Matrix V V ℂ :=
  ∑ i, A i j * L * (A i k).conjTranspose

/-- The reflected contraction at the right boundary in (IV.6), with the same free indices. -/
noncomputable def fromRight (A : Tensor P V) (j k : P) (R : Matrix V V ℂ) : Matrix V V ℂ :=
  ∑ i, (A i k).conjTranspose * R * A i j

/-- Injectivity of the virtual-to-physical flattening, written using the nondegenerate
trace pairing on the virtual matrix space (Sec. IV.1). -/
def FlatteningInjective (A : Tensor P V) : Prop :=
  Function.Injective (fun M : Matrix V V ℂ => fun i j => (A i j * M).trace)

/-- The trace-one positive left and right Perron matrices (IV.4–IV.6).
In finite dimension their common eigenvalue is the spectral radius exactly when it is
nonnegative and bounds the modulus of every eigenvalue of the transfer map. -/
def PerronPair (A : Tensor P V) (L R : Matrix V V ℂ) : Prop :=
  L.PosDef ∧ R.PosDef ∧ L.trace = 1 ∧ R.trace = 1 ∧
    ∃ ρ : ℝ, 0 ≤ ρ ∧
      (∑ j, fromLeft A j j L) = (ρ : ℂ) • L ∧
      (∑ j, fromRight A j j R) = (ρ : ℂ) • R ∧
      ∀ (μ : ℂ) (M : Matrix V V ℂ), M ≠ 0 →
        (∑ j, fromLeft A j j M) = μ • M → ‖μ‖ ≤ ρ

/-- One injective MPO, together with its prescribed positive boundary representatives. -/
structure InjectiveTensor (P V : Type) [Fintype P] [Fintype V] [DecidableEq V] where
  /-- The one-site tensor in the chosen orthonormal physical and virtual bases. -/
  tensor : Tensor P V
  /-- The positive trace-one matrix on the left virtual bond, propagated by (IV.6). -/
  leftBoundary : Matrix V V ℂ
  /-- The positive trace-one matrix on the right bond, propagated by the adjoint transfer map. -/
  rightBoundary : Matrix V V ℂ
  injective : FlatteningInjective tensor
  perron : PerronPair tensor leftBoundary rightBoundary

/-- Each equation in IV.10–IV.11 detaches the physical leg closest to the boundary.
The straight wire on the right of the diagram has components given by the Kronecker delta. -/
def Detaches [DecidableEq P] (K : P → P → Matrix V V ℂ → Matrix V V ℂ)
    (B : Matrix V V ℂ) : Prop :=
  ∀ i j u v, K u v (K i j B) = if i = j then K u v B else 0

/-- Both boundary orientations in (IV.10), then both orientations with reversed
physical layers in (IV.11). -/
def Topological [DecidableEq P] (A : InjectiveTensor P V) : Prop :=
  Detaches (fromLeft A.tensor) A.leftBoundary ∧
  Detaches (fromRight A.tensor) A.rightBoundary ∧
  Detaches (fromLeft (Function.swap A.tensor)) A.leftBoundary ∧
  Detaches (fromRight (Function.swap A.tensor)) A.rightBoundary

/-- The two equations in (V.4), with the same pair of blocked sites on both sides. -/
def BrokenZipper [Fintype W] (C : Tensor P W) (Z : Tensor P V)
    (f : Matrix V W ℂ) (g : Matrix W V ℂ) : Prop :=
  ∀ i j k l,
    f * C k l * C i j = Z k l * f * C i j ∧
    C k l * C i j * g = C k l * g * Z i j

/-- The four open-index identities (V.5)–(V.6). `C` is the stack of the two blocked
inputs, and `L,R` are the products of their respective Perron matrices. Each of the four
constants is a complex unit and is independent of the free physical indices. -/
def TwoSidedZipper [Fintype W] (C : Tensor P W) (Z : Tensor P V)
    (L R : Matrix W W ℂ) (Lz Rz : Matrix V V ℂ)
    (f : Matrix V W ℂ) (g : Matrix W V ℂ) : Prop :=
  ∃ aL aR bL bR : ℂˣ, ∀ j k,
    f * fromLeft C j k L * f.conjTranspose = (aL : ℂ) • fromLeft Z j k Lz ∧
    g.conjTranspose * fromRight C j k R * g = (aR : ℂ) • fromRight Z j k Rz ∧
    f * fromLeft (Function.swap C) j k L * f.conjTranspose =
      (bL : ℂ) • fromLeft (Function.swap Z) j k Lz ∧
    g.conjTranspose * fromRight (Function.swap C) j k R * g =
      (bR : ℂ) • fromRight (Function.swap Z) j k Rz

/-- (V.2) for every positive length, (V.3) with the channel sum between two sites,
and the two zipper conditions for each channel. All use the supplied maps. -/
def Compatible {S : Type} [Fintype S] {dim : S → ℕ} [Fintype W] [DecidableEq W]
    (C : Tensor P W) (Z : (z : S) → Tensor P (Fin (dim z)))
    (L R : Matrix W W ℂ) (Lz Rz : (z : S) → Matrix (Fin (dim z)) (Fin (dim z)) ℂ)
    (f : (z : S) → Matrix (Fin (dim z)) W ℂ) (g : (z : S) → Matrix W (Fin (dim z)) ℂ) : Prop :=
  (∀ z n, 0 < n → ∀ i j, f z * block C n i j * g z = block (Z z) n i j) ∧
  (∀ i j k l, C k l * C i j = C k l * (∑ z, g z * f z) * C i j) ∧
  ∀ z, BrokenZipper C (Z z) (f z) (g z) ∧
    TwoSidedZipper C (Z z) L R (Lz z) (Rz z) (f z) (g z)

end ResearchAtlas.Atlas0111TopologicalMpoFusionSplittingCompatibility

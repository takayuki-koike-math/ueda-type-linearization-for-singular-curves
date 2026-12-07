module
public import UedaTypeLinearization.Background.AnalyticRestrictionSequence
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Algebra.Category.Grp.AB

/-! Coherence is stated by finite type and local finite relations, not by
an extension conclusion. The rings and kernels are actual sheaves.
The finite-presentation shorthand is deliberately not substituted for
coherence without proving or assuming coherence of the structure sheaf. -/
@[expose] public section
open Set TopologicalSpace CategoryTheory Limits
open scoped Manifold ContDiff
namespace Ueda.AnalyticSheaf
noncomputable section

variable {Y : Type} [TopologicalSpace Y]
variable (R : TopCat.Sheaf RingCat (TopCat.of Y))

/-- The textbook finite-type and finite-relations definition of a coherent
module sheaf. Relations are checked for every finite tuple on every open set. -/
def Coherent (M : SheafOfModules.{0} R) : Prop :=
  M.IsFiniteType ∧ ∀ (U : Opens Y) (n : ℕ)
    (φ : SheafOfModules.free (Fin n) (R := R.over U) ⟶ M.over U),
    (kernel φ).IsFiniteType

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

/-- A relatively closed locally analytic subset, expressed with finite
ambient holomorphic equations. No dimension or Cartier condition occurs. -/
def LocallyAnalytic (D : Opens X) (Z : Set D) : Prop :=
  ∀ p ∈ Z, ∃ (V : Set X) (hV : IsOpen V), (p : X) ∈ V ∧ V ⊆ D ∧
    ∃ (n : ℕ) (f : Fin n → X → ℂ),
      (∀ i, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (f i) V) ∧
      ∀ q : D, (q : X) ∈ V → (q ∈ Z ↔ ∀ i, f i q = 0)

end
end Ueda.AnalyticSheaf

namespace Ueda.Background
open AnalyticSheaf
/-- Oka's second coherence theorem on complex surfaces: the full ideal
sheaf of any closed analytic subset is coherent. This is an explicit
external theorem argument, not a global axiom. -/
def OkaSecondCoherence : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
    (D : Opens X) (Z : Set D), IsClosed Z → LocallyAnalytic (E := ℂ × ℂ) D Z →
      Coherent (structureSheaf (E := ℂ × ℂ) D) (idealSheaf D Z)
end Ueda.Background

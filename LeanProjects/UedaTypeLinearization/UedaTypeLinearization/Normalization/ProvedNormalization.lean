module
public import UedaTypeLinearization.Normalization.GlobalRiemann
public import UedaTypeLinearization.Background.CurveNormalizationStatement

/-! The full, unchanged C12 contract for reduced analytic curves in complex
surfaces. Distinct local branches are glued into a Hausdorff Riemann surface;
the constructed map is holomorphic, proper, surjective, and has finite fibres.
Primeness refers to the actual full vanishing ideal in the holomorphic stalk.
There is no independent normalization or other named background premise. -/
@[expose] public section
open Set
open scoped Topology Manifold ContDiff
namespace Ueda.Normalization
noncomputable section
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

def normalizedCurve (C : Set X) (hC : Geometry.ReducedAnalyticCurve C) :
    Geometry.NormalizedCurve C where
  Source := BranchSource C hC
  map := BranchSource.point hC
  holomorphic := BranchSource.ambientMap_holomorphic hC
  proper := BranchSource.point_proper hC
  surjective := BranchSource.point_surjective hC
  finite_fibres := BranchSource.point_finite_fibres hC
  one_branch := BranchSource.eq_of_point_eq_of_prime hC

end
end Ueda.Normalization

namespace Ueda.Background
variable (X : Type) [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

/-- C12, with exactly its previous type, now proved from the constructed
convergent branch discs. Neither Cartan B nor triangulation is needed. -/
theorem reducedCurveNormalization_proved : ReducedCurveNormalization X :=
  fun C hC => ⟨Normalization.normalizedCurve C hC⟩

/-- The equivalent one-dimensional presentation of C12 is also discharged. -/
theorem curveNormalizationOneDimensionalConsequences_proved :
    CurveNormalizationOneDimensionalConsequences X :=
  (curveNormalizationOneDimensionalConsequences_iff X).mpr
    (reducedCurveNormalization_proved X)

end Ueda.Background

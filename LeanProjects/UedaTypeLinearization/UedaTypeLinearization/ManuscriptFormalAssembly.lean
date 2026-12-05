module
public import UedaTypeLinearization.Formal.AmbientFlatGerms

/-! Ordinary Cartier atlases and arbitrary flat extensions on genuine
formal completions; all choices compared without quantitative hypotheses. -/

@[expose] public section
open Set CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda.Manuscript
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] (C : Set X)
  (hC : Geometry.ReducedAnalyticCurve C)
  (hCartier : Background.ReducedCurveLocalEquations X)
  (hReduced : Background.ReducedCurveGeneratorsReduced X)

theorem infiniteType_iff_classes_equal (L : Flat.NeighborhoodPresentation C) :
    InfiniteType C hC hCartier hReduced L ↔ divisorClass C hC hCartier hReduced = L.formalClass :=
  div_eq_one

theorem comparison_is_tensor (L : Flat.NeighborhoodPresentation C) :
    Formal.TensorRepresents C (divisorClass C hC hCartier hReduced) L.formalClass⁻¹
      (comparisonClass C hC hCartier hReduced L) := by
  change Formal.TensorRepresents C _ _ (_ / _)
  rw [div_eq_mul_inv]
  exact Formal.lineClass_mul_tensor C _ _

end
end Ueda.Manuscript

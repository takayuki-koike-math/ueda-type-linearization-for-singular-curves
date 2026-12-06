module
public import UedaTypeLinearization.CoverConstruction.NormalizationGeometry

/-! An equivalent, more explicit presentation of C12. The accepted geometric
content is finite normalization in dimension one, INCLUDING the standard
Riemann-surface and branch consequences. This does not purport to formalize
coherence of the normalization sheaf or derive C12 from that assertion alone. -/
@[expose] public section
open Set
open scoped Topology Manifold ContDiff
namespace Ueda.Geometry
noncomputable section
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

structure FiniteRiemannNormalization (C : Set X) where
  Source : Type
  [topology : TopologicalSpace Source]
  [charted : ChartedSpace ℂ Source]
  [manifold : IsManifold 𝓘(ℂ) ∞ Source]
  [hausdorff : T2Space Source]
  map : Source → C
  holomorphic : ContMDiff 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ (fun y => (map y).val)
  proper : IsProperMap map
  surjective : Function.Surjective map
  finite_fibres : ∀ x : C, (map ⁻¹' {x}).Finite

attribute [instance] FiniteRiemannNormalization.topology FiniteRiemannNormalization.charted
  FiniteRiemannNormalization.manifold FiniteRiemannNormalization.hausdorff

def FiniteRiemannNormalization.SeparatesBranches {C : Set X}
    (N : FiniteRiemannNormalization C) : Prop :=
  ∀ y z, N.map y = N.map z →
    (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C (N.map y).val).IsPrime → y = z

def NormalizedCurve.toFiniteRiemann {C : Set X} (N : NormalizedCurve C) :
    FiniteRiemannNormalization C where
  Source := N.Source
  map := N.map
  holomorphic := N.holomorphic
  proper := N.proper
  surjective := N.surjective
  finite_fibres := N.finite_fibres

theorem NormalizedCurve.toFiniteRiemann_separatesBranches {C : Set X}
    (N : NormalizedCurve C) : N.toFiniteRiemann.SeparatesBranches := N.one_branch

def FiniteRiemannNormalization.toNormalizedCurve {C : Set X}
    (N : FiniteRiemannNormalization C) (h : N.SeparatesBranches) : NormalizedCurve C where
  Source := N.Source
  map := N.map
  holomorphic := N.holomorphic
  proper := N.proper
  surjective := N.surjective
  finite_fibres := N.finite_fibres
  one_branch := h

end
end Ueda.Geometry

namespace Ueda.Background
open Set
open scoped Manifold ContDiff
variable (X : Type) [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

/-- The one-dimensional geometric consequences of ANNS III.2.167 (Oka III),
including normal-curve smoothness and the local-branch implication explicitly.
This is equivalent to C12, not a new independent background input. -/
def CurveNormalizationOneDimensionalConsequences : Prop :=
  ∀ C : Set X, Geometry.ReducedAnalyticCurve C →
    ∃ N : Geometry.FiniteRiemannNormalization C, N.SeparatesBranches

theorem curveNormalizationOneDimensionalConsequences_iff :
    CurveNormalizationOneDimensionalConsequences X ↔ ReducedCurveNormalization X := by
  constructor
  · intro h C hC
    obtain ⟨N, hN⟩ := h C hC
    exact ⟨N.toNormalizedCurve hN⟩
  · intro h C hC
    obtain ⟨N⟩ := h C hC
    exact ⟨N.toFiniteRiemann, N.toFiniteRiemann_separatesBranches⟩

end Ueda.Background

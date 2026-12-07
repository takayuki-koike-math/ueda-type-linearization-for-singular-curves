module
public import UedaTypeLinearization.Background.NormalizedCurveFlatTopology
public import Mathlib.Topology.Connected.LocallyPathConnected

@[expose] public section
open Set Topology
open scoped Manifold ContDiff
namespace Ueda.Geometry
noncomputable section
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] {C : Set X}

theorem NormalizedCurve.locallyPathConnectedSpace (N : NormalizedCurve C) :
    LocallyPathConnectedSpace C := by
  letI : LocallyPathConnectedSpace N.Source := ChartedSpace.locallyPathConnectedSpace ℂ N.Source
  exact (N.proper.isClosedMap.isQuotientMap N.proper.continuous N.surjective).locallyPathConnectedSpace

end
end Ueda.Geometry

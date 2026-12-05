module
public import UedaTypeLinearization.ManuscriptTheoremsAssembly
public import UedaTypeLinearization.Literature.ReferenceMetricUeda

/-! Theorem 1.2 with only the approved reference-metric smooth estimate.
The original ordinary normal/Picard and intrinsic formal conditions remain. -/
@[expose] public section
open Set
open scoped Topology Manifold ContDiff
namespace Ueda.Manuscript
noncomputable section
open Literature
set_option backward.isDefEq.respectTransparency false

variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

/-- Manuscript endpoint: the published analytic input may specify one
reference metric per fixed disc cover; all metric changes are proved. -/
theorem theorem_1_2_reference
    (B : Geometry.ClassicalCoverFacts X)
    (hExtension : Background.SurfaceFlatNeighborhoodExtension X)
    (hNoeth : Background.SurfacePointNoetherian X)
    (hmax : Background.CompactReducedNormRigidity X)
    (C : Set X) (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (Pic : Ordinary.PicardTheory C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : Geometry.ManuscriptNormalPresentation C hC B.cartier B.reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ Pic.unitary)
    (hEuclidean : Background.UnitaryPicardEuclideanPresentation X)
    (d : Ordinary.EuclideanPicardMetric Pic)
    (hD : letI := d.metric
      Ordinary.IsDiophantine (⟨Ordinary.manuscriptNormalClass A0, hflat⟩ : Pic.UnitaryClass))
    (hNormalization : Background.ReducedCurveNormalization X)
    (hCurveMetric : Background.CompactCurveFlatMetric X)
    (hRiemannMetric : ∀ N : Geometry.NormalizedCurve C,
      Background.CompactRiemannFlatMetric N.Source)
    (hLie : Background.FlatHomExponential)
    (hReference : ∀ N : Geometry.NormalizedCurve C, ReferenceMetricUeda N.Source)
    (hconn : IsConnected C) (hlocal : Geometry.CurveLocallyIrreducible C) :
    Manuscript.InfiniteTypeOfNormal C hC B.cartier B.reduced Pic A0 ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C :=
  Manuscript.theorem_1_2_intrinsic B hExtension hNoeth hmax C hC hcompact Pic N A0 hflat
    hEuclidean d hD hNormalization hCurveMetric hRiemannMetric hLie
    (fun N => smoothUniformUeda_of_reference hLie (hReference N)) hconn hlocal


end
end Ueda.Manuscript

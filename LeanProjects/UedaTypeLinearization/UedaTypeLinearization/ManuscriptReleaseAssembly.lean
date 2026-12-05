module
public import UedaTypeLinearization.ManuscriptReferenceAssembly
public import UedaTypeLinearization.Topology.CompactCochainContinuityProof

/-! Release entry points. BG-019 is supplied by a proof. The smooth analytic
estimate is requested only for one reference metric, independently of the
general-complex-manifold L2 theorem. Theorem 1.1 is re-exported unchanged. -/
@[expose] public section
open Set CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section
open Geometry Literature
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] {C : Set X}

/-- Any two ordinary flat normal extensions have isomorphic neighborhood
germs, without assuming compact-cochain continuity. -/
theorem Ordinary.extension_germ_independent_proved
    (P : Ordinary.PicardTheory C) (N : Ordinary.PicardClass C)
    (hmax : Background.CompactReducedNormRigidity X)
    (hC : ReducedAnalyticCurve C) (hc : IsCompact C)
    (L M : Ordinary.ExtensionOf P N) : Nonempty (Flat.GermIso L.val M.val) :=
  Ordinary.extension_germ_independent P N (compactUnitaryCochainContinuity X)
    hmax hC hc L M

namespace Manuscript
/-- The constructed extension and every chosen extension agree near C;
the former BG-019 premise has been discharged. -/
theorem constructed_extension_germ_comparison_proved
    (B : ClassicalCoverFacts X) {C : Set X} (hC : ReducedAnalyticCurve C)
    {Λ : Type} (V : Λ → Set X) (hV : ∀ a, IsOpen (V a))
    (T : Conormal.UnitarySheafPresentation C V hV (Conormal.normalModuleSheaf (E := ℂ × ℂ) C))
    (Pic : Ordinary.PicardTheory C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : ManuscriptNormalPresentation C hC B.cartier B.reduced N)
    (hmax : Background.CompactReducedNormRigidity X) (hc : IsCompact C)
    {R : Type} (H : Flat.NeighborhoodCocycleExtension C V
      (recoveredCenterFraming B hC V hV T).transition R)
    (L : Ordinary.ExtensionOf Pic (Ordinary.manuscriptNormalClass A0)) :
    Nonempty (Flat.GermIso H.normalModel L.val) :=
  constructed_extension_germ_comparison B hC V hV T Pic N A0
    (compactUnitaryCochainContinuity X) hmax hc H L

/-- Arbitrary-extension version of Theorem 1.2 with a reference-metric
literature estimate. Its formal condition retains its original meaning. -/
theorem theorem_1_2_reference_arbitrary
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
    (hconn : IsConnected C) (hlocal : Geometry.CurveLocallyIrreducible C)
    (L : Ordinary.ExtensionOf Pic (Ordinary.manuscriptNormalClass A0)) :
    Manuscript.InfiniteType C hC B.cartier B.reduced L.val ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C := by
  have hi := infiniteTypeOfNormal_iff_arbitrary C hC B.cartier B.reduced Pic A0 hmax hcompact L
  exact hi.symm.trans (theorem_1_2_reference B hExtension hNoeth hmax C hC hcompact Pic N A0
    hflat hEuclidean d hD hNormalization hCurveMetric hRiemannMetric hLie hReference hconn hlocal)

end Manuscript
end
end Ueda

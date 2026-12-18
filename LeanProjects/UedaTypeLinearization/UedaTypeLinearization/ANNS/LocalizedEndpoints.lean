module
public import UedaTypeLinearization.ANNS.UedaEndpoints
public import UedaTypeLinearization.ANNS.CurveBridge

@[expose] public section

/-! Theorem 1.2 with C13 and C18 specialized to the single curve C.
Adapted from Takayuki Koike, Ueda-type linearization for singular curves,
commit 0409621b26163ebdd4a39d6f710a0d99fa247510. Source paths below are
relative to LeanProjects/UedaTypeLinearization/UedaTypeLinearization/.
All existing names and the original assembly remain available. -/
set_option linter.style.haveILetI false

-- OrdinaryDiophantinePicardAssembly.lean
section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Ordinary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option Elab.async false

variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  {C : Set X} (P : PicardTheory C)
  (hmax : Background.CompactReducedNormRigidity X)
  (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
  (hEuclidean : Background.UnitaryPresentationAt C)

def fullEuclideanCover_atCurve (d : EuclideanPicardMetric P) : FullEuclideanCover P d :=
  (hEuclidean P
    (fun _ V hV hc => P.toUnitary_injective hmax hC hcompact V hV hc) d).some

variable {hC}
  {hCartier : Background.ReducedCurveLocalEquations X}
  {hReduced : Background.ReducedCurveGeneratorsReduced X}
  {N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C)}
  (A : Geometry.ManuscriptNormalPresentation C hC hCartier hReduced N)

include hmax hcompact hEuclidean in
theorem exists_diophantine_normal_presentation_atCurve
    (hflat : manuscriptNormalClass A ∈ P.unitary) (d : EuclideanPicardMetric P)
    (hD : letI := d.metric; IsDiophantine (⟨manuscriptNormalClass A, hflat⟩ : P.UnitaryClass)) :
    ∃ (R : Type) (_ : Fintype R) (V : R → Set X) (hV : ∀ r, IsOpen (V r))
      (T : Conormal.UnitarySheafPresentation C V hV (Conormal.normalModuleSheaf (E := ℂ × ℂ) C))
      (Q : Flat.EuclideanClassMetric (fun r => (Subtype.val : C → X) ⁻¹' V r))
      (c alpha : ℝ), 0 < c ∧ 0 < alpha ∧
        (letI := Q.metric
          ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ (-alpha) ≤ Main.powerDistance (Flat.classOf _ T.transition) n) := by
  let F := fullEuclideanCover_atCurve P hmax hC hcompact hEuclidean d
  let L := normalLine C hC hCartier hReduced
  have hf : classOf C L ∈ P.unitary := (manuscriptNormalClass_eq A) ▸ hflat
  have he : (⟨classOf C L, hf⟩ : P.UnitaryClass) = ⟨manuscriptNormalClass A, hflat⟩ :=
    Subtype.ext (manuscriptNormalClass_eq A).symm
  have hd : letI := d.metric; IsDiophantine (⟨classOf C L, hf⟩ : P.UnitaryClass) := by
    letI := d.metric
    exact (congrArg IsDiophantine he).mpr hD
  obtain ⟨T, c, alpha, hc, ha, hl⟩ := F.exists_diophantine_presentation L hf hd
  exact ⟨F.cover.Index, F.finite, F.cover.domain, F.cover.isOpen, T, F.sourceMetric,
    c, alpha, hc, ha, hl⟩

end
end Ueda.Ordinary
end

-- NormalizedCechAssembly.lean
section
open Set
open scoped Manifold ContDiff
namespace Ueda.Geometry
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X Λ J K : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  {C : Set X} {p : J → X} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
  {frames : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (V a) (hV a))}
  {A : Conormal.FramedAuxiliaryCover C p V hV frames K}

namespace FramedMixedCover
variable (G : FramedMixedCover A)

variable (T : Λ → Λ → X → ℂ)
  (hunit : ∀ a b x, x ∈ V a ∩ V b → ‖T a b x‖ = 1)

variable (hframe : ∀ a b x (hx : x ∈ C ∩ (V a ∩ V b)),
    (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C x)
      (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({x} : Set X) (T a b x))) •
        (frames b).atPoint ⟨⟨x, hx.1⟩, hx.2.2⟩ 1 =
      (frames a).atPoint ⟨⟨x, hx.1⟩, hx.2.1⟩ 1)

end FramedMixedCover

variable {I : Type} {U : I → Set X} {N : NormalizedCurve C}

theorem NormalizedDiscCover.construct_estimates_atCurve [Fintype I]
    (D : NormalizedDiscCover N U)
    (hCurveMetric : Background.CurveFlatMetricAt C)
    (hRiemannMetric : Background.CompactRiemannFlatMetric N.Source)
    (hLie : Background.FlatHomExponential)
    (hUeda : Background.SmoothUniformUeda N.Source)
    (_hC : ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (hconn : IsConnected C) (hlocal : CurveLocallyIrreducible C)
    (hU : ∀ j, IsOpen (U j)) (hcover : C ⊆ ⋃ j, U j) :
    Nonempty (NormalizedEstimateData D) := by
  obtain ⟨Q⟩ := hCurveMetric I U hU hcover
  obtain ⟨E, _⟩ := D.construct_estimates_for_metric Q hRiemannMetric hLie hUeda
    hcompact hconn hlocal
  exact ⟨E⟩


namespace FramedMixedCover
variable (G : FramedMixedCover A) (T : Λ → Λ → X → ℂ)
  (hunit : ∀ a b x, x ∈ V a ∩ V b → ‖T a b x‖ = 1)
  (hT : CenterTransitionLaw G.domain (G.matrixTransition T))


variable (hframe : ∀ a b x (hx : x ∈ C ∩ (V a ∩ V b)),
    (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C x)
      (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({x} : Set X) (T a b x))) •
        (frames b).atPoint ⟨⟨x, hx.1⟩, hx.2.2⟩ 1 =
      (frames a).atPoint ⟨⟨x, hx.1⟩, hx.2.1⟩ 1)

theorem exists_normalizedEstimateData_atCurve
    (hNormalization : Background.ReducedCurveNormalization X)
    (hCurveMetric : Background.CurveFlatMetricAt C)
    (hRiemannMetric : ∀ N : NormalizedCurve C, Background.CompactRiemannFlatMetric N.Source)
    (hLie : Background.FlatHomExponential)
    (hUeda : ∀ N : NormalizedCurve C, Background.SmoothUniformUeda N.Source)
    (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (hconn : IsConnected C) (hlocal : CurveLocallyIrreducible C) :
    ∃ (N : NormalizedCurve C) (D : NormalizedDiscCover N G.domain),
      Nonempty (NormalizedEstimateData D) := by
  obtain ⟨N, ⟨D⟩⟩ := G.normalizedDiscCover hNormalization hC hcompact
  exact ⟨N, D, D.construct_estimates_atCurve hCurveMetric (hRiemannMetric N) hLie (hUeda N)
    hC hcompact hconn hlocal G.isOpen G.covers⟩

end FramedMixedCover

namespace ConnectedFramedMixedCover
variable (G : ConnectedFramedMixedCover A)

end ConnectedFramedMixedCover

end
end Ueda.Geometry
end

-- GeometricClassAssembly.lean
section
open Set
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Conormal
variable {X Λ : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]


namespace FlatFraming
variable {C : Set X} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
  {frames : ∀ a, Frame (E := ℂ × ℂ) C (centerOpen C (V a) (hV a))}
  (F : FlatFraming C V hV frames)

end FlatFraming
end Conormal

namespace Geometry.ConnectedFramedMixedCover
variable {X Λ J K : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  {C : Set X} {p : J → X} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
  {frames : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (V a) (hV a))}
  {A : Conormal.FramedAuxiliaryCover C p V hV frames K}
  (G : ConnectedFramedMixedCover A) (F : Conormal.FlatFraming C V hV frames)

variable (hNoeth : Background.SurfacePointNoetherian X)
  (hmax : Background.CompactReducedNormRigidity X)
  (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C)

theorem diophantine_original_model_atCurve
    (hNormalization : Background.ReducedCurveNormalization X)
    (hCurveMetric : Background.CurveFlatMetricAt C)
    (hRiemannMetric : ∀ N : NormalizedCurve C, Background.CompactRiemannFlatMetric N.Source)
    (hLie : Background.FlatHomExponential)
    (hUeda : ∀ N : NormalizedCurve C, Background.SmoothUniformUeda N.Source)
    (hconn : IsConnected C) (hlocal : CurveLocallyIrreducible C)
    (Q0 : Flat.EuclideanClassMetric (fun a => (Subtype.val : C → X) ⁻¹' V a))
    (c alpha : ℝ) (hc : 0 < c) (ha : 0 < alpha)
    (hlower : letI := Q0.metric
      ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ (-alpha) ≤ Main.powerDistance F.normalClass n) :
    ∃ (N : NormalizedCurve C) (D : NormalizedDiscCover N G.cover.domain)
      (Q : NormalizedEstimateData D) (c' : ℝ) (hc' : 0 < c')
      (hlower' : letI := Q.sourceMetric.metric
        ∀ n : ℕ, 0 < n → c' * (n : ℝ) ^ (-alpha) ≤
          Main.powerDistance (G.cover.correctionClass F.scalar F.unit
            (G.cover.lawOfAmbientCocycle F.transition)) n),
      let P := G.diophantinePrepared F.scalar F.frame F.unit
        (G.cover.lawOfAmbientCocycle F.transition) hNoeth hmax hC hcompact
        Q hlocal c' alpha hc' hlower'
      P.InfiniteType ↔ Nonempty (Main.LinearizedSystem P) := by
  obtain ⟨N, D, ⟨Q⟩⟩ := G.cover.exists_normalizedEstimateData_atCurve hNormalization hCurveMetric
    hRiemannMetric hLie hUeda hC hcompact hconn hlocal
  obtain ⟨c', hc', hlower'⟩ := G.cover.diophantine_on_constructed_cover F.transition
    Q0 Q.sourceMetric hLie c alpha hc hlower
  exact ⟨N, D, Q, c', hc', hlower', G.diophantine_infiniteType_iff_linearized
    F.scalar F.frame F.unit (G.cover.lawOfAmbientCocycle F.transition)
    hNoeth hmax hC hcompact Q hlocal c' alpha hc' hlower' ha⟩

end Geometry.ConnectedFramedMixedCover
end
end Ueda
end

-- FormalCartierAssembly.lean
section
open Set
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace Geometry.ConnectedFramedMixedCover
variable {X Λ J K : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  {C : Set X} {p : J → X} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
  {frames : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (V a) (hV a))}
  {A : Conormal.FramedAuxiliaryCover C p V hV frames K}
  (G : ConnectedFramedMixedCover A) (F : Conormal.FlatFraming C V hV frames)
  (hNoeth : Background.SurfacePointNoetherian X)
  (hmax : Background.CompactReducedNormRigidity X)
  (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C)

theorem diophantine_original_cartier_model_atCurve
    (hNormalization : Background.ReducedCurveNormalization X)
    (hCurveMetric : Background.CurveFlatMetricAt C)
    (hRiemannMetric : ∀ N : NormalizedCurve C, Background.CompactRiemannFlatMetric N.Source)
    (hLie : Background.FlatHomExponential)
    (hUeda : ∀ N : NormalizedCurve C, Background.SmoothUniformUeda N.Source)
    (hconn : IsConnected C) (hlocal : CurveLocallyIrreducible C)
    (Q0 : Flat.EuclideanClassMetric (fun a => (Subtype.val : C → X) ⁻¹' V a))
    (c alpha : ℝ) (hc : 0 < c) (ha : 0 < alpha)
    (hlower : letI := Q0.metric
      ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ (-alpha) ≤ Main.powerDistance F.normalClass n) :
    ∃ (N : NormalizedCurve C) (D : NormalizedDiscCover N G.cover.domain)
      (Q : NormalizedEstimateData D) (c' : ℝ) (hc' : 0 < c')
      (hlower' : letI := Q.sourceMetric.metric
        ∀ n : ℕ, 0 < n → c' * (n : ℝ) ^ (-alpha) ≤
          Main.powerDistance (G.cover.correctionClass F.scalar F.unit
            (G.cover.lawOfAmbientCocycle F.transition)) n),
      let P := G.diophantinePrepared F.scalar F.frame F.unit
        (G.cover.lawOfAmbientCocycle F.transition) hNoeth hmax hC hcompact
        Q hlocal c' alpha hc' hlower'
      (Formal.HasFormalCartierTrivialization P G.cover.center_has_empty_interior ↔ P.InfiniteType) ∧
      (Formal.HasFormalCartierTrivialization P G.cover.center_has_empty_interior ↔ Nonempty (Main.LinearizedSystem P)) := by
  obtain ⟨N, D, Q, c', hc', hlower', hiff⟩ :=
    G.diophantine_original_model_atCurve F hNoeth hmax hC hcompact hNormalization hCurveMetric
      hRiemannMetric hLie hUeda hconn hlocal Q0 c alpha hc ha hlower
  refine ⟨N, D, Q, c', hc', hlower', ?_⟩
  let P := G.diophantinePrepared F.scalar F.frame F.unit
    (G.cover.lawOfAmbientCocycle F.transition) hNoeth hmax hC hcompact Q hlocal c' alpha hc' hlower'
  have hformal : Formal.HasFormalCartierTrivialization P G.cover.center_has_empty_interior ↔ P.InfiniteType := by
    constructor
    · intro H
      exact Formal.infiniteType_of_formal P ((Formal.unnormalized_iff_normalized P G.cover.center_has_empty_interior hmax hC).mp ((Formal.cartierTrivialization_iff_unnormalized P G.cover.center_has_empty_interior).mp H)) (fun _ => trivial)
    · intro H
      obtain ⟨L⟩ := hiff.mp H
      exact (Formal.cartierTrivialization_iff_unnormalized P G.cover.center_has_empty_interior).mpr (Formal.unnormalized_of_normalized P (Formal.formal_of_linearized L G.cover.center_has_empty_interior))
  exact ⟨hformal, hformal.trans hiff⟩

end Geometry.ConnectedFramedMixedCover

namespace Geometry
variable {X Λ : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

end Geometry
end
end Ueda
end

-- ManuscriptDefiningAssembly.lean
section
open Set
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace Geometry.ConnectedFramedMixedCover
variable {X Λ J K : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  {C : Set X} {p : J → X} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
  {frames : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (V a) (hV a))}
  {A : Conormal.FramedAuxiliaryCover C p V hV frames K}
  (G : ConnectedFramedMixedCover A) (F : Conormal.FlatFraming C V hV frames)
  (hNoeth : Background.SurfacePointNoetherian X)
  (hmax : Background.CompactReducedNormRigidity X)
  (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C)

theorem diophantine_original_defining_model_atCurve
    (hNormalization : Background.ReducedCurveNormalization X)
    (hCurveMetric : Background.CurveFlatMetricAt C)
    (hRiemannMetric : ∀ N : NormalizedCurve C, Background.CompactRiemannFlatMetric N.Source)
    (hLie : Background.FlatHomExponential)
    (hUeda : ∀ N : NormalizedCurve C, Background.SmoothUniformUeda N.Source)
    (hconn : IsConnected C) (hlocal : CurveLocallyIrreducible C)
    (Q0 : Flat.EuclideanClassMetric (fun a => (Subtype.val : C → X) ⁻¹' V a))
    (c alpha : ℝ) (hc : 0 < c) (ha : 0 < alpha)
    (hlower : letI := Q0.metric
      ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ (-alpha) ≤ Main.powerDistance F.normalClass n) :
    ∃ (N : NormalizedCurve C) (D : NormalizedDiscCover N G.cover.domain)
      (Q : NormalizedEstimateData D) (c' : ℝ) (hc' : 0 < c')
      (hlower' : letI := Q.sourceMetric.metric
        ∀ n : ℕ, 0 < n → c' * (n : ℝ) ^ (-alpha) ≤
          Main.powerDistance (G.cover.correctionClass F.scalar F.unit
            (G.cover.lawOfAmbientCocycle F.transition)) n),
      let P := G.diophantinePrepared F.scalar F.frame F.unit
        (G.cover.lawOfAmbientCocycle F.transition) hNoeth hmax hC hcompact
        Q hlocal c' alpha hc' hlower'
      (Formal.HasFormalCartierTrivialization P G.cover.center_has_empty_interior ↔ P.InfiniteType) ∧
      (Formal.HasFormalCartierTrivialization P G.cover.center_has_empty_interior ↔
        Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C) := by
  obtain ⟨N, D, Q, c', hc', hlower', hinf, hlin⟩ :=
    G.diophantine_original_cartier_model_atCurve F hNoeth hmax hC hcompact hNormalization hCurveMetric
      hRiemannMetric hLie hUeda hconn hlocal Q0 c alpha hc ha hlower
  let P := G.diophantinePrepared F.scalar F.frame F.unit
    (G.cover.lawOfAmbientCocycle F.transition) hNoeth hmax hC hcompact Q hlocal c' alpha hc' hlower'
  exact ⟨N, D, Q, c', hc', hlower', hinf, hinf.trans
    (P.infiniteType_iff_finiteFlat_of_linearization hmax hC G.cover.center_has_empty_interior
      (fun _ => trivial) (hinf.symm.trans hlin))⟩

end Geometry.ConnectedFramedMixedCover

namespace Geometry
variable {X Λ : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]


end Geometry
end
end Ueda
end

-- CenterFlatEntryAssembly.lean
section
open Set
open scoped Topology Manifold ContDiff
namespace Ueda.Geometry
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {X Λ : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem exists_diophantine_model_from_center_flat_frames_atCurve
    (B : ClassicalCoverFacts X)
    (hExtension : Background.SurfaceFlatNeighborhoodExtension X)
    (hNoeth : Background.SurfacePointNoetherian X)
    (hmax : Background.CompactReducedNormRigidity X)
    (C : Set X) (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (V : Λ → Set X) (hV : ∀ a, IsOpen (V a)) (hcover : C ⊆ ⋃ a, V a)
    (frames : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (V a) (hV a)))
    (F : Conormal.CenterFlatFraming C V hV frames)
    (hNormalization : Background.ReducedCurveNormalization X)
    (hCurveMetric : Background.CurveFlatMetricAt C)
    (hRiemannMetric : ∀ N : NormalizedCurve C, Background.CompactRiemannFlatMetric N.Source)
    (hLie : Background.FlatHomExponential)
    (hUeda : ∀ N : NormalizedCurve C, Background.SmoothUniformUeda N.Source)
    (hconn : IsConnected C) (hlocal : CurveLocallyIrreducible C)
    (Q0 : Flat.EuclideanClassMetric (fun a => (Subtype.val : C → X) ⁻¹' V a))
    (c alpha : ℝ) (hc : 0 < c) (ha : 0 < alpha)
    (hlower : letI := Q0.metric
      ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ (-alpha) ≤ Main.powerDistance F.normalClass n) :
    letI : Fintype ↥(singularSet C) := singularFintype B.singularLocus hC hcompact
    ∃ (R : Type) (_ : Fintype R) (H : Flat.NeighborhoodCocycleExtension C V F.transition R)
      (s : Finset (Σ r : R, ↥(C ∩ H.domain r)))
      (A : Conormal.FramedAuxiliaryCover C (fun p : singularSet C => (p : X))
        H.domain H.isOpen (F.extendedFrames H) (↥(singularSet C) ⊕ ↥s))
      (G : ConnectedFramedMixedCover A)
      (N : NormalizedCurve C) (D : NormalizedDiscCover N G.cover.domain)
      (Q : NormalizedEstimateData D) (c' : ℝ) (hc' : 0 < c')
      (hlower' : letI := Q.sourceMetric.metric
        ∀ n : ℕ, 0 < n → c' * (n : ℝ) ^ (-alpha) ≤
          Main.powerDistance (G.cover.correctionClass (F.extendedFraming H).scalar
            (F.extendedFraming H).unit
            (G.cover.lawOfAmbientCocycle (F.extendedFraming H).transition)) n),
      let F' := F.extendedFraming H
      let P := G.diophantinePrepared F'.scalar F'.frame F'.unit
        (G.cover.lawOfAmbientCocycle F'.transition) hNoeth hmax hC hcompact
        Q hlocal c' alpha hc' hlower'
      (Formal.HasFormalCartierTrivialization P G.cover.center_has_empty_interior ↔ P.InfiniteType) ∧
      (Formal.HasFormalCartierTrivialization P G.cover.center_has_empty_interior ↔
        Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C) := by
  classical
  letI : Fintype ↥(singularSet C) := singularFintype B.singularLocus hC hcompact
  obtain ⟨R, hR, ⟨H⟩⟩ := F.exists_extension hExtension hC hcompact hcover
  letI := hR
  obtain ⟨S⟩ := hCurveMetric R H.domain H.isOpen H.covers
  obtain ⟨d, hd, hdlower⟩ := H.diophantine_transport Q0 S hLie c alpha hc hlower
  obtain ⟨s, A, ⟨G⟩⟩ := exists_geometric_connectedFramedMixedCover B.stein B.preparation
    B.simpleFibres B.analytic B.cartier B.reduced B.singularLocus B.jacobian
    C hC hcompact H.domain H.isOpen H.covers (F.extendedFrames H)
  obtain ⟨N, D, Q, c', hc', hlower', hinf, hflat⟩ :=
    G.diophantine_original_defining_model_atCurve (F.extendedFraming H) hNoeth hmax hC hcompact
      hNormalization hCurveMetric hRiemannMetric hLie hUeda hconn hlocal S d alpha hd ha hdlower
  exact ⟨R, hR, H, s, A, G, N, D, Q, c', hc', hlower', hinf, hflat⟩

end
end Ueda.Geometry
end

-- NormalFlatEntryAssembly.lean
section
open Set CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda.Geometry
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option Elab.async false
variable {X Λ : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
theorem exists_diophantine_picard_model_from_normal_sheaf_atCurve
    (B : ClassicalCoverFacts X)
    (hExtension : Background.SurfaceFlatNeighborhoodExtension X)
    (hNoeth : Background.SurfacePointNoetherian X)
    (hmax : Background.CompactReducedNormRigidity X)
    (C : Set X) (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (V : Λ → Set X) (hV : ∀ a, IsOpen (V a))
    (M : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (T : Conormal.UnitarySheafPresentation C V hV M)
    (e : M ≅ Conormal.normalModuleSheaf (E := ℂ × ℂ) C)
    (hNormalization : Background.ReducedCurveNormalization X)
    (hCurveMetric : Background.CurveFlatMetricAt C)
    (hRiemannMetric : ∀ N : NormalizedCurve C, Background.CompactRiemannFlatMetric N.Source)
    (hLie : Background.FlatHomExponential)
    (hUeda : ∀ N : NormalizedCurve C, Background.SmoothUniformUeda N.Source)
    (hconn : IsConnected C) (hlocal : CurveLocallyIrreducible C)
    (Q0 : Flat.EuclideanClassMetric (fun a => (Subtype.val : C → X) ⁻¹' V a))
    (c alpha : ℝ) (hc : 0 < c) (ha : 0 < alpha)
    (hlower : letI := Q0.metric
      ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ (-alpha) ≤ Main.powerDistance (Flat.classOf _ T.transition) n) :
    let D0 := fun p : C => (B.cartier C hC p).some.toPrincipal
    let hd := Conormal.classical_biduality C hC B.cartier B.reduced
    let Tc := T.recoveredPresentation e hd D0
    let F := Tc.centerFraming (Iso.refl _) D0
    letI : Fintype ↥(singularSet C) := singularFintype B.singularLocus hC hcompact
    ∃ (R : Type) (_ : Fintype R) (H : Flat.NeighborhoodCocycleExtension C V F.transition R)
      (s : Finset (Σ r : R, ↥(C ∩ H.domain r)))
      (A : Conormal.FramedAuxiliaryCover C (fun p : singularSet C => (p : X))
        H.domain H.isOpen (F.extendedFrames H) (↥(singularSet C) ⊕ ↥s))
      (G : ConnectedFramedMixedCover A)
      (N : NormalizedCurve C) (D : NormalizedDiscCover N G.cover.domain)
      (Q : NormalizedEstimateData D) (c' : ℝ) (hc' : 0 < c')
      (hlower' : letI := Q.sourceMetric.metric
        ∀ n : ℕ, 0 < n → c' * (n : ℝ) ^ (-alpha) ≤
          Main.powerDistance (G.cover.correctionClass (F.extendedFraming H).scalar
            (F.extendedFraming H).unit
            (G.cover.lawOfAmbientCocycle (F.extendedFraming H).transition)) n),
      let F' := F.extendedFraming H
      let P := G.diophantinePrepared F'.scalar F'.frame F'.unit
        (G.cover.lawOfAmbientCocycle F'.transition) hNoeth hmax hC hcompact
        Q hlocal c' alpha hc' hlower'
      (Formal.PicardComparisonIsTrivial P G.cover.center_has_empty_interior ↔ P.InfiniteType) ∧
      (Formal.PicardComparisonIsTrivial P G.cover.center_has_empty_interior ↔
        Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C) := by
  classical
  let D0 := fun p : C => (B.cartier C hC p).some.toPrincipal
  let hd := Conormal.classical_biduality C hC B.cartier B.reduced
  let Tc := T.recoveredPresentation e hd D0
  let F := Tc.centerFraming (Iso.refl _) D0
  letI : Fintype ↥(singularSet C) := singularFintype B.singularLocus hC hcompact
  have hlower0 : letI := Q0.metric
      ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ (-alpha) ≤ Main.powerDistance F.normalClass n := by
    letI := Q0.metric
    intro n hn
    exact (hlower n hn).trans_eq
      (congrArg (fun x => Main.powerDistance x n) (T.recovered_normal_class e hd D0).symm)
  obtain ⟨R, hR, H, s, A, G, N, D, Q, c', hc', hlower', hinf, hflat⟩ :=
    exists_diophantine_model_from_center_flat_frames_atCurve B hExtension hNoeth hmax
      C hC hcompact V hV Tc.covers (Tc.frames (Iso.refl _) D0) F hNormalization hCurveMetric
      hRiemannMetric hLie hUeda hconn hlocal Q0 c alpha hc ha hlower0
  letI := hR
  refine ⟨R, hR, H, s, A, G, N, D, Q, c', hc', hlower', ?_, ?_⟩
  · exact (Formal.picardComparison_iff_cartier _ _).trans hinf
  · exact (Formal.picardComparison_iff_cartier _ _).trans hflat

end
end Ueda.Geometry
end

-- Ordinary/OrdinaryDiophantineEntry.lean
section
open Set CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda.Geometry
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option Elab.async false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem exists_diophantine_model_from_ordinary_picard_atCurve
    (B : ClassicalCoverFacts X)
    (hExtension : Background.SurfaceFlatNeighborhoodExtension X)
    (hNoeth : Background.SurfacePointNoetherian X)
    (hmax : Background.CompactReducedNormRigidity X)
    (C : Set X) (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (Pic : Ordinary.PicardTheory C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : ManuscriptNormalPresentation C hC B.cartier B.reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ Pic.unitary)
    (hEuclidean : Background.UnitaryPresentationAt C)
    (d : Ordinary.EuclideanPicardMetric Pic)
    (hD : letI := d.metric
      Ordinary.IsDiophantine (⟨Ordinary.manuscriptNormalClass A0, hflat⟩ : Pic.UnitaryClass))
    (hNormalization : Background.ReducedCurveNormalization X)
    (hCurveMetric : Background.CurveFlatMetricAt C)
    (hRiemannMetric : ∀ N : NormalizedCurve C, Background.CompactRiemannFlatMetric N.Source)
    (hLie : Background.FlatHomExponential)
    (hUeda : ∀ N : NormalizedCurve C, Background.SmoothUniformUeda N.Source)
    (hconn : IsConnected C) (hlocal : CurveLocallyIrreducible C) :
    ∃ (Λ : Type) (_ : Fintype Λ) (V : Λ → Set X) (hV : ∀ a, IsOpen (V a))
      (T : Conormal.UnitarySheafPresentation C V hV (Conormal.normalModuleSheaf (E := ℂ × ℂ) C))
      (Q0 : Flat.EuclideanClassMetric (fun a => (Subtype.val : C → X) ⁻¹' V a))
      (c alpha : ℝ) (_hc : 0 < c) (_ha : 0 < alpha)
      (_hlower : letI := Q0.metric
        ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ (-alpha) ≤ Main.powerDistance (Flat.classOf _ T.transition) n),
    let e := Iso.refl (Conormal.normalModuleSheaf (E := ℂ × ℂ) C)
    let D0 := fun p : C => (B.cartier C hC p).some.toPrincipal
    let hd := Conormal.classical_biduality C hC B.cartier B.reduced
    let Tc := T.recoveredPresentation e hd D0
    let F := Tc.centerFraming (Iso.refl _) D0
    letI : Fintype ↥(singularSet C) := singularFintype B.singularLocus hC hcompact
    ∃ (R : Type) (_ : Fintype R) (H : Flat.NeighborhoodCocycleExtension C V F.transition R)
      (s : Finset (Σ r : R, ↥(C ∩ H.domain r)))
      (A : Conormal.FramedAuxiliaryCover C (fun p : singularSet C => (p : X))
        H.domain H.isOpen (F.extendedFrames H) (↥(singularSet C) ⊕ ↥s))
      (G : ConnectedFramedMixedCover A)
      (N : NormalizedCurve C) (D : NormalizedDiscCover N G.cover.domain)
      (Q : NormalizedEstimateData D) (c' : ℝ) (hc' : 0 < c')
      (hlower' : letI := Q.sourceMetric.metric
        ∀ n : ℕ, 0 < n → c' * (n : ℝ) ^ (-alpha) ≤
          Main.powerDistance (G.cover.correctionClass (F.extendedFraming H).scalar
            (F.extendedFraming H).unit
            (G.cover.lawOfAmbientCocycle (F.extendedFraming H).transition)) n),
      let F' := F.extendedFraming H
      let P := G.diophantinePrepared F'.scalar F'.frame F'.unit
        (G.cover.lawOfAmbientCocycle F'.transition) hNoeth hmax hC hcompact
        Q hlocal c' alpha hc' hlower'
      (Formal.PicardComparisonIsTrivial P G.cover.center_has_empty_interior ↔ P.InfiniteType) ∧
      (Formal.PicardComparisonIsTrivial P G.cover.center_has_empty_interior ↔
        Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C) := by
  obtain ⟨Λ, hΛ, V, hV, T, Q0, c, alpha, hc, ha, hlower⟩ :=
    Ordinary.exists_diophantine_normal_presentation_atCurve Pic hmax hcompact hEuclidean A0 hflat d hD
  refine ⟨Λ, hΛ, V, hV, T, Q0, c, alpha, hc, ha, hlower, ?_⟩
  exact exists_diophantine_picard_model_from_normal_sheaf_atCurve B hExtension hNoeth hmax
    C hC hcompact V hV _ T (Iso.refl _) hNormalization hCurveMetric hRiemannMetric hLie hUeda
    hconn hlocal Q0 c alpha hc ha hlower

end
end Ueda.Geometry
end

-- Main/ManuscriptDiophantineTheorem.lean
section
open Set CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda.Manuscript
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option Elab.async false
open Geometry
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem theorem_1_2_atCurve
    (B : ClassicalCoverFacts X)
    (hExtension : Background.SurfaceFlatNeighborhoodExtension X)
    (hNoeth : Background.SurfacePointNoetherian X)
    (hmax : Background.CompactReducedNormRigidity X)
    (C : Set X) (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (Pic : Ordinary.PicardTheory C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : ManuscriptNormalPresentation C hC B.cartier B.reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ Pic.unitary)
    (hEuclidean : Background.UnitaryPresentationAt C)
    (d : Ordinary.EuclideanPicardMetric Pic)
    (hD : letI := d.metric
      Ordinary.IsDiophantine (⟨Ordinary.manuscriptNormalClass A0, hflat⟩ : Pic.UnitaryClass))
    (hNormalization : Background.ReducedCurveNormalization X)
    (hCurveMetric : Background.CurveFlatMetricAt C)
    (hRiemannMetric : ∀ N : NormalizedCurve C, Background.CompactRiemannFlatMetric N.Source)
    (hLie : Background.FlatHomExponential)
    (hUeda : ∀ N : NormalizedCurve C, Background.SmoothUniformUeda N.Source)
    (hconn : IsConnected C) (hlocal : CurveLocallyIrreducible C)
    (L : Ordinary.ExtensionOf Pic (Ordinary.manuscriptNormalClass A0)) :
    InfiniteType C hC B.cartier B.reduced L.val ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C := by
  obtain ⟨Λ, hΛ, V, hV, T, Q0, c, alpha, hc, ha, hlower, hmodel⟩ :=
    exists_diophantine_model_from_ordinary_picard_atCurve B hExtension hNoeth hmax C hC hcompact
      Pic N A0 hflat hEuclidean d hD hNormalization hCurveMetric hRiemannMetric hLie hUeda hconn hlocal
  letI := hΛ
  letI : Fintype ↥(singularSet C) := singularFintype B.singularLocus hC hcompact
  obtain ⟨R, hR, H, s, A, G, Nc, D, Q, c', hc', hlower', hformal, hflatOut⟩ := hmodel
  letI := hR
  let F := recoveredCenterFraming B hC V hV T
  let F' := F.extendedFraming H
  let P := G.diophantinePrepared F'.scalar F'.frame F'.unit
    (G.cover.lawOfAmbientCocycle F'.transition) hNoeth hmax hC hcompact Q hlocal c' alpha hc' hlower'
  have hn : Formal.normalLineClass P = H.normalModel.formalClass :=
    Formal.normalLineClass_of_ambient_refinement P H.domain H.isOpen H.covers H.transition
      G.cover.source G.cover.subordinate (by intro j k p; rfl)
  have hL := constructed_extension_matches_arbitrary B hC V hV T Pic N A0 hmax hcompact H L
  have hi := infiniteType_iff_prepared B.cartier B.reduced P hC L.val
    G.cover.center_has_empty_interior (hn.trans hL)
  exact hi.trans hflatOut

end
end Ueda.Manuscript
end

-- ManuscriptTheoremsAssembly.lean
section
open Set CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda.Manuscript
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option Elab.async false
open Geometry
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]


theorem theorem_1_2_intrinsic_atCurve
    (B : ClassicalCoverFacts X)
    (hExtension : Background.SurfaceFlatNeighborhoodExtension X)
    (hNoeth : Background.SurfacePointNoetherian X)
    (hmax : Background.CompactReducedNormRigidity X)
    (C : Set X) (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (Pic : Ordinary.PicardTheory C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : ManuscriptNormalPresentation C hC B.cartier B.reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ Pic.unitary)
    (hEuclidean : Background.UnitaryPresentationAt C)
    (d : Ordinary.EuclideanPicardMetric Pic)
    (hD : letI := d.metric
      Ordinary.IsDiophantine (⟨Ordinary.manuscriptNormalClass A0, hflat⟩ : Pic.UnitaryClass))
    (hNormalization : Background.ReducedCurveNormalization X)
    (hCurveMetric : Background.CurveFlatMetricAt C)
    (hRiemannMetric : ∀ N : NormalizedCurve C, Background.CompactRiemannFlatMetric N.Source)
    (hLie : Background.FlatHomExponential)
    (hUeda : ∀ N : NormalizedCurve C, Background.SmoothUniformUeda N.Source)
    (hconn : IsConnected C) (hlocal : CurveLocallyIrreducible C) :
    InfiniteTypeOfNormal C hC B.cartier B.reduced Pic A0 ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C := by
  obtain ⟨L⟩ := exists_normal_extension C hC hcompact hExtension B.cartier B.reduced Pic A0 hflat
  have hi := infiniteTypeOfNormal_iff_arbitrary C hC B.cartier B.reduced Pic A0 hmax hcompact L
  exact hi.trans (theorem_1_2_atCurve B hExtension hNoeth hmax C hC hcompact Pic N A0 hflat
    hEuclidean d hD hNormalization hCurveMetric hRiemannMetric hLie hUeda hconn hlocal L)

end
end Ueda.Manuscript
end

-- ManuscriptReferenceAssembly.lean
section
open Set
open scoped Topology Manifold ContDiff
namespace Ueda.Manuscript
noncomputable section
open Literature
set_option backward.isDefEq.respectTransparency false

variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]


theorem theorem_1_2_reference_atCurve
    (B : Geometry.ClassicalCoverFacts X)
    (hExtension : Background.SurfaceFlatNeighborhoodExtension X)
    (hNoeth : Background.SurfacePointNoetherian X)
    (hmax : Background.CompactReducedNormRigidity X)
    (C : Set X) (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (Pic : Ordinary.PicardTheory C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : Geometry.ManuscriptNormalPresentation C hC B.cartier B.reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ Pic.unitary)
    (hEuclidean : Background.UnitaryPresentationAt C)
    (d : Ordinary.EuclideanPicardMetric Pic)
    (hD : letI := d.metric
      Ordinary.IsDiophantine (⟨Ordinary.manuscriptNormalClass A0, hflat⟩ : Pic.UnitaryClass))
    (hNormalization : Background.ReducedCurveNormalization X)
    (hCurveMetric : Background.CurveFlatMetricAt C)
    (hRiemannMetric : ∀ N : Geometry.NormalizedCurve C,
      Background.CompactRiemannFlatMetric N.Source)
    (hLie : Background.FlatHomExponential)
    (hReference : ∀ N : Geometry.NormalizedCurve C, ReferenceMetricUeda N.Source)
    (hconn : IsConnected C) (hlocal : Geometry.CurveLocallyIrreducible C) :
    Manuscript.InfiniteTypeOfNormal C hC B.cartier B.reduced Pic A0 ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C :=
  Manuscript.theorem_1_2_intrinsic_atCurve B hExtension hNoeth hmax C hC hcompact Pic N A0 hflat
    hEuclidean d hD hNormalization hCurveMetric hRiemannMetric hLie
    (fun N => smoothUniformUeda_of_reference hLie (hReference N)) hconn hlocal


end
end Ueda.Manuscript
end

-- ManuscriptReleaseAssembly.lean
section
open Set CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section
open Geometry Literature
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] {C : Set X}


namespace Manuscript

theorem theorem_1_2_reference_arbitrary_atCurve
    (B : Geometry.ClassicalCoverFacts X)
    (hExtension : Background.SurfaceFlatNeighborhoodExtension X)
    (hNoeth : Background.SurfacePointNoetherian X)
    (hmax : Background.CompactReducedNormRigidity X)
    (C : Set X) (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (Pic : Ordinary.PicardTheory C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : Geometry.ManuscriptNormalPresentation C hC B.cartier B.reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ Pic.unitary)
    (hEuclidean : Background.UnitaryPresentationAt C)
    (d : Ordinary.EuclideanPicardMetric Pic)
    (hD : letI := d.metric
      Ordinary.IsDiophantine (⟨Ordinary.manuscriptNormalClass A0, hflat⟩ : Pic.UnitaryClass))
    (hNormalization : Background.ReducedCurveNormalization X)
    (hCurveMetric : Background.CurveFlatMetricAt C)
    (hRiemannMetric : ∀ N : Geometry.NormalizedCurve C,
      Background.CompactRiemannFlatMetric N.Source)
    (hLie : Background.FlatHomExponential)
    (hReference : ∀ N : Geometry.NormalizedCurve C, ReferenceMetricUeda N.Source)
    (hconn : IsConnected C) (hlocal : Geometry.CurveLocallyIrreducible C)
    (L : Ordinary.ExtensionOf Pic (Ordinary.manuscriptNormalClass A0)) :
    Manuscript.InfiniteType C hC B.cartier B.reduced L.val ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C := by
  have hi := infiniteTypeOfNormal_iff_arbitrary C hC B.cartier B.reduced Pic A0 hmax hcompact L
  exact hi.symm.trans (theorem_1_2_reference_atCurve B hExtension hNoeth hmax C hC hcompact Pic N A0
    hflat hEuclidean d hD hNormalization hCurveMetric hRiemannMetric hLie hReference hconn hlocal)

end Manuscript
end
end Ueda
end

-- ManuscriptUedaAssembly.lean
section
open Set
open scoped Topology Manifold ContDiff
namespace Ueda.Manuscript
noncomputable section
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]


theorem theorem_1_2_classical_atCurve
    (B : Geometry.ClassicalCoverFacts X)
    (hExtension : Background.SurfaceFlatNeighborhoodExtension X)
    (hNoeth : Background.SurfacePointNoetherian X)
    (hmax : Background.CompactReducedNormRigidity X)
    (C : Set X) (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (Pic : Ordinary.PicardTheory C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : Geometry.ManuscriptNormalPresentation C hC B.cartier B.reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ Pic.unitary)
    (hEuclidean : Background.UnitaryPresentationAt C)
    (d : Ordinary.EuclideanPicardMetric Pic)
    (hD : letI := d.metric
      Ordinary.IsDiophantine (⟨Ordinary.manuscriptNormalClass A0, hflat⟩ : Pic.UnitaryClass))
    (hNormalization : Background.ReducedCurveNormalization X)
    (hCurveMetric : Background.CurveFlatMetricAt C)
    (hRiemannMetric : ∀ N : Geometry.NormalizedCurve C,
      Background.CompactRiemannFlatMetric N.Source)
    (hLie : Background.FlatHomExponential)
    (hconn : IsConnected C) (hlocal : Geometry.CurveLocallyIrreducible C) :
    Manuscript.InfiniteTypeOfNormal C hC B.cartier B.reduced Pic A0 ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C :=
  theorem_1_2_reference_atCurve B hExtension hNoeth hmax C hC hcompact Pic N A0 hflat
    hEuclidean d hD hNormalization hCurveMetric hRiemannMetric hLie
    (fun R => referenceMetricUeda_proved (hRiemannMetric R) hLie) hconn hlocal


theorem theorem_1_2_classical_arbitrary_atCurve
    (B : Geometry.ClassicalCoverFacts X)
    (hExtension : Background.SurfaceFlatNeighborhoodExtension X)
    (hNoeth : Background.SurfacePointNoetherian X)
    (hmax : Background.CompactReducedNormRigidity X)
    (C : Set X) (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (Pic : Ordinary.PicardTheory C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : Geometry.ManuscriptNormalPresentation C hC B.cartier B.reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ Pic.unitary)
    (hEuclidean : Background.UnitaryPresentationAt C)
    (d : Ordinary.EuclideanPicardMetric Pic)
    (hD : letI := d.metric
      Ordinary.IsDiophantine (⟨Ordinary.manuscriptNormalClass A0, hflat⟩ : Pic.UnitaryClass))
    (hNormalization : Background.ReducedCurveNormalization X)
    (hCurveMetric : Background.CurveFlatMetricAt C)
    (hRiemannMetric : ∀ N : Geometry.NormalizedCurve C,
      Background.CompactRiemannFlatMetric N.Source)
    (hLie : Background.FlatHomExponential)
    (hconn : IsConnected C) (hlocal : Geometry.CurveLocallyIrreducible C)
    (L : Ordinary.ExtensionOf Pic (Ordinary.manuscriptNormalClass A0)) :
    Manuscript.InfiniteType C hC B.cartier B.reduced L.val ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C :=
  theorem_1_2_reference_arbitrary_atCurve B hExtension hNoeth hmax C hC hcompact Pic N A0 hflat
    hEuclidean d hD hNormalization hCurveMetric hRiemannMetric hLie
    (fun R => referenceMetricUeda_proved (hRiemannMetric R) hLie) hconn hlocal L

end
end Ueda.Manuscript
end

-- ManuscriptFoundationsAssembly.lean
section
open Set CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda.Manuscript
noncomputable section
open Geometry
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem theorem_1_2_foundations_atCurve
    (B : Geometry.ClassicalCoverFoundations X)
    (hExtension : Background.SurfaceFlatNeighborhoodExtension X)
    (hNoeth : Background.SurfacePointNoetherian X)
    (hmax : Background.CompactReducedNormRigidity X)
    (C : Set X) (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (Pic : Ordinary.PicardTheory C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : Geometry.ManuscriptNormalPresentation C hC B.cartier B.reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ Pic.unitary)
    (hEuclidean : Background.UnitaryPresentationAt C)
    (d : Ordinary.EuclideanPicardMetric Pic)
    (hD : letI := d.metric
      Ordinary.IsDiophantine (⟨Ordinary.manuscriptNormalClass A0, hflat⟩ : Pic.UnitaryClass))
    (hNormalization : Background.ReducedCurveNormalization X)
    (hCurveMetric : Background.CurveFlatMetricAt C)
    (hRiemannMetric : ∀ N : Geometry.NormalizedCurve C,
      Background.CompactRiemannFlatMetric N.Source)
    (hLie : Background.FlatHomExponential)
    (hconn : IsConnected C) (hlocal : Geometry.CurveLocallyIrreducible C) :
    Manuscript.InfiniteTypeOfNormal C hC B.cartier B.reduced Pic A0 ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C :=
  theorem_1_2_classical_atCurve B.toClassicalCoverFacts hExtension hNoeth hmax C hC hcompact Pic N A0
    hflat hEuclidean d hD hNormalization hCurveMetric hRiemannMetric hLie hconn hlocal

theorem theorem_1_2_foundations_arbitrary_atCurve
    (B : Geometry.ClassicalCoverFoundations X)
    (hExtension : Background.SurfaceFlatNeighborhoodExtension X)
    (hNoeth : Background.SurfacePointNoetherian X)
    (hmax : Background.CompactReducedNormRigidity X)
    (C : Set X) (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (Pic : Ordinary.PicardTheory C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : Geometry.ManuscriptNormalPresentation C hC B.cartier B.reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ Pic.unitary)
    (hEuclidean : Background.UnitaryPresentationAt C)
    (d : Ordinary.EuclideanPicardMetric Pic)
    (hD : letI := d.metric
      Ordinary.IsDiophantine (⟨Ordinary.manuscriptNormalClass A0, hflat⟩ : Pic.UnitaryClass))
    (hNormalization : Background.ReducedCurveNormalization X)
    (hCurveMetric : Background.CurveFlatMetricAt C)
    (hRiemannMetric : ∀ N : Geometry.NormalizedCurve C,
      Background.CompactRiemannFlatMetric N.Source)
    (hLie : Background.FlatHomExponential)
    (hconn : IsConnected C) (hlocal : Geometry.CurveLocallyIrreducible C)
    (L : Ordinary.ExtensionOf Pic (Ordinary.manuscriptNormalClass A0)) :
    Manuscript.InfiniteType C hC B.cartier B.reduced L.val ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C :=
  theorem_1_2_classical_arbitrary_atCurve B.toClassicalCoverFacts hExtension hNoeth hmax C hC hcompact
    Pic N A0 hflat hEuclidean d hD hNormalization hCurveMetric hRiemannMetric hLie hconn hlocal
    L

end
end Ueda.Manuscript
end

-- ManuscriptNormalizedFoundationsAssembly.lean
section
open Set CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda.Manuscript
noncomputable section
open Geometry
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem theorem_1_2_normalized_foundations_atCurve
    (B : Geometry.ClassicalCoverFoundations X)
    (hExtension : Background.SurfaceFlatNeighborhoodExtension X)
    (hNoeth : Background.SurfacePointNoetherian X)
    (C : Set X) (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (Pic : Ordinary.PicardTheory C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : Geometry.ManuscriptNormalPresentation C hC B.cartier B.reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ Pic.unitary)
    (hEuclidean : Background.UnitaryPresentationAt C)
    (d : Ordinary.EuclideanPicardMetric Pic)
    (hD : letI := d.metric
      Ordinary.IsDiophantine (⟨Ordinary.manuscriptNormalClass A0, hflat⟩ : Pic.UnitaryClass))
    (hNormalization : Background.ReducedCurveNormalization X)
    (hCurveMetric : Background.CurveFlatMetricAt C)
    (hRiemannMetric : ∀ N : Geometry.NormalizedCurve C,
      Background.CompactRiemannFlatMetric N.Source)
    (hLie : Background.FlatHomExponential)
    (hconn : IsConnected C) (hlocal : Geometry.CurveLocallyIrreducible C) :
    Manuscript.InfiniteTypeOfNormal C hC B.cartier B.reduced Pic A0 ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C :=
  theorem_1_2_foundations_atCurve B hExtension hNoeth
    (Background.compactReducedNormRigidity_of_normalization hNormalization) C hC hcompact Pic N
    A0 hflat hEuclidean d hD hNormalization hCurveMetric hRiemannMetric hLie hconn hlocal

theorem theorem_1_2_normalized_foundations_arbitrary_atCurve
    (B : Geometry.ClassicalCoverFoundations X)
    (hExtension : Background.SurfaceFlatNeighborhoodExtension X)
    (hNoeth : Background.SurfacePointNoetherian X)
    (C : Set X) (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (Pic : Ordinary.PicardTheory C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : Geometry.ManuscriptNormalPresentation C hC B.cartier B.reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ Pic.unitary)
    (hEuclidean : Background.UnitaryPresentationAt C)
    (d : Ordinary.EuclideanPicardMetric Pic)
    (hD : letI := d.metric
      Ordinary.IsDiophantine (⟨Ordinary.manuscriptNormalClass A0, hflat⟩ : Pic.UnitaryClass))
    (hNormalization : Background.ReducedCurveNormalization X)
    (hCurveMetric : Background.CurveFlatMetricAt C)
    (hRiemannMetric : ∀ N : Geometry.NormalizedCurve C,
      Background.CompactRiemannFlatMetric N.Source)
    (hLie : Background.FlatHomExponential)
    (hconn : IsConnected C) (hlocal : Geometry.CurveLocallyIrreducible C)
    (L : Ordinary.ExtensionOf Pic (Ordinary.manuscriptNormalClass A0)) :
    Manuscript.InfiniteType C hC B.cartier B.reduced L.val ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C :=
  theorem_1_2_foundations_arbitrary_atCurve B hExtension hNoeth
    (Background.compactReducedNormRigidity_of_normalization hNormalization) C hC hcompact Pic N
    A0 hflat hEuclidean d hD hNormalization hCurveMetric hRiemannMetric hLie hconn hlocal L

end
end Ueda.Manuscript
end

-- ManuscriptMontelFoundationsAssembly.lean
section
open Set CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda.Manuscript
noncomputable section
open Geometry
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem theorem_1_2_montel_foundations_atCurve
    (B : Geometry.ClassicalCoverFoundations X)
    (hExtension : Background.SurfaceFlatNeighborhoodExtension X)
    (hNoeth : Background.SurfacePointNoetherian X)
    (C : Set X) (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (Pic : Ordinary.PicardTheory C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : Geometry.ManuscriptNormalPresentation C hC B.cartier B.reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ Pic.unitary)
    (hEuclidean : Background.UnitaryPresentationAt C)
    (d : Ordinary.EuclideanPicardMetric Pic)
    (hD : letI := d.metric
      Ordinary.IsDiophantine (⟨Ordinary.manuscriptNormalClass A0, hflat⟩ : Pic.UnitaryClass))
    (hNormalization : Background.ReducedCurveNormalization X)
    (hCurveMetric : Background.CurveFlatMetricAt C)
    (hRiemannMetric : ∀ N : Geometry.NormalizedCurve C,
      Background.CompactRiemannFlatMetric N.Source)
    (hLie : Background.FlatHomExponential)
    (hconn : IsConnected C) (hlocal : Geometry.CurveLocallyIrreducible C) :
    Manuscript.InfiniteTypeOfNormal C hC B.cartier B.reduced Pic A0 ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C :=
  theorem_1_2_normalized_foundations_atCurve B hExtension hNoeth C hC hcompact Pic N A0 hflat hEuclidean d
    hD hNormalization hCurveMetric hRiemannMetric hLie hconn hlocal

theorem theorem_1_2_montel_foundations_arbitrary_atCurve
    (B : Geometry.ClassicalCoverFoundations X)
    (hExtension : Background.SurfaceFlatNeighborhoodExtension X)
    (hNoeth : Background.SurfacePointNoetherian X)
    (C : Set X) (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (Pic : Ordinary.PicardTheory C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : Geometry.ManuscriptNormalPresentation C hC B.cartier B.reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ Pic.unitary)
    (hEuclidean : Background.UnitaryPresentationAt C)
    (d : Ordinary.EuclideanPicardMetric Pic)
    (hD : letI := d.metric
      Ordinary.IsDiophantine (⟨Ordinary.manuscriptNormalClass A0, hflat⟩ : Pic.UnitaryClass))
    (hNormalization : Background.ReducedCurveNormalization X)
    (hCurveMetric : Background.CurveFlatMetricAt C)
    (hRiemannMetric : ∀ N : Geometry.NormalizedCurve C,
      Background.CompactRiemannFlatMetric N.Source)
    (hLie : Background.FlatHomExponential)
    (hconn : IsConnected C) (hlocal : Geometry.CurveLocallyIrreducible C)
    (L : Ordinary.ExtensionOf Pic (Ordinary.manuscriptNormalClass A0)) :
    Manuscript.InfiniteType C hC B.cartier B.reduced L.val ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C :=
  theorem_1_2_normalized_foundations_arbitrary_atCurve B hExtension hNoeth C hC hcompact Pic N A0 hflat
    hEuclidean d hD hNormalization hCurveMetric hRiemannMetric hLie hconn hlocal L

end
end Ueda.Manuscript
end

-- ManuscriptLocalFoundationsAssembly.lean
section
open Set CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda.Manuscript
noncomputable section
open Geometry
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem theorem_1_2_local_foundations_atCurve
    (B : Geometry.ClassicalLocalFoundations X)
    (hExtension : Background.SurfaceFlatNeighborhoodExtension X)
    (hNoeth : Background.SurfacePointNoetherian X)
    (C : Set X) (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (Pic : Ordinary.PicardTheory C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : Geometry.ManuscriptNormalPresentation C hC B.cartier B.reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ Pic.unitary)
    (hEuclidean : Background.UnitaryPresentationAt C)
    (d : Ordinary.EuclideanPicardMetric Pic)
    (hD : letI := d.metric
      Ordinary.IsDiophantine (⟨Ordinary.manuscriptNormalClass A0, hflat⟩ : Pic.UnitaryClass))
    (hNormalization : Background.ReducedCurveNormalization X)
    (hCurveMetric : Background.CurveFlatMetricAt C)
    (hRiemannMetric : ∀ N : Geometry.NormalizedCurve C,
      Background.CompactRiemannFlatMetric N.Source)
    (hLie : Background.FlatHomExponential)
    (hconn : IsConnected C) (hlocal : Geometry.CurveLocallyIrreducible C) :
    Manuscript.InfiniteTypeOfNormal C hC B.cartier B.reduced Pic A0 ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C :=
  theorem_1_2_montel_foundations_atCurve B.toClassicalCoverFoundations hExtension hNoeth C hC hcompact Pic N
    A0 hflat hEuclidean d hD hNormalization hCurveMetric hRiemannMetric hLie hconn hlocal

theorem theorem_1_2_local_foundations_arbitrary_atCurve
    (B : Geometry.ClassicalLocalFoundations X)
    (hExtension : Background.SurfaceFlatNeighborhoodExtension X)
    (hNoeth : Background.SurfacePointNoetherian X)
    (C : Set X) (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (Pic : Ordinary.PicardTheory C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : Geometry.ManuscriptNormalPresentation C hC B.cartier B.reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ Pic.unitary)
    (hEuclidean : Background.UnitaryPresentationAt C)
    (d : Ordinary.EuclideanPicardMetric Pic)
    (hD : letI := d.metric
      Ordinary.IsDiophantine (⟨Ordinary.manuscriptNormalClass A0, hflat⟩ : Pic.UnitaryClass))
    (hNormalization : Background.ReducedCurveNormalization X)
    (hCurveMetric : Background.CurveFlatMetricAt C)
    (hRiemannMetric : ∀ N : Geometry.NormalizedCurve C,
      Background.CompactRiemannFlatMetric N.Source)
    (hLie : Background.FlatHomExponential)
    (hconn : IsConnected C) (hlocal : Geometry.CurveLocallyIrreducible C)
    (L : Ordinary.ExtensionOf Pic (Ordinary.manuscriptNormalClass A0)) :
    Manuscript.InfiniteType C hC B.cartier B.reduced L.val ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C :=
  theorem_1_2_montel_foundations_arbitrary_atCurve B.toClassicalCoverFoundations hExtension hNoeth C hC
    hcompact Pic N A0 hflat hEuclidean d hD hNormalization hCurveMetric hRiemannMetric hLie hconn
    hlocal L

end
end Ueda.Manuscript
end

-- ManuscriptClassicalStatementsAssembly.lean
section
open Set CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda.Manuscript
noncomputable section
open Geometry
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem theorem_1_2_classical_statements_atCurve
    (B : Geometry.ClassicalLocalFoundations X)
    (hExtension : Background.SurfaceFlatNeighborhoodExtension X)
    (hNoeth : Background.SurfacePointNoetherian X)
    (C : Set X) (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (Pic : Ordinary.PicardTheory C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : Geometry.ManuscriptNormalPresentation C hC B.cartier B.reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ Pic.unitary)
    (hEuclidean : Background.UnitaryPresentationAt C)
    (d : Ordinary.EuclideanPicardMetric Pic)
    (hD : letI := d.metric
      Ordinary.IsDiophantine (⟨Ordinary.manuscriptNormalClass A0, hflat⟩ : Pic.UnitaryClass))
    (hNormalization : Background.CurveNormalizationOneDimensionalConsequences X)
    (hCurveMetric : Background.CurveFlatMetricAt C)
    (hRiemannMetric : ∀ N : Geometry.NormalizedCurve C,
      Background.CompactRiemannFlatMetric N.Source)
    (hLie : Background.FlatHomExponential)
    (hconn : IsConnected C) (hlocal : Geometry.CurveLocallyIrreducible C) :
    Manuscript.InfiniteTypeOfNormal C hC B.cartier B.reduced Pic A0 ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C :=
  theorem_1_2_local_foundations_atCurve B hExtension hNoeth C hC hcompact Pic N
    A0 hflat hEuclidean d hD ((Background.curveNormalizationOneDimensionalConsequences_iff X).mp hNormalization) hCurveMetric hRiemannMetric hLie hconn hlocal

theorem theorem_1_2_classical_statements_arbitrary_atCurve
    (B : Geometry.ClassicalLocalFoundations X)
    (hExtension : Background.SurfaceFlatNeighborhoodExtension X)
    (hNoeth : Background.SurfacePointNoetherian X)
    (C : Set X) (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (Pic : Ordinary.PicardTheory C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : Geometry.ManuscriptNormalPresentation C hC B.cartier B.reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ Pic.unitary)
    (hEuclidean : Background.UnitaryPresentationAt C)
    (d : Ordinary.EuclideanPicardMetric Pic)
    (hD : letI := d.metric
      Ordinary.IsDiophantine (⟨Ordinary.manuscriptNormalClass A0, hflat⟩ : Pic.UnitaryClass))
    (hNormalization : Background.CurveNormalizationOneDimensionalConsequences X)
    (hCurveMetric : Background.CurveFlatMetricAt C)
    (hRiemannMetric : ∀ N : Geometry.NormalizedCurve C,
      Background.CompactRiemannFlatMetric N.Source)
    (hLie : Background.FlatHomExponential)
    (hconn : IsConnected C) (hlocal : Geometry.CurveLocallyIrreducible C)
    (L : Ordinary.ExtensionOf Pic (Ordinary.manuscriptNormalClass A0)) :
    Manuscript.InfiniteType C hC B.cartier B.reduced L.val ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C :=
  theorem_1_2_local_foundations_arbitrary_atCurve B hExtension hNoeth C hC
    hcompact Pic N A0 hflat hEuclidean d hD ((Background.curveNormalizationOneDimensionalConsequences_iff X).mp hNormalization) hCurveMetric hRiemannMetric hLie hconn
    hlocal L

end
end Ueda.Manuscript
end

-- ManuscriptNoetherianFoundationsAssembly.lean
section
open Set CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda.Manuscript
noncomputable section
open Geometry
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem theorem_1_2_noetherian_foundations_atCurve
    (B : Geometry.ClassicalAnalyticFoundations X)
    (hExtension : Background.SurfaceFlatNeighborhoodExtension X)
    (C : Set X) (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (Pic : Ordinary.PicardTheory C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : Geometry.ManuscriptNormalPresentation C hC B.cartier B.reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ Pic.unitary)
    (hEuclidean : Background.UnitaryPresentationAt C)
    (d : Ordinary.EuclideanPicardMetric Pic)
    (hD : letI := d.metric
      Ordinary.IsDiophantine (⟨Ordinary.manuscriptNormalClass A0, hflat⟩ : Pic.UnitaryClass))
    (hNormalization : Background.CurveNormalizationOneDimensionalConsequences X)
    (hCurveMetric : Background.CurveFlatMetricAt C)
    (hRiemannMetric : ∀ N : Geometry.NormalizedCurve C,
      Background.CompactRiemannFlatMetric N.Source)
    (hLie : Background.FlatHomExponential)
    (hconn : IsConnected C) (hlocal : Geometry.CurveLocallyIrreducible C) :
    Manuscript.InfiniteTypeOfNormal C hC B.cartier B.reduced Pic A0 ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C :=
  theorem_1_2_classical_statements_atCurve B.toClassicalLocalFoundations hExtension (Background.surfacePointNoetherian_proved B.preparation B.analytic) C hC hcompact Pic N
    A0 hflat hEuclidean d hD hNormalization hCurveMetric hRiemannMetric hLie hconn hlocal

theorem theorem_1_2_noetherian_foundations_arbitrary_atCurve
    (B : Geometry.ClassicalAnalyticFoundations X)
    (hExtension : Background.SurfaceFlatNeighborhoodExtension X)
    (C : Set X) (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (Pic : Ordinary.PicardTheory C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : Geometry.ManuscriptNormalPresentation C hC B.cartier B.reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ Pic.unitary)
    (hEuclidean : Background.UnitaryPresentationAt C)
    (d : Ordinary.EuclideanPicardMetric Pic)
    (hD : letI := d.metric
      Ordinary.IsDiophantine (⟨Ordinary.manuscriptNormalClass A0, hflat⟩ : Pic.UnitaryClass))
    (hNormalization : Background.CurveNormalizationOneDimensionalConsequences X)
    (hCurveMetric : Background.CurveFlatMetricAt C)
    (hRiemannMetric : ∀ N : Geometry.NormalizedCurve C,
      Background.CompactRiemannFlatMetric N.Source)
    (hLie : Background.FlatHomExponential)
    (hconn : IsConnected C) (hlocal : Geometry.CurveLocallyIrreducible C)
    (L : Ordinary.ExtensionOf Pic (Ordinary.manuscriptNormalClass A0)) :
    Manuscript.InfiniteType C hC B.cartier B.reduced L.val ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C :=
  theorem_1_2_classical_statements_arbitrary_atCurve B.toClassicalLocalFoundations hExtension (Background.surfacePointNoetherian_proved B.preparation B.analytic) C hC
    hcompact Pic N A0 hflat hEuclidean d hD hNormalization hCurveMetric hRiemannMetric hLie hconn
    hlocal L

end
end Ueda.Manuscript
end

-- ManuscriptNormalizationFoundationsAssembly.lean
open Set CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda.Manuscript
noncomputable section
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem theorem_1_2_riemann
    (C : Set X) (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : Geometry.ManuscriptNormalPresentation C hC (surfaceCartanCore_from_anns X).cartier (surfaceCartanCore_from_anns X).reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ (OrdinaryGluing.ordinaryPicardTheory C).unitary)
    (d : Ordinary.EuclideanPicardMetric (OrdinaryGluing.ordinaryPicardTheory C))
    (hD : letI := d.metric
      Ordinary.IsDiophantine (⟨Ordinary.manuscriptNormalClass A0, hflat⟩ : (OrdinaryGluing.ordinaryPicardTheory C).UnitaryClass))
    (hTriangulation : Background.CompactRiemannTriangulable)
    (hconn : IsConnected C) (hlocal : Geometry.CurveLocallyIrreducible C) :
    Manuscript.InfiniteTypeOfNormal C hC (surfaceCartanCore_from_anns X).cartier (surfaceCartanCore_from_anns X).reduced (OrdinaryGluing.ordinaryPicardTheory C) A0 ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C :=
  theorem_1_2_noetherian_foundations_atCurve (surfaceCartanCore_from_anns X).toClassicalAnalyticFoundations
    (Background.surfaceFlatNeighborhoodExtension X) C hC hcompact
    (OrdinaryGluing.ordinaryPicardTheory C) N A0 hflat
    (Background.unitaryPresentation_of_anns hTriangulation C hC hcompact hlocal)
    d hD (Background.curveNormalizationOneDimensionalConsequences_proved X)
    (Background.curveMetric_of_anns hTriangulation C hC hcompact hlocal)
    (fun S => Background.riemannMetric_of_anns hTriangulation S.Source)
    Background.flatHomExponential_proved hconn hlocal

theorem theorem_1_2_riemann_arbitrary
    (C : Set X) (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : Geometry.ManuscriptNormalPresentation C hC (surfaceCartanCore_from_anns X).cartier (surfaceCartanCore_from_anns X).reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ (OrdinaryGluing.ordinaryPicardTheory C).unitary)
    (d : Ordinary.EuclideanPicardMetric (OrdinaryGluing.ordinaryPicardTheory C))
    (hD : letI := d.metric
      Ordinary.IsDiophantine (⟨Ordinary.manuscriptNormalClass A0, hflat⟩ : (OrdinaryGluing.ordinaryPicardTheory C).UnitaryClass))
    (hTriangulation : Background.CompactRiemannTriangulable)
    (hconn : IsConnected C) (hlocal : Geometry.CurveLocallyIrreducible C)
    (L : Ordinary.ExtensionOf (OrdinaryGluing.ordinaryPicardTheory C) (Ordinary.manuscriptNormalClass A0)) :
    Manuscript.InfiniteType C hC (surfaceCartanCore_from_anns X).cartier (surfaceCartanCore_from_anns X).reduced L.val ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C :=
  theorem_1_2_noetherian_foundations_arbitrary_atCurve (surfaceCartanCore_from_anns X).toClassicalAnalyticFoundations
    (Background.surfaceFlatNeighborhoodExtension X) C hC hcompact
    (OrdinaryGluing.ordinaryPicardTheory C) N A0 hflat
    (Background.unitaryPresentation_of_anns hTriangulation C hC hcompact hlocal)
    d hD (Background.curveNormalizationOneDimensionalConsequences_proved X)
    (Background.curveMetric_of_anns hTriangulation C hC hcompact hlocal)
    (fun S => Background.riemannMetric_of_anns hTriangulation S.Source)
    Background.flatHomExponential_proved hconn hlocal L

end
end Ueda.Manuscript

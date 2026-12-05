module

public import UedaTypeLinearization.Formal.ModuleTrivializations

/-! Genuine compatible rank-one linear isomorphisms, connected to the
constructed torsion and Diophantine analytic models. -/

@[expose] public section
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

theorem torsion_module_iff_rootUnityDefiningSystem (hMontel : Background.SurfaceMontel X)
    (m : ℕ) (hm : 0 < m) (ht : F.normalClass ^ m = 1) (hne : C.Nonempty) :
    let P := G.torsionPreparedFromFraming F hNoeth hmax hC hcompact hMontel m hm ht
    Formal.HasFormalModuleTrivialization P G.cover.center_has_empty_interior ↔
      Main.HasFiniteRootUnityDefiningSystem (ℂ × ℂ) X C m := by
  let P := G.torsionPreparedFromFraming F hNoeth hmax hC hcompact hMontel m hm ht
  exact (Formal.moduleTrivialization_iff_cartier P G.cover.center_has_empty_interior).trans
    (G.torsion_cartier_iff_rootUnityDefiningSystem F hNoeth hmax hC hcompact hMontel m hm ht hne)

theorem torsion_module_iff_properMap (hMontel : Background.SurfaceMontel X)
    (m : ℕ) (hm : 0 < m) (ht : F.normalClass ^ m = 1) (hne : C.Nonempty) :
    let P := G.torsionPreparedFromFraming F hNoeth hmax hC hcompact hMontel m hm ht
    Formal.HasFormalModuleTrivialization P G.cover.center_has_empty_interior ↔
      Nonempty (Main.DivisorDiscMap (ℂ × ℂ) X C m) := by
  let P := G.torsionPreparedFromFraming F hNoeth hmax hC hcompact hMontel m hm ht
  exact (Formal.moduleTrivialization_iff_cartier P G.cover.center_has_empty_interior).trans
    (G.torsion_cartier_iff_properMap F hNoeth hmax hC hcompact hMontel m hm ht hne)

theorem torsion_module_iff_flatDefiningSystem (hMontel : Background.SurfaceMontel X)
    (m : ℕ) (hm : 0 < m) (ht : F.normalClass ^ m = 1) :
    let P := G.torsionPreparedFromFraming F hNoeth hmax hC hcompact hMontel m hm ht
    Formal.HasFormalModuleTrivialization P G.cover.center_has_empty_interior ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C := by
  let P := G.torsionPreparedFromFraming F hNoeth hmax hC hcompact hMontel m hm ht
  exact (Formal.moduleTrivialization_iff_cartier P G.cover.center_has_empty_interior).trans
    (G.torsion_cartier_iff_flatDefiningSystem F hNoeth hmax hC hcompact hMontel m hm ht)

theorem diophantine_original_module_model
    (hNormalization : Background.ReducedCurveNormalization X)
    (hCurveMetric : Background.CompactCurveFlatMetric X)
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
      (Formal.HasFormalModuleTrivialization P G.cover.center_has_empty_interior ↔ P.InfiniteType) ∧
      (Formal.HasFormalModuleTrivialization P G.cover.center_has_empty_interior ↔
        Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C) := by
  obtain ⟨N, D, Q, c', hc', hlower', hinf, hflat⟩ :=
    G.diophantine_original_defining_model F hNoeth hmax hC hcompact hNormalization hCurveMetric
      hRiemannMetric hLie hUeda hconn hlocal Q0 c alpha hc ha hlower
  let P := G.diophantinePrepared F.scalar F.frame F.unit
    (G.cover.lawOfAmbientCocycle F.transition) hNoeth hmax hC hcompact Q hlocal c' alpha hc' hlower'
  have hm := Formal.moduleTrivialization_iff_cartier P G.cover.center_has_empty_interior
  exact ⟨N, D, Q, c', hc', hlower', hm.trans hinf, hm.trans hflat⟩

end Geometry.ConnectedFramedMixedCover
end
end Ueda

module
public import UedaTypeLinearization.Background.AnalyticPlaneRegularLocal
public import UedaTypeLinearization.Background.ReducedGeneratorFromDimension

/-! The coordinate map is an isomorphism of actual function-germ rings.
Consequently D01, as well as regularity, follows from C02 and C04. -/
@[expose] public section
open Set Filter
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]

theorem analyticPlaneToSurface_injective (p : X) : Function.Injective (analyticPlaneToSurface p) := by
  intro a b hab
  obtain ⟨f, hf, he⟩ := a.property
  obtain ⟨g, hg, hge⟩ := b.property
  have heq := congrArg Subtype.val hab
  change a.val.compTendsto (Extension.centeredSurfaceChart p) (centered_chart_tendsto_zero p) =
    b.val.compTendsto (Extension.centeredSurfaceChart p) (centered_chart_tendsto_zero p) at heq
  rw [← he, ← hge] at heq
  have hfg := Germ.coe_eq.mp heq
  rw [nhdsSet_singleton] at hfg
  let e := Extension.centeredSurfaceChart p
  have h0 : (0 : ℂ × ℂ) ∈ e.target := Extension.centeredSurfaceChart_zero_mem_target p
  have ht : Tendsto e.symm (𝓝 (0 : ℂ × ℂ)) (𝓝 p) := by
    have h := (e.symm.continuousAt h0).tendsto
    simpa only [e, Extension.centeredSurfaceChart_inverse_zero] using h
  apply Subtype.ext
  rw [← he, ← hge]
  apply Germ.coe_eq.mpr
  filter_upwards [hfg.comp_tendsto ht, e.open_target.mem_nhds h0] with z hz hze
  change f (e (e.symm z)) = g (e (e.symm z)) at hz
  simpa only [e.right_inv hze] using hz

def analyticPlaneSurfaceEquiv (hAnalytic : Background.PlaneHolomorphicAnalytic) (p : X) :
    Extension.AnalyticPlaneGerm ≃+* HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({p} : Set X) :=
  RingEquiv.ofBijective (analyticPlaneToSurface p)
    ⟨analyticPlaneToSurface_injective p, analyticPlaneToSurface_surjective hAnalytic p⟩

theorem Background.surfacePointKrullDimensionTwo_proved
    (hPrep : Background.PlaneWeierstrassPreparation)
    (hAnalytic : Background.PlaneHolomorphicAnalytic) : Background.SurfacePointKrullDimensionTwo X := by
  intro p
  rw [← (analyticPlaneSurfaceEquiv hAnalytic p).ringKrullDim]
  exact Extension.AnalyticPlaneGerm.ringKrullDim_eq_two hPrep hAnalytic

theorem surfacePoint_regularLocal (hPrep : Background.PlaneWeierstrassPreparation)
    (hAnalytic : Background.PlaneHolomorphicAnalytic) (p : X) :
    IsRegularLocalRing (HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({p} : Set X)) := by
  letI := Extension.AnalyticPlaneGerm.analyticPlane_regularLocal hPrep hAnalytic
  exact IsRegularLocalRing.of_ringEquiv (analyticPlaneSurfaceEquiv hAnalytic p)

end
end Ueda

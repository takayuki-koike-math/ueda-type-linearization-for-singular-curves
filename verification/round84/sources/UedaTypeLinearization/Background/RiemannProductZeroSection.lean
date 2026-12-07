module
public import UedaTypeLinearization.Background.SurfacePointDimension
public import Mathlib.RingTheory.KrullDimension.PID

/-! The actual zero section of Y × C is a reduced analytic curve.
Its local ring is identified with the already constructed convergent
one-variable germ ring, which is a DVR. Only the existing C04 analytic
input is needed for this coordinate comparison. No triangulation,
normalization, character-group, or metric statement is assumed here. -/
@[expose] public section
open Set Filter
open scoped Topology Manifold ContDiff
namespace Ueda.Riemann
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable (Y : Type) [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ∞ Y]

local instance : ChartedSpace (ℂ × ℂ) (Y × ℂ) := prodChartedSpace ℂ Y ℂ ℂ
local instance : IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ (Y × ℂ) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod Y ℂ

def zeroSection : Set (Y × ℂ) := {q | q.2 = 0}

theorem zeroSection_isClosed : IsClosed (zeroSection Y) :=
  isClosed_singleton.preimage continuous_snd

def zeroSectionHomeomorph : Y ≃ₜ zeroSection Y where
  toFun y := ⟨(y,0),rfl⟩
  invFun q := q.val.1
  left_inv _ := rfl
  right_inv q := by
    apply Subtype.ext
    exact Prod.ext rfl q.property.symm
  continuous_toFun := (continuous_id.prodMk continuous_const).subtype_mk _
  continuous_invFun := continuous_fst.comp continuous_subtypeVal

theorem zeroSection_eq_range : zeroSection Y = Set.range (fun y : Y => (y,(0:ℂ))) := by
  ext q
  constructor
  · intro h
    exact ⟨q.1,Prod.ext rfl h.symm⟩
  · rintro ⟨y,rfl⟩
    rfl

theorem zeroSection_isCompact [CompactSpace Y] : IsCompact (zeroSection Y) := by
  rw [zeroSection_eq_range]
  exact isCompact_range (continuous_id.prodMk continuous_const)

theorem contMDiff_secondProjection :
    ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ (Prod.snd : Y × ℂ → ℂ) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_snd

theorem centeredChart_second (y : Y) (q : Y × ℂ) :
    (Extension.centeredSurfaceChart (y,(0:ℂ)) q).2 = q.2 := by
  change q.2 - 0 = q.2
  exact sub_zero _

theorem centeredChart_inverse_second (y : Y) (z : ℂ × ℂ) :
    ((Extension.centeredSurfaceChart (y,(0:ℂ))).symm z).2 = z.2 := by
  change z.2 + 0 = z.2
  exact add_zero _

theorem mem_zeroSectionIdeal_iff_axis_zero (y : Y) (a : Extension.AnalyticPlaneGerm) :
    analyticPlaneToSurface (y,(0:ℂ)) a ∈
      centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) (zeroSection Y) (y,(0:ℂ)) ↔
        Extension.AnalyticPlaneGerm.axis a = 0 := by
  obtain ⟨f,hf,he⟩ := a.property
  let p : Y × ℂ := (y,0)
  let e := Extension.centeredSurfaceChart p
  have hr : ((fun q => f (e q)) : Germ (𝓝ˢ ({p} : Set (Y × ℂ))) ℂ) =
      (analyticPlaneToSurface p a).val := by
    change (f : Germ (𝓝 (0 : ℂ × ℂ)) ℂ).compTendsto e (centered_chart_tendsto_zero p) =
      a.val.compTendsto e (centered_chart_tendsto_zero p)
    rw [he]
  rw [mem_centerStalkIdeal_representative _ _ _ _ _ hr]
  have ha : Extension.AnalyticPlaneGerm.axis a = 0 ↔
      ∀ᶠ z in 𝓝 (0 : ℂ), f (z,0) = 0 := by
    rw [Subtype.ext_iff]
    change a.val.compTendsto _ Extension.AnalyticPlaneGerm.axis_tendsto = 0 ↔ _
    rw [← he]
    exact Germ.coe_eq
  rw [ha]
  have h0 : (0 : ℂ × ℂ) ∈ e.target := Extension.centeredSurfaceChart_zero_mem_target p
  constructor
  · intro h
    have ht : Tendsto (fun z : ℂ => e.symm (z,0)) (𝓝 0) (𝓝 p) := by
      have hi : Tendsto e.symm (𝓝 (0 : ℂ × ℂ)) (𝓝 p) := by
        simpa only [e,Extension.centeredSurfaceChart_inverse_zero] using
          (e.symm.continuousAt h0).tendsto
      exact hi.comp Extension.AnalyticPlaneGerm.axis_tendsto
    have htC : Tendsto (fun z : ℂ => e.symm (z,0)) (𝓝 0) (𝓝[zeroSection Y] p) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨ht,Filter.Eventually.of_forall ?_⟩
      intro z
      exact centeredChart_inverse_second Y y (z,0)
    have hn := Extension.AnalyticPlaneGerm.axis_tendsto.eventually (e.open_target.mem_nhds h0)
    filter_upwards [htC.eventually h,hn] with z hz hze
    simpa only [e.right_inv hze] using hz
  · intro h
    have ht : Tendsto (fun q : Y × ℂ => (e q).1) (𝓝[zeroSection Y] p) (𝓝 (0 : ℂ)) := by
      have hh := continuous_fst.continuousAt.tendsto.comp (centered_chart_tendsto_zero p)
      rw [nhdsSet_singleton] at hh
      exact hh.mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually h,self_mem_nhdsWithin] with q hq hqC
    have hs : (e q).2 = 0 := (centeredChart_second Y y q).trans hqC
    have heq : ((e q).1,(0:ℂ)) = e q := Prod.ext rfl hs.symm
    simpa only [heq] using hq

def zeroSectionRestriction (hA : Background.PlaneHolomorphicAnalytic) (y : Y) :
    HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(y,(0:ℂ))} : Set (Y × ℂ)) →+*
      Extension.AnalyticCoefficientGerm :=
  Extension.AnalyticPlaneGerm.axis.comp (analyticPlaneSurfaceEquiv hA (y,(0:ℂ))).symm.toRingHom

theorem zeroSectionRestriction_surjective (hA : Background.PlaneHolomorphicAnalytic) (y : Y) :
    Function.Surjective (zeroSectionRestriction Y hA y) := by
  intro a
  refine ⟨analyticPlaneSurfaceEquiv hA (y,(0:ℂ)) (Extension.AnalyticPlaneGerm.coefficient a),?_⟩
  simp [zeroSectionRestriction]

theorem zeroSectionRestriction_ker (hA : Background.PlaneHolomorphicAnalytic) (y : Y) :
    RingHom.ker (zeroSectionRestriction Y hA y) =
      centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) (zeroSection Y) (y,(0:ℂ)) := by
  ext a
  let e := analyticPlaneSurfaceEquiv hA (y,(0:ℂ))
  change Extension.AnalyticPlaneGerm.axis (e.symm a) = 0 ↔ _
  have hh := (mem_zeroSectionIdeal_iff_axis_zero Y y (e.symm a)).symm
  simpa only [show analyticPlaneToSurface (y,(0:ℂ)) (e.symm a) = a from e.apply_symm_apply a] using hh

def zeroSectionQuotientEquiv (hA : Background.PlaneHolomorphicAnalytic) (y : Y) :
    (HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(y,(0:ℂ))} : Set (Y × ℂ)) ⧸
      centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) (zeroSection Y) (y,(0:ℂ))) ≃+*
        Extension.AnalyticCoefficientGerm := by
  rw [← zeroSectionRestriction_ker Y hA y]
  exact RingHom.quotientKerEquivOfSurjective (zeroSectionRestriction_surjective Y hA y)

theorem zeroSection_dimension_one (hA : Background.PlaneHolomorphicAnalytic) (y : Y) :
    ringKrullDim (HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(y,(0:ℂ))} : Set (Y × ℂ)) ⧸
      centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) (zeroSection Y) (y,(0:ℂ))) = 1 := by
  rw [(zeroSectionQuotientEquiv Y hA y).ringKrullDim]
  exact IsPrincipalIdealRing.ringKrullDim_eq_one _ (IsDiscreteValuationRing.not_isField _)

theorem zeroSection_reducedAnalyticCurve (hA : Background.PlaneHolomorphicAnalytic) :
    Geometry.ReducedAnalyticCurve (zeroSection Y) where
  isClosed := zeroSection_isClosed Y
  locally_analytic := by
    intro p hp
    refine ⟨Set.univ,isOpen_univ,Set.mem_univ _,1,(fun _ => Prod.snd),?_,?_⟩
    · exact fun _ => (contMDiff_secondProjection Y).contMDiffOn
    · intro q hq
      change q.2 = 0 ↔ ∀ _ : Fin 1, q.2 = 0
      simp
  dimension_one := by
    rintro ⟨y,z⟩ hz
    change z = 0 at hz
    subst z
    exact zeroSection_dimension_one Y hA y

end
end Ueda.Riemann

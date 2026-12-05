module
public import UedaTypeLinearization.Background.AnalyticPlaneNoetherian
public import UedaTypeLinearization.Background.ReducedGeneratorFromDimension

/-! The analytic plane germ ring maps onto the actual HolomorphicAlong
point ring through an ordinary centered surface chart. C05 follows from
C02 and C04; no new analytic or algebraic background input is introduced. -/
@[expose] public section
open Set Filter Polynomial
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]

theorem centered_chart_tendsto_zero (p : X) :
    Tendsto (Extension.centeredSurfaceChart p) (𝓝ˢ ({p} : Set X)) (𝓝 (0 : ℂ × ℂ)) := by
  have h := (Extension.centeredSurfaceChart p).continuousAt
    (Extension.centeredSurfaceChart_center_mem_source p)
  simpa only [ContinuousAt, nhdsSet_singleton, Extension.centeredSurfaceChart_center] using h

def analyticPlaneToSurface (p : X) : Extension.AnalyticPlaneGerm →+*
    HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({p} : Set X) where
  toFun a := ⟨a.val.compTendsto (Extension.centeredSurfaceChart p) (centered_chart_tendsto_zero p), by
    obtain ⟨g, hg, he⟩ := a.property
    refine ⟨fun x => g (Extension.centeredSurfaceChart p x), ?_, ?_⟩
    · rw [← he]; rfl
    · rw [nhdsSet_singleton]
      let e := Extension.centeredSurfaceChart p
      have hp : p ∈ e.source := Extension.centeredSurfaceChart_center_mem_source p
      have hAg : ∀ᶠ q in 𝓝 p, AnalyticAt ℂ g (e q) :=
        (e.continuousAt hp).tendsto.eventually (by
          simpa only [e, Extension.centeredSurfaceChart_center] using hg.eventually_analyticAt)
      filter_upwards [hAg, e.open_source.mem_nhds hp] with q hq hqe
      exact hq.contDiffAt.contMDiffAt.comp q
        ((Extension.contMDiffOn_centeredSurfaceChart p).contMDiffAt
          (e.open_source.mem_nhds hqe))⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := by
    apply Subtype.ext
    obtain ⟨f, hf, he⟩ := a.property
    obtain ⟨g, hg, hge⟩ := b.property
    change (a.val + b.val).compTendsto _ (centered_chart_tendsto_zero p) =
      a.val.compTendsto _ (centered_chart_tendsto_zero p) + b.val.compTendsto _ (centered_chart_tendsto_zero p)
    rw [← he, ← hge]
    rfl
  map_mul' a b := by
    apply Subtype.ext
    obtain ⟨f, hf, he⟩ := a.property
    obtain ⟨g, hg, hge⟩ := b.property
    change (a.val * b.val).compTendsto _ (centered_chart_tendsto_zero p) =
      a.val.compTendsto _ (centered_chart_tendsto_zero p) * b.val.compTendsto _ (centered_chart_tendsto_zero p)
    rw [← he, ← hge]
    rfl

theorem analyticPlaneToSurface_surjective (hAnalytic : Background.PlaneHolomorphicAnalytic)
    (p : X) : Function.Surjective (analyticPlaneToSurface p) := by
  intro a
  obtain ⟨f, he, hf⟩ := a.property
  have hnear : ∀ᶠ x in 𝓝 p, ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ f x := by
    simpa only [nhdsSet_singleton] using hf
  obtain ⟨V, hVs, hV, hpV⟩ := mem_nhds_iff.mp hnear
  have hfV : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ f V :=
    fun x hx => (hVs hx).contMDiffWithinAt
  let e := Extension.centeredSurfaceChart p
  let D := Extension.surfaceChartDomain p V
  have hD : IsOpen D := Extension.isOpen_surfaceChartDomain p hV
  have h0 : (0 : ℂ × ℂ) ∈ D := Extension.zero_mem_surfaceChartDomain p hpV
  have hcoord : ContDiffOn ℂ ∞ (f ∘ e.symm) D :=
    (hfV.comp ((Extension.contMDiffOn_centeredSurfaceChart_symm p).mono
      (show D ⊆ e.target from inter_subset_left)) (fun _ hz => hz.2)).contDiffOn
  let g : Extension.AnalyticPlaneGerm := Extension.AnalyticPlaneGerm.ofFun
    (f ∘ e.symm) (hAnalytic D hD _ hcoord 0 h0)
  refine ⟨g, ?_⟩
  apply Subtype.ext
  change (g.val.compTendsto e (centered_chart_tendsto_zero p)) = a.val
  rw [← he]
  apply Germ.coe_eq.mpr
  rw [nhdsSet_singleton]
  filter_upwards [e.open_source.mem_nhds (Extension.centeredSurfaceChart_center_mem_source p)] with x hx
  change f (e.symm (e x)) = f x
  rw [e.left_inv hx]

theorem Background.surfacePointNoetherian_proved
    (hPrep : Background.PlaneWeierstrassPreparation)
    (hAnalytic : Background.PlaneHolomorphicAnalytic) : Background.SurfacePointNoetherian X := by
  intro p
  letI := Extension.AnalyticPlaneGerm.analyticPlane_noetherian hPrep hAnalytic
  exact isNoetherianRing_of_surjective Extension.AnalyticPlaneGerm _
    (analyticPlaneToSurface p) (analyticPlaneToSurface_surjective hAnalytic p)

/-- The requested polynomial presentation of the actual surface principal
quotient, including the unit case. No quotient-surjectivity premise remains. -/
theorem surface_quotient_polynomial_presentation
    (hPrep : Background.PlaneWeierstrassPreparation)
    (hAnalytic : Background.PlaneHolomorphicAnalytic) (p : X)
    (f : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({p} : Set X)) (hf : f ≠ 0) :
    ∃ φ : Extension.AnalyticCoefficientGerm[X] →+*
      (HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({p} : Set X) ⧸ Ideal.span {f}),
      Function.Surjective φ := by
  obtain ⟨s, hs⟩ := analyticPlaneToSurface_surjective hAnalytic p f
  have hs0 : s ≠ 0 := by
    intro h
    apply hf
    rw [← hs, h, map_zero]
  by_cases hv : Extension.AnalyticPlaneGerm.value s = 0
  · obtain ⟨φ, hφ⟩ := Extension.AnalyticPlaneGerm.polynomial_division_after_preparation
      hPrep hAnalytic s hs0 hv
    let ψ := (analyticPlaneToSurface p).comp φ
    refine ⟨(Ideal.Quotient.mk (Ideal.span {f})).comp ψ,
      Extension.AnalyticPlaneGerm.quotient_surjective_of_division ψ f ?_⟩
    intro a
    obtain ⟨b, hb⟩ := analyticPlaneToSurface_surjective hAnalytic p a
    obtain ⟨r, q, he⟩ := hφ b
    refine ⟨r, analyticPlaneToSurface p q, ?_⟩
    have h := congrArg (analyticPlaneToSurface p) he
    simpa only [map_add, map_mul, hs, hb, RingHom.comp_apply, ψ] using h
  · have hunit : IsUnit f := hs ▸
      (Extension.AnalyticPlaneGerm.isUnit_of_value_ne_zero s hv).map (analyticPlaneToSurface p)
    have htop : Ideal.span {f} = ⊤ := Ideal.span_singleton_eq_top.mpr hunit
    rw [htop]
    let φ := (Ideal.Quotient.mk (⊤ : Ideal (HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({p} : Set X)))).comp
      ((analyticPlaneToSurface p).comp Extension.AnalyticPlaneGerm.polynomial)
    exact ⟨φ, fun y => ⟨0, Subsingleton.elim _ _⟩⟩

end
end Ueda

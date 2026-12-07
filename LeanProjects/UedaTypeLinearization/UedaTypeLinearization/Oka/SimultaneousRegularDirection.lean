module
public import UedaTypeLinearization.Oka.PlaneRelationTransport

/-! A common Weierstrass direction for a finite family. The product of its
nonzero analytic germs has one regular direction; every factor is then
regular in that same direction. Zero germs impose no constraint. -/
@[expose] public section
open Set Filter Metric
open scoped Topology BigOperators Classical
namespace Ueda.Oka
noncomputable section
open Extension
set_option backward.isDefEq.respectTransparency false

theorem regular_direction_of_nonzero_germ (a : AnalyticPlaneGerm) (ha : a ≠ 0) :
    ∃ L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ),
      ¬ ∀ᶠ y in 𝓝 (0 : ℂ), a.representative (L (0, y)) = 0 := by
  by_cases hv : AnalyticPlaneGerm.value a = 0
  · obtain ⟨δ, hδ, hs⟩ := Metric.eventually_nhds_iff_ball.mp a.representative_analytic.eventually_analyticAt
    have hs0 : a.representative 0 = 0 := (congrArg Germ.value a.representative_germ).trans hv
    have hn : ¬ ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), a.representative z = 0 := by
      intro hz
      apply ha
      apply Subtype.ext
      rw [← a.representative_germ]
      exact Germ.coe_eq.mpr hz
    exact Preparation.exists_regular_direction isOpen_ball (mem_ball_self hδ)
      a.representative hs hs0 hn
  · refine ⟨ContinuousLinearEquiv.refl ℂ (ℂ × ℂ), ?_⟩
    intro hz
    apply hv
    have he := hz.self_of_nhds
    exact (congrArg Germ.value a.representative_germ).symm.trans he

theorem simultaneous_regular_direction {ι : Type} [Fintype ι]
    (f : ι → ℂ × ℂ → ℂ) (hf : ∀ i, AnalyticAt ℂ (f i) 0) :
    ∃ L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ), ∀ i,
      AnalyticPlaneGerm.ofFun (f i) (hf i) ≠ 0 →
      ¬ ∀ᶠ y in 𝓝 (0 : ℂ), f i (L (0, y)) = 0 := by
  let a (i : ι) := AnalyticPlaneGerm.ofFun (f i) (hf i)
  let s := Finset.univ.filter (fun i => a i ≠ 0)
  let F := ∏ i ∈ s, a i
  have hF : F ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i hi => (Finset.mem_filter.mp hi).2)
  obtain ⟨L, hL⟩ := regular_direction_of_nonzero_germ F hF
  refine ⟨L, ?_⟩
  intro i hi hz
  have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  have hd : a i ∣ F := Finset.dvd_prod_of_mem a his
  obtain ⟨b, hb⟩ := hd
  have he : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), F.representative z = f i z * b.representative z := by
    apply Germ.coe_eq.mp
    change (F.representative : Germ (𝓝 (0 : ℂ × ℂ)) ℂ) =
      (f i : Germ (𝓝 (0 : ℂ × ℂ)) ℂ) * (b.representative : Germ (𝓝 (0 : ℂ × ℂ)) ℂ)
    rw [F.representative_germ, b.representative_germ]
    exact congrArg Subtype.val hb
  have ht : Tendsto (fun y : ℂ => L (0, y)) (𝓝 0) (𝓝 (0 : ℂ × ℂ)) :=
    (AnalyticPlaneGerm.linear_tendsto_zero L).comp
      (show Tendsto (fun y : ℂ => ((0 : ℂ), y)) (𝓝 0) (𝓝 (0 : ℂ × ℂ)) from
        (continuous_const.prodMk continuous_id).continuousAt)
  apply hL
  filter_upwards [ht.eventually he, hz] with y hy hfy
  simpa only [hfy, zero_mul] using hy

end
end Ueda.Oka

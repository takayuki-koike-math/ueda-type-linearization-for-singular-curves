module
public import UedaTypeLinearization.LocalExtension.WeierstrassPreparationInput
public import Mathlib.Analysis.Analytic.Uniqueness

/-! Every nonzero analytic plane germ has a regular linear direction.
An analytic line through a nearby nonzero value avoids the need to choose
a particular homogeneous Taylor coefficient. -/
@[expose] public section
open Set Metric Filter
open scoped Topology
namespace Ueda.Preparation
noncomputable section
set_option backward.isDefEq.respectTransparency false

def triangularCoordinates (a b : ℂ) (hb : b ≠ 0) : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) where
  toFun z := (z.1 + a * z.2, b * z.2)
  invFun z := (z.1 - a * (z.2 / b), z.2 / b)
  left_inv z := by ext <;> dsimp <;> field_simp <;> ring
  right_inv z := by ext <;> dsimp <;> field_simp <;> ring
  map_add' z w := by ext <;> dsimp <;> ring
  map_smul' c z := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem exists_axis_coordinates (v : ℂ × ℂ) (hv : v ≠ 0) :
    ∃ L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ), ∀ w : ℂ, L (0, w) = w • v := by
  by_cases hb : v.2 = 0
  · have ha : v.1 ≠ 0 := by
      intro ha
      apply hv
      ext <;> assumption
    refine ⟨(triangularCoordinates v.2 v.1 ha).trans
      (ContinuousLinearEquiv.prodComm ℂ ℂ ℂ), ?_⟩
    intro w
    ext <;> simp [triangularCoordinates, hb, mul_comm]
  · refine ⟨triangularCoordinates v.1 v.2 hb, ?_⟩
    intro w
    ext <;> simp [triangularCoordinates, mul_comm]

theorem exists_regular_direction {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    (h0 : (0 : ℂ × ℂ) ∈ Ω) (s : ℂ × ℂ → ℂ) (hs : AnalyticOnNhd ℂ s Ω)
    (hs0 : s 0 = 0) (hn : ¬ ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), s z = 0) :
    ∃ L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ),
      ¬ ∀ᶠ w in 𝓝 (0 : ℂ), s (L (0, w)) = 0 := by
  obtain ⟨δ, hδ, hδΩ⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds h0)
  obtain ⟨v, hv, hsv⟩ : ∃ v ∈ ball (0 : ℂ × ℂ) (δ / 2), s v ≠ 0 := by
    by_contra! h
    exact hn (Filter.mem_of_superset (ball_mem_nhds _ (half_pos hδ)) h)
  have hv0 : v ≠ 0 := by intro he; exact hsv (he ▸ hs0)
  let g : ℂ → ℂ := fun w => s (w • v)
  have hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 2) := by
    apply hs.comp (analyticOnNhd_id.smul analyticOnNhd_const)
    intro w hw
    apply hδΩ
    rw [mem_ball, dist_zero_right, norm_smul]
    have hw' : ‖w‖ < 2 := mem_ball_zero_iff.mp hw
    have hv' : ‖v‖ < δ / 2 := mem_ball_zero_iff.mp hv
    calc
      ‖w‖ * ‖v‖ ≤ ‖w‖ * (δ / 2) := mul_le_mul_of_nonneg_left hv'.le (norm_nonneg _)
      _ < 2 * (δ / 2) := mul_lt_mul_of_pos_right hw' (half_pos hδ)
      _ = δ := by ring
  have hng : ¬ ∀ᶠ w in 𝓝 (0 : ℂ), g w = 0 := by
    intro hz
    have he := hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) 2).isPreconnected (mem_ball_self (by norm_num)) hz
    have h1 : (1 : ℂ) ∈ ball 0 2 := by simp
    have hh := he h1
    exact hsv (by simpa [g] using hh)
  obtain ⟨L, hL⟩ := exists_axis_coordinates v hv0
  refine ⟨L, ?_⟩
  simpa only [hL] using hng

end
end Ueda.Preparation

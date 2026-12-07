module
public import UedaTypeLinearization.Preparation.GermPreparation

/-! C02 in its original unchanged type, derived from analytic preparation.
The sole remaining named input in this derivation is the existing C04. -/
@[expose] public section
open Set Filter Metric
open scoped Topology
namespace Ueda.Preparation
noncomputable section
open Extension
set_option backward.isDefEq.respectTransparency false

theorem exists_planePreparation_from_germ {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    (h0 : (0 : ℂ × ℂ) ∈ Ω) (s : ℂ × ℂ → ℂ) (hs0 : s 0 = 0)
    (L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ)) (P : GermPreparation (s ∘ L)) :
    Nonempty (PlanePreparation s Ω) := by
  have hmaps : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), L z ∈ Ω := by
    exact L.continuous.continuousAt.preimage_mem_nhds (by simpa only [map_zero] using hΩ.mem_nhds h0)
  have hall : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ),
      AnalyticAt ℂ P.unit z ∧ P.unit z ≠ 0 ∧ L z ∈ Ω ∧
      s (L z) = P.unit z * (coefficientPolynomial P.coefficient (P.degree + 1) z.1).eval z.2 := by
    filter_upwards [P.unit_analytic.eventually_analyticAt,
      P.unit_analytic.continuousAt.eventually_ne P.unit_nonzero, hmaps, P.factorization]
      with z hz hn hm hf
    exact ⟨hz, hn, hm, hf⟩
  obtain ⟨a, ha, haAll⟩ := Metric.eventually_nhds_iff_ball.mp hall
  have hcoeff : ∀ᶠ x in 𝓝 (0 : ℂ), ∀ i : Fin (P.degree + 1),
      AnalyticAt ℂ (fun y => P.coefficient y i) x :=
    Filter.eventually_all.mpr (fun i => (P.coefficient_analytic i).eventually_analyticAt)
  obtain ⟨b, hb, hbAll⟩ := Metric.eventually_nhds_iff_ball.mp hcoeff
  let R : ℝ := min a b
  have hR : 0 < R := lt_min ha hb
  have hPa : planePolydisc R R ⊆ ball (0 : ℂ × ℂ) a := by
    intro z hz
    rw [mem_ball, dist_zero_right, Prod.norm_def]
    exact max_lt ((mem_ball_zero_iff.mp hz.1).trans_le (min_le_left _ _))
      ((mem_ball_zero_iff.mp hz.2).trans_le (min_le_left _ _))
  refine ⟨{
    coordinateChange := L
    degree := P.degree
    degree_pos := P.degree_pos (by simpa only [Function.comp_apply, map_zero] using hs0)
    baseRadius := R
    fiberRadius := R
    baseRadius_pos := hR
    fiberRadius_pos := hR
    coefficient := P.coefficient
    unit := P.unit
    mapsTo := fun z hz => (haAll z (hPa hz)).2.2.1
    coefficient_analytic := fun i hi x hx => hbAll x (ball_subset_ball (min_le_right _ _) hx) ⟨i, hi⟩
    leading_one := fun x _ => P.leading_one x
    lower_zero := P.lower_zero
    unit_analytic := fun z hz => (haAll z (hPa hz)).1
    unit_nonzero := fun z hz => (haAll z (hPa hz)).2.1
    factorization := fun z hz => (haAll z (hPa hz)).2.2.2 }⟩

end
end Ueda.Preparation

namespace Ueda.Background
open Ueda.Preparation

theorem planeWeierstrassPreparation_proved (hA : PlaneHolomorphicAnalytic) :
    PlaneWeierstrassPreparation := by
  intro Ω hΩ h0 s hs hs0 hn
  obtain ⟨L, hL⟩ := exists_regular_direction hΩ h0 s hs hs0 hn
  have hF : AnalyticAt ℂ (s ∘ L) 0 :=
    (hs 0 h0).comp_of_eq (L.analyticAt 0) (map_zero L)
  obtain ⟨P⟩ := exists_germPreparation hA (s ∘ L) hF hL
  exact exists_planePreparation_from_germ hΩ h0 s hs0 L P

end Ueda.Background

module

public import UedaTypeLinearization.CoverConstruction.NormalizationGeometry
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.Compact

/-! Local finite-dimensional lower bounds and their global compact extension.
The global metric comparison and diameter are conclusions, not inputs. -/

@[expose] public section
open Set Metric
namespace Ueda.Geometry
noncomputable section

variable {H H' : Type*} [Group H] [MetricSpace H] [CompactSpace H]
  [Group H'] [MetricSpace H']

theorem compact_distance_bound : ∃ R : ℝ, 0 < R ∧ ∀ x : H, dist 1 x ≤ R := by
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty : (univ : Set H).Nonempty)
    (continuous_const.dist continuous_id).continuousOn
  exact ⟨dist 1 x + 1, by positivity, fun y => (hx (mem_univ y)).trans (by dsimp; linarith)⟩

/-- Compactness supplies the positive separation away from the identity.
No smooth or analytic estimate is used here. -/
theorem compact_distance_comparison (f : H →* H') (hf : Continuous f)
    (hinj : Function.Injective f) (U : Set H) (hU : IsOpen U) (h1 : 1 ∈ U)
    (c₀ : ℝ) (hc₀ : 0 < c₀) (hlocal : ∀ x ∈ U, c₀ * dist 1 x ≤ dist 1 (f x)) :
    ∃ c R : ℝ, 0 < c ∧ 0 < R ∧
      (∀ x, c * dist 1 x ≤ dist 1 (f x)) ∧ (∀ x : H, dist 1 x ≤ R) := by
  obtain ⟨R, hR, hb⟩ := compact_distance_bound (H := H)
  by_cases hne : Uᶜ.Nonempty
  · obtain ⟨x, hx, hmin⟩ := hU.isClosed_compl.isCompact.exists_isMinOn hne
      (continuous_const.dist hf).continuousOn
    have hx1 : x ≠ 1 := by intro he; exact hx (he ▸ h1)
    have hfx : f x ≠ 1 := by intro he; exact hx1 (hinj (he.trans f.map_one.symm))
    have hd : 0 < dist 1 (f x) := dist_pos.mpr (Ne.symm hfx)
    refine ⟨min c₀ (dist 1 (f x) / R), R, lt_min hc₀ (div_pos hd hR), hR, ?_, hb⟩
    intro y
    by_cases hy : y ∈ U
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) dist_nonneg).trans (hlocal y hy)
    · calc
        min c₀ (dist 1 (f x) / R) * dist 1 y ≤ (dist 1 (f x) / R) * R :=
          mul_le_mul (min_le_right _ _) (hb y) dist_nonneg (div_nonneg hd.le hR.le)
        _ = dist 1 (f x) := div_mul_cancel₀ _ (ne_of_gt hR)
        _ ≤ dist 1 (f y) := hmin hy
  · refine ⟨c₀, R, hc₀, hR, ?_, hb⟩
    intro y
    exact hlocal y (by by_contra hy; exact hne ⟨y, hy⟩)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Injectivity of the tangent map is derived from an injective group map
and compatible exponential maps, using only local injectivity at zero. -/
theorem linear_injective_of_exponential (f : H →* H') (hf : Function.Injective f)
    (A : E →ₗ[ℝ] F) (expE : E → H) (expF : F → H')
    (hnatural : ∀ v, f (expE v) = expF (A v))
    (ε : ℝ) (hε : 0 < ε) (hexp : Set.InjOn expE (ball 0 ε)) :
    Function.Injective A := by
  have hker (v : E) (hv : A v = 0) : v = 0 := by
    let c : ℝ := ε / (2 * (‖v‖ + 1))
    have hden : 0 < 2 * (‖v‖ + 1) := by positivity
    have hc : 0 < c := div_pos hε hden
    have hn : ‖c • v‖ < ε := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      dsimp only [c]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      nlinarith [norm_nonneg v]
    have hs : c • v = 0 := hexp (by simpa only [dist_zero_right, mem_ball] using hn)
      (mem_ball_self hε) (hf (by rw [hnatural, hnatural, map_smul, hv, smul_zero, map_zero]))
    exact (smul_eq_zero.mp hs).resolve_left (ne_of_gt hc)
  intro v w h
  exact sub_eq_zero.mp (hker (v - w) (by rw [map_sub, h, sub_self]))

/-- Norm equivalence supplies the local constant from an injective linear map. -/
theorem linear_norm_lower_bound (A : E →ₗ[ℝ] F) (hA : Function.Injective A) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ≤ ‖A v‖ := by
  obtain ⟨K, hK, hanti⟩ := A.injective_iff_antilipschitz.mp hA
  have hKr : 0 < (K : ℝ) := hK
  refine ⟨(K : ℝ)⁻¹, inv_pos.mpr hKr, ?_⟩
  intro v
  have hb := hanti.le_mul_dist v 0
  simp only [map_zero, dist_zero_right] at hb
  exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hKr.le)).trans_eq
    (by field_simp)

/-- Euclidean coordinates for a given pullback. This is geometric data;
there is no global lower bound, diameter, or Cech constant in this record. -/
structure EuclideanPullbackChart (f : H →* H') (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  domain : Set H
  isOpen : IsOpen domain
  identity_mem : 1 ∈ domain
  coord : H → E
  linear : E →ₗ[ℝ] F
  injective : Function.Injective linear
  source_norm : ∀ x ∈ domain, dist 1 x = ‖coord x‖
  target_norm : ∀ x ∈ domain, dist 1 (f x) = ‖linear (coord x)‖

theorem EuclideanPullbackChart.distance_comparison {f : H →* H'}
    (Q : EuclideanPullbackChart f E F) (hf : Continuous f) (hinj : Function.Injective f) :
    ∃ c R : ℝ, 0 < c ∧ 0 < R ∧
      (∀ x, c * dist 1 x ≤ dist 1 (f x)) ∧ (∀ x : H, dist 1 x ≤ R) := by
  obtain ⟨c, hc, hbound⟩ := linear_norm_lower_bound Q.linear Q.injective
  apply compact_distance_comparison f hf hinj Q.domain Q.isOpen Q.identity_mem c hc
  intro x hx
  rw [Q.source_norm x hx, Q.target_norm x hx]
  exact hbound _

/-- The ordinary exponential-map description of a continuous homomorphism
of compact abelian Lie groups in Euclidean metrics. Injectivity of either
the linear map or the group homomorphism is not a field. -/
structure ExponentialPullbackData (f : H →* H') (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  expSource : E → H
  expTarget : F → H'
  linear : E →ₗ[ℝ] F
  natural : ∀ v, f (expSource v) = expTarget (linear v)
  radius : ℝ
  radius_pos : 0 < radius
  exp_injective : Set.InjOn expSource (ball 0 radius)
  domain : Set H
  isOpen : IsOpen domain
  identity_mem : 1 ∈ domain
  coord : H → E
  source_norm : ∀ x ∈ domain, dist 1 x = ‖coord x‖
  target_norm : ∀ x ∈ domain, dist 1 (f x) = ‖linear (coord x)‖

def ExponentialPullbackData.toEuclideanChart {f : H →* H'}
    (Q : ExponentialPullbackData f E F) (hinj : Function.Injective f) :
    EuclideanPullbackChart f E F where
  domain := Q.domain
  isOpen := Q.isOpen
  identity_mem := Q.identity_mem
  coord := Q.coord
  linear := Q.linear
  injective := linear_injective_of_exponential f hinj Q.linear Q.expSource Q.expTarget
    Q.natural Q.radius Q.radius_pos Q.exp_injective
  source_norm := Q.source_norm
  target_norm := Q.target_norm

theorem ExponentialPullbackData.distance_comparison {f : H →* H'}
    (Q : ExponentialPullbackData f E F) (hf : Continuous f) (hinj : Function.Injective f) :
    ∃ c R : ℝ, 0 < c ∧ 0 < R ∧
      (∀ x, c * dist 1 x ≤ dist 1 (f x)) ∧ (∀ x : H, dist 1 x ≤ R) :=
  (Q.toEuclideanChart hinj).distance_comparison hf hinj

end
end Ueda.Geometry

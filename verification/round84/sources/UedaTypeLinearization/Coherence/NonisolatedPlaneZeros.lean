module
public import UedaTypeLinearization.Analyticity.UnconditionalLocalAlgebra
public import UedaTypeLinearization.LocalExtension.MonicRootLocalization

/-! A holomorphic function on a plane domain cannot have an isolated zero. -/
@[expose] public section
open Set Filter Metric Polynomial
open scoped Topology
namespace Ueda.Oka
noncomputable section
open Extension
set_option backward.isDefEq.respectTransparency false

theorem exists_nonzero_plane_zero
    (Ω : Set (ℂ × ℂ)) (hΩ : IsOpen Ω) (h0 : (0 : ℂ × ℂ) ∈ Ω)
    (s : ℂ × ℂ → ℂ) (hs : AnalyticOnNhd ℂ s Ω) (hs0 : s 0 = 0) :
    ∃ z ∈ Ω, z ≠ 0 ∧ s z = 0 := by
  by_cases hz : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), s z = 0
  · obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
      ((show ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), z ∈ Ω from hΩ.mem_nhds h0).and hz)
    let z : ℂ × ℂ := ((r / 2 : ℝ), 0)
    have hzball : z ∈ ball (0 : ℂ × ℂ) r := by
      rw [mem_ball, dist_zero_right, Prod.norm_def]
      dsimp [z]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr), norm_zero,
        max_eq_left (half_pos hr).le]
      exact half_lt_self hr
    refine ⟨z, (hball z hzball).1, ?_, (hball z hzball).2⟩
    intro he
    have h := congrArg (fun w : ℂ × ℂ => w.1.re) he
    change r / 2 = 0 at h
    linarith
  · obtain ⟨Q⟩ := Background.planeWeierstrassPreparation_unconditional Ω hΩ h0 s hs hs0 hz
    obtain ⟨b, hb, hroots⟩ := exists_root_containment_radius Q.coefficient Q.degree
      (fun i hi => (Q.coefficient_analytic i (by omega) 0 (mem_ball_self Q.baseRadius_pos)).continuousAt)
      Q.lower_zero Q.fiberRadius Q.fiberRadius_pos
    let a : ℝ := min Q.baseRadius b / 2
    have ha : 0 < a := half_pos (lt_min Q.baseRadius_pos hb)
    have haR : a < Q.baseRadius := (half_lt_self (lt_min Q.baseRadius_pos hb)).trans_le (min_le_left _ _)
    have hab : a < b := (half_lt_self (lt_min Q.baseRadius_pos hb)).trans_le (min_le_right _ _)
    let x : ℂ := a
    have hxR : x ∈ ball (0 : ℂ) Q.baseRadius := by
      simpa only [mem_ball, dist_zero_right, x, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ha] using haR
    have hxb : x ∈ ball (0 : ℂ) b := by
      simpa only [mem_ball, dist_zero_right, x, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ha] using hab
    have hd : 0 < (coefficientPolynomial Q.coefficient (Q.degree + 1) x).natDegree := by
      rw [coefficientPolynomial_natDegree_of_top_one _ _ _ (Q.leading_one x hxR)]
      exact Q.degree_pos
    obtain ⟨y, hy⟩ := Complex.exists_root (Polynomial.natDegree_pos_iff_degree_pos.mp hd)
    have hxy : (x, y) ∈ planePolydisc Q.baseRadius Q.fiberRadius :=
      ⟨hxR, mem_ball_zero_iff.mpr (hroots x hxb (Q.leading_one x hxR) y hy)⟩
    refine ⟨Q.coordinateChange (x, y), Q.mapsTo hxy, ?_, ?_⟩
    · intro he
      have hxy0 : (x, y) = 0 := Q.coordinateChange.injective (he.trans (map_zero _).symm)
      have hx0 := congrArg (fun z : ℂ × ℂ => z.1.re) hxy0
      change a = 0 at hx0
      exact (ne_of_gt ha) hx0
    · rw [Q.factorization (x, y) hxy, show (coefficientPolynomial Q.coefficient (Q.degree + 1) x).eval y = 0 from hy,
        mul_zero]

end
end Ueda.Oka

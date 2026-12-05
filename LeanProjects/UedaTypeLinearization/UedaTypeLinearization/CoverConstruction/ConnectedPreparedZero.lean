module

public import UedaTypeLinearization.CoverConstruction.ConnectedProjection

/-! Connectedness of the prepared zero locus from the already proved root
margin and vertical regularity. No connectedness or proper mapping axiom. -/

@[expose] public section
open Set Filter Metric Polynomial TopologicalSpace
open scoped Topology ContDiff Manifold
namespace Ueda.Extension
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem continuous_coefficientPolynomial_eval_finite
    {B : Type*} [TopologicalSpace B] (c : B → ℕ → ℂ) (n : ℕ)
    (hc : ∀ i < n, Continuous (fun x => c x i)) :
    Continuous (fun z : B × ℂ => (coefficientPolynomial c n z.1).eval z.2) := by
  induction n with
  | zero => simpa [coefficientPolynomial] using
      (continuous_const : Continuous (fun _ : B × ℂ => (0 : ℂ)))
  | succ n ih =>
    simpa only [coefficientPolynomial, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Pi.add_def, Pi.mul_def, Pi.pow_def, Function.comp_def] using
      (ih (fun i hi => hc i (by omega))).add
        (((hc n (by omega)).comp continuous_fst).mul (continuous_snd.pow n))

theorem prepared_zero_connected
    (S : ℂ × ℂ → ℂ) (c : ℂ → ℕ → ℂ) (d : ℕ) (hd : 0 < d)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : ∀ i < d + 1, ContinuousOn (fun x => c x i) (ball 0 a))
    (hlead : c 0 d = 1) (hlower : ∀ i < d, c 0 i = 0)
    (hroots : ∀ x ∈ ball (0 : ℂ) a, ∀ y,
      (coefficientPolynomial c (d + 1) x).eval y = 0 → ‖y‖ < b)
    (hs : AnalyticOnNhd ℂ S (planePolydisc a b))
    (heq : ∀ z ∈ planePolydisc a b,
      S z = 0 ↔ (coefficientPolynomial c (d + 1) z.1).eval z.2 = 0)
    (hvertical : ∀ z ∈ planePolydisc a b, z.1 ≠ 0 → S z = 0 →
      deriv (fun t => S (z.1, t)) z.2 ≠ 0) :
    IsConnected {z | z ∈ planePolydisc a b ∧ S z = 0} := by
  let B := ↥(ball (0 : ℂ) a)
  let N : Set (B × ℂ) := {z | (coefficientPolynomial c (d + 1) z.1.val).eval z.2 = 0}
  have hpoly : ∀ y, (coefficientPolynomial c (d + 1) 0).eval y = y ^ d := by
    intro y
    rw [coefficientPolynomial_eval_sum, Finset.sum_range_succ, hlead, one_mul]
    have hz : ∑ i ∈ Finset.range d, c 0 i * y ^ i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [hlower i (Finset.mem_range.mp hi), zero_mul]
    rw [hz, zero_add]
  let o : N := ⟨(⟨0, mem_ball_self ha⟩, 0), by
    change (coefficientPolynomial c (d + 1) 0).eval 0 = 0
    rw [hpoly, zero_pow (by omega)]⟩
  let π : N → B := fun z => z.val.1
  have hN : IsClosed N := by
    apply isClosed_eq _ continuous_const
    simpa only [coefficientPolynomial_comp_parameter] using continuous_coefficientPolynomial_eval_finite
      (fun x : B => c x.val) (d + 1)
      (fun i hi => continuousOn_iff_continuous_restrict.mp (hc i hi))
  have hclosed : IsClosedMap π := Ueda.Cover.closedMap_bounded_zero_projection N hN
    (closedBall (0 : ℂ) b) (isCompact_closedBall _ _) (by
      intro z hz
      exact mem_closedBall_zero_iff.mpr (hroots z.1.val z.1.property z.2 hz).le)
  have hfibre : ∀ z, π z = π o → z = o := by
    intro z he
    have hx : z.val.1.val = 0 := congrArg Subtype.val he
    have hy : z.val.2 = 0 := by
      have hz := z.property
      change (coefficientPolynomial c (d + 1) z.val.1.val).eval z.val.2 = 0 at hz
      rw [hx, hpoly] at hz
      exact eq_zero_of_pow_eq_zero hz
    apply Subtype.ext
    exact Prod.ext he hy
  have hopen : ∀ U : Set N, IsOpen U → (∀ z ∈ U, π z ≠ π o) → IsOpen (π '' U) := by
    intro U hU haway
    obtain ⟨D, hD, hUD⟩ := isOpen_induced_iff.mp hU
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨z, hz, rfl⟩
    let p : ℂ × ℂ := (z.val.1.val, z.val.2)
    have hp : p ∈ planePolydisc a b := ⟨z.val.1.property,
      mem_ball_zero_iff.mpr (hroots z.val.1.val z.val.1.property z.val.2 z.property)⟩
    have hp0 : S p = 0 := (heq p hp).mpr z.property
    have hpx : p.1 ≠ 0 := by
      intro he
      exact haway z hz (Subtype.ext he)
    obtain ⟨Q⟩ := exists_transverseInverseBranch S (planePolydisc a b)
      (isOpen_ball.prod isOpen_ball) p hp (hs p hp) hp0 (hvertical p hp hpx hp0)
    have hcenter : Q.chart.symm (p.1, 0) = p := by
      have ht : Q.chart p = (p.1, 0) := by rw [Q.chart_eq]; simp only [hp0]
      rw [← ht, Q.chart.left_inv Q.center_source]
    let g : B → B × ℂ := fun x => (x, Q.Y (x.val, 0))
    have hg : ContinuousAt g (π z) := by
      have houter : ContinuousAt Q.chart.symm (p.1, 0) :=
        (Q.inverse_analytic (p.1, 0)
          ⟨mem_ball_self Q.horizontal_pos, mem_ball_self Q.transverse_pos⟩).continuousAt
      have hinner : ContinuousAt (fun x : B => (x.val, (0 : ℂ))) (π z) :=
        continuous_subtype_val.continuousAt.prodMk continuousAt_const
      change ContinuousAt (fun x : B => (x, (Q.chart.symm (x.val, 0)).2)) (π z)
      exact continuousAt_id.prodMk
        (houter.comp (f := fun x : B => (x.val, (0 : ℂ))) hinner).snd
    have hgcenter : g (π z) = z.val := by
      apply Prod.ext
      · rfl
      · change (Q.chart.symm (p.1, 0)).2 = p.2
        exact congrArg (fun w : ℂ × ℂ => w.2) hcenter
    have hzD : z.val ∈ D := show z ∈ Subtype.val ⁻¹' D from hUD.symm ▸ hz
    have heD : ∀ᶠ x in 𝓝 (π z), g x ∈ D := by
      apply hg.preimage_mem_nhds
      exact hD.mem_nhds (hgcenter.symm ▸ hzD)
    have heB : ∀ᶠ x : B in 𝓝 (π z), x.val ∈ ball p.1 Q.horizontalRadius :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds (mem_ball_self Q.horizontal_pos))
    filter_upwards [heD, heB] with x hxD hxB
    have hxbox : (x.val, (0 : ℂ)) ∈ Q.targetBox :=
      ⟨hxB, mem_ball_self Q.transverse_pos⟩
    have hpoint : Q.chart.symm (x.val, 0) = (x.val, Q.Y (x.val, 0)) :=
      Prod.ext (Q.inverse_first_coordinate hxbox) rfl
    have hxrange : (x.val, Q.Y (x.val, 0)) ∈ planePolydisc a b := by
      rw [← hpoint]
      exact Q.inverse_range hxbox
    have hxN : g x ∈ N := (heq _ hxrange).mp (Q.inverse_equation hxbox)
    exact ⟨⟨g x, hxN⟩, hUD ▸ hxD, rfl⟩
  have hB : IsConnected (ball (0 : ℂ) a) :=
    (convex_ball (0 : ℂ) a).isConnected ⟨0, mem_ball_self ha⟩
  letI : PreconnectedSpace B := isPreconnected_iff_preconnectedSpace.mp hB.isPreconnected
  letI : PreconnectedSpace N := Ueda.Cover.preconnected_of_closed_projection π o hclosed hfibre hopen
  have hcon : IsConnected (Set.univ : Set N) :=
    ⟨⟨o, mem_univ _⟩, isPreconnected_univ⟩
  let f : N → ℂ × ℂ := fun z => (z.val.1.val, z.val.2)
  have hf : Continuous f :=
    ((continuous_subtype_val.comp continuous_fst).comp continuous_subtype_val).prodMk
      (continuous_snd.comp continuous_subtype_val)
  have himage : f '' Set.univ = {z | z ∈ planePolydisc a b ∧ S z = 0} := by
    ext z
    constructor
    · rintro ⟨w, _, rfl⟩
      have hw : f w ∈ planePolydisc a b := ⟨w.val.1.property,
        mem_ball_zero_iff.mpr (hroots w.val.1.val w.val.1.property w.val.2 w.property)⟩
      exact ⟨hw, (heq _ hw).mpr w.property⟩
    · intro hz
      exact ⟨⟨(⟨z.1, hz.1.1⟩, z.2), (heq z hz.1).mp hz.2⟩, mem_univ _, rfl⟩
  rw [← himage]
  exact hcon.image f hf.continuousOn

end
end Ueda.Extension

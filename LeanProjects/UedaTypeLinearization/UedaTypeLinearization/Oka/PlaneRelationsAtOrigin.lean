module
public import UedaTypeLinearization.Oka.FinitePreparation

/-! Oka I's uniform relation statement in two variables at the origin.
The proof is ANNS III.1.41: simultaneous preparation, a finite coefficient
system in one variable, bounded polynomial relations, and unit transport. -/
@[expose] public section
open Set Filter
open scoped Topology BigOperators Classical
namespace Ueda.Oka
noncomputable section
open Extension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {ι : Type} [Fintype ι]

theorem exists_planeRelationGenerators_of_zero (f : ι → ℂ × ℂ → ℂ)
    (hf : ∀ i, AnalyticAt ℂ (f i) 0) (hz : ∀ i, ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), f i z = 0) :
    Nonempty (PlaneRelationGenerators f 0) := by
  have hfa : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), ∀ i, AnalyticAt ℂ (f i) z :=
    Filter.eventually_all.mpr (fun i => (hf i).eventually_analyticAt)
  obtain ⟨U, hUsub, hU, h0U⟩ := mem_nhds_iff.mp (hfa.and (Filter.eventually_all.mpr hz))
  let e := Fintype.equivFin ι
  let G (l : Fin (Fintype.card ι)) (i : ι) (_ : ℂ × ℂ) : ℂ := if e i = l then 1 else 0
  have hG (l : Fin (Fintype.card ι)) (i : ι) : AnalyticOnNhd ℂ (G l i) U :=
    fun _ _ => analyticAt_const
  refine ⟨{ domain := U, isOpen := hU, point_mem := h0U,
            analytic := fun i z hz => (hUsub hz).1 i,
            count := Fintype.card ι, generator := G, generator_analytic := hG,
            relation := ?_, generates := ?_ }⟩
  · intro l z hz
    simp only [(hUsub hz).2, zero_mul, Finset.sum_const_zero]
  · intro q hq g _
    let K := Submodule.span AnalyticPlaneGerm
      (range (fun l i => planeGermAt (G l i) q (hG l i q hq)))
    have he : g = ∑ l, g (e.symm l) • (fun i => planeGermAt (G l i) q (hG l i q hq)) := by
      funext i
      have hh (l : Fin (Fintype.card ι)) : planeGermAt (G l i) q (hG l i q hq) =
          if e i = l then 1 else 0 := by dsimp [G, planeGermAt]; split_ifs <;> rfl
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hh]
      simp
    rw [he]
    exact K.sum_mem (fun l _ => K.smul_mem _ (Submodule.subset_span (mem_range_self l)))

theorem exists_planeRelationGenerators_zero_center (f : ι → ℂ × ℂ → ℂ)
    (hf : ∀ i, AnalyticAt ℂ (f i) 0) : Nonempty (PlaneRelationGenerators f 0) := by
  obtain ⟨L, hP⟩ := finite_preparation f hf
  let P (i : ι) : AnalyticUnitPolynomialFactor (fun z => f i (L z)) := Classical.choice (hP i)
  have hfL (i : ι) : AnalyticAt ℂ (fun z => f i (L z)) 0 :=
    (hf i).comp_of_eq (L.analyticAt 0) (map_zero L)
  let s := Finset.univ.filter (fun i => ∀ x, (P i).coefficient (Fin.last (P i).degree) x = 1)
  by_cases hs : s.Nonempty
  · obtain ⟨k, hks, hmax⟩ := s.exists_max_image (fun i => (P i).degree) hs
    let N := (P k).degree
    have hdeg (i : ι) : (P i).degree ≤ N := by
      rcases (P i).monic_or_zero with hi | hi
      · exact hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      · rw [hi.1]; exact Nat.zero_le _
    let c (i : ι) := paddedCoefficient (P i).coefficient N
    have hc (i : ι) (j : Fin (N + 1)) : AnalyticAt ℂ (c i j) 0 :=
      paddedCoefficient_analytic (P i).coefficient (P i).coefficient_analytic N j
    have htop : ∀ᶠ x in 𝓝 (0 : ℂ), c k (Fin.last N) x = 1 := by
      apply Eventually.of_forall
      intro x
      simp only [c, N, paddedCoefficient, Fin.val_last, dif_pos (Nat.lt_succ_self _)]
      have he : (⟨(P k).degree, Nat.lt_succ_self (P k).degree⟩ : Fin ((P k).degree + 1)) =
          Fin.last (P k).degree := Fin.ext rfl
      rw [he]
      exact (Finset.mem_filter.mp hks).2 x
    obtain ⟨D⟩ := exists_preparedPlaneRelationGenerators N c hc k htop
    have hfa : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), ∀ i, AnalyticAt ℂ (fun w => f i (L w)) z :=
      Filter.eventually_all.mpr (fun i => (hfL i).eventually_analyticAt)
    have hua : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), ∀ i, AnalyticAt ℂ (P i).unit z :=
      Filter.eventually_all.mpr (fun i => (P i).unit_analytic.eventually_analyticAt)
    have hun : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), ∀ i, (P i).unit z ≠ 0 :=
      Filter.eventually_all.mpr (fun i => (P i).unit_analytic.continuousAt.eventually_ne (P i).unit_nonzero)
    have hfactor : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), ∀ i,
        f i (L z) = (P i).unit z * polynomialFamily (c i) z := by
      filter_upwards [Filter.eventually_all.mpr (fun i => (P i).factorization)] with z hz
      intro i
      rw [polynomialFamily_pad (P i).coefficient N (hdeg i)]
      exact hz i
    obtain ⟨V, hVsub, hV, h0V⟩ := mem_nhds_iff.mp (hfa.and (hua.and (hun.and hfactor)))
    obtain ⟨E⟩ := D.of_unit_multiple V hV h0V (fun i z => f i (L z)) (fun i => (P i).unit)
      (fun i z hz => (hVsub hz).1 i) (fun i z hz => (hVsub hz).2.1 i)
      (fun i z hz => (hVsub hz).2.2.1 i) (fun i z hz => (hVsub hz).2.2.2 i)
    simpa only [map_zero] using E.of_linear L
  · have hzero (i : ι) : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), f i (L z) = 0 := by
      have hi : ¬ ∀ x, (P i).coefficient (Fin.last (P i).degree) x = 1 := by
        intro h
        exact hs ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
      have hc := ((P i).monic_or_zero.resolve_left hi).2
      simpa only [polynomialFamily_eq_sum, hc, zero_mul, Finset.sum_const_zero, mul_zero] using
        (P i).factorization
    obtain ⟨D⟩ := exists_planeRelationGenerators_of_zero (fun i z => f i (L z)) hfL hzero
    simpa only [map_zero] using D.of_linear L

end
end Ueda.Oka

module
public import UedaTypeLinearization.Oka.OneVariableGerms

/-! The one-dimensional step of ANNS III.1.41. One finite family of actual
analytic relation sections generates the relation module at every point of
a common open neighbourhood. This is stronger than finite generation at the
central stalk and does not assume any coherence theorem. -/
@[expose] public section
open Set Filter
open scoped Topology BigOperators
namespace Ueda.Oka
noncomputable section
open Extension
set_option backward.isDefEq.respectTransparency false

structure OneVariableRelationGenerators {n : ℕ} (f : Fin n → ℂ → ℂ) (p : ℂ) where
  domain : Set ℂ
  isOpen : IsOpen domain
  point_mem : p ∈ domain
  analytic : ∀ i, AnalyticOnNhd ℂ (f i) domain
  count : ℕ
  generator : Fin count → Fin n → ℂ → ℂ
  generator_analytic : ∀ l i, AnalyticOnNhd ℂ (generator l i) domain
  relation : ∀ l x, x ∈ domain → (∑ i, f i x * generator l i x) = 0
  generates : ∀ q (hq : q ∈ domain) (g : Fin n → AnalyticCoefficientGerm),
    (∑ i, coefficientGermAt (f i) q (analytic i q hq) * g i) = 0 →
    g ∈ Submodule.span AnalyticCoefficientGerm
      (range (fun l i => coefficientGermAt (generator l i) q (generator_analytic l i q hq)))

theorem exists_oneVariableRelationGenerators_zero_center (n : ℕ) (f : Fin n → ℂ → ℂ)
    (hf : ∀ i, AnalyticAt ℂ (f i) 0) : Nonempty (OneVariableRelationGenerators f 0) := by
  classical
  let a (i : Fin n) := AnalyticCoefficientGerm.ofFun (f i) (hf i)
  have hfa : ∀ᶠ x in 𝓝 (0 : ℂ), ∀ i, AnalyticAt ℂ (f i) x :=
    Filter.eventually_all.mpr (fun i => (hf i).eventually_analyticAt)
  by_cases hz : ∀ i, a i = 0
  · have hzero : ∀ᶠ x in 𝓝 (0 : ℂ), ∀ i, f i x = 0 := by
      apply Filter.eventually_all.mpr
      intro i
      exact Germ.coe_eq.mp (congrArg Subtype.val (hz i))
    obtain ⟨U, hUsub, hU, h0U⟩ := mem_nhds_iff.mp (hfa.and hzero)
    let G (l i : Fin n) (_ : ℂ) : ℂ := if i = l then 1 else 0
    have hG (l i : Fin n) : AnalyticOnNhd ℂ (G l i) U := fun _ _ => analyticAt_const
    refine ⟨{ domain := U, isOpen := hU, point_mem := h0U,
              analytic := fun i x hx => (hUsub hx).1 i,
              count := n, generator := G, generator_analytic := hG,
              relation := ?_, generates := ?_ }⟩
    · intro l x hx
      apply Finset.sum_eq_zero
      intro i _
      rw [(hUsub hx).2 i, zero_mul]
    · intro q hq g _
      let K := Submodule.span AnalyticCoefficientGerm
        (range (fun l i => coefficientGermAt (G l i) q (hG l i q hq)))
      have he : g = ∑ l, g l • (fun i => coefficientGermAt (G l i) q (hG l i q hq)) := by
        funext i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hh (l : Fin n) : coefficientGermAt (G l i) q (hG l i q hq) =
            if i = l then 1 else 0 := by dsimp [G]; split_ifs <;> rfl
        simp only [hh]
        simp
      rw [he]
      exact K.sum_mem (fun l _ => K.smul_mem _ (Submodule.subset_span (mem_range_self l)))
  · have hn : ∃ i, a i ≠ 0 := not_forall.mp hz
    obtain ⟨k, hk, hd⟩ := least_order_member a hn
    choose b hb using hd
    let h (i : Fin n) := (b i).representative
    have hha : ∀ᶠ x in 𝓝 (0 : ℂ), ∀ i, AnalyticAt ℂ (h i) x :=
      Filter.eventually_all.mpr (fun i => (b i).representative_analytic.eventually_analyticAt)
    have hfac : ∀ᶠ x in 𝓝 (0 : ℂ), ∀ i, f i x = f k x * h i x := by
      apply Filter.eventually_all.mpr
      intro i
      apply Germ.coe_eq.mp
      change (f i : Germ (𝓝 (0 : ℂ)) ℂ) =
        (f k : Germ (𝓝 (0 : ℂ)) ℂ) * ((b i).representative : Germ (𝓝 (0 : ℂ)) ℂ)
      rw [(b i).representative_germ]
      exact congrArg Subtype.val (hb i)
    have hkn : ∀ᶠ x in 𝓝 (0 : ℂ), x ≠ 0 → f k x ≠ 0 := by
      rcases (hf k).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
      · exact (hk (Subtype.ext (Germ.coe_eq.mpr hzero))).elim
      · simpa only [nhdsWithin, eventually_inf_principal, mem_compl_iff, mem_singleton_iff] using hne
    obtain ⟨U, hUsub, hU, h0U⟩ := mem_nhds_iff.mp (hfa.and (hha.and (hfac.and hkn)))
    have hfU (i : Fin n) : AnalyticOnNhd ℂ (f i) U := fun x hx => (hUsub hx).1 i
    have hhU (i : Fin n) : AnalyticOnNhd ℂ (h i) U := fun x hx => (hUsub hx).2.1 i
    let G (l i : Fin n) (x : ℂ) : ℂ :=
      (if i = l then 1 else 0) - h l x * (if i = k then 1 else 0)
    have hG (l i : Fin n) : AnalyticOnNhd ℂ (G l i) U :=
      fun x hx => analyticAt_const.sub ((hhU l x hx).mul analyticAt_const)
    refine ⟨{ domain := U, isOpen := hU, point_mem := h0U, analytic := hfU,
              count := n, generator := G, generator_analytic := hG,
              relation := ?_, generates := ?_ }⟩
    · intro l x hx
      simp only [G, mul_sub, Finset.sum_sub_distrib]
      simp only [mul_assoc, mul_ite, mul_one, mul_zero]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [(hUsub hx).2.2.1 l]
      ring
    · intro q hq g hg
      let bq (i : Fin n) := coefficientGermAt (h i) q (hhU i q hq)
      let fq (i : Fin n) := coefficientGermAt (f i) q (hfU i q hq)
      have hfe (i : Fin n) : fq i = fq k * bq i := by
        exact (coefficientGermAt_congr (hfU i q hq) ((hfU k q hq).mul (hhU i q hq))
          (by filter_upwards [hU.mem_nhds hq] with x hx; exact (hUsub hx).2.2.1 i)).trans
            (coefficientGermAt_mul _ _ _ _ _)
      have hfkn : fq k ≠ 0 := by
        by_cases hq0 : q = 0
        · subst q
          simpa only [fq, coefficientGermAt_zero_center] using hk
        · intro he
          have hv := congrArg AnalyticCoefficientGerm.value he
          have hnq := (hUsub hq).2.2.2 hq0
          exact hnq (by simpa only [fq, coefficientGermAt_value, map_zero] using hv)
      have hbg : ∑ i, bq i * g i = 0 := by
        apply mul_left_cancel₀ hfkn
        rw [mul_zero, Finset.mul_sum]
        calc
          (∑ i, fq k * (bq i * g i)) = ∑ i, fq i * g i := by
            apply Finset.sum_congr rfl
            intro i _
            rw [← mul_assoc, ← hfe i]
          _ = 0 := hg
      let K := Submodule.span AnalyticCoefficientGerm
        (range (fun l i => coefficientGermAt (G l i) q (hG l i q hq)))
      have hGe (l i : Fin n) : coefficientGermAt (G l i) q (hG l i q hq) =
          (if i = l then 1 else 0) - bq l * (if i = k then 1 else 0) := by
        dsimp [G, bq, coefficientGermAt]
        split_ifs <;> rfl
      have he : g = ∑ l, g l • (fun i => coefficientGermAt (G l i) q (hG l i q hq)) := by
        funext i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hGe, mul_sub,
          Finset.sum_sub_distrib]
        have hcomm : (∑ l, g l * bq l) = 0 := by
          simpa only [mul_comm] using hbg
        by_cases hik : i = k
        · simp only [hik, ite_true, mul_one]
          simp [hcomm]
        · simp only [hik, ite_false, mul_zero, sub_zero, Finset.sum_const_zero]
          simp
      rw [he]
      exact K.sum_mem (fun l _ => K.smul_mem _ (Submodule.subset_span (mem_range_self l)))

end
end Ueda.Oka

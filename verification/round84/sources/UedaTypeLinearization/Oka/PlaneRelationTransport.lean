module
public import UedaTypeLinearization.Oka.PlaneGermTransport

/-! Uniform analytic relation generators are invariant under local unit
multiples and invertible linear coordinates. These constructions return
actual analytic functions on common open neighbourhoods. -/
@[expose] public section
open Set Filter
open scoped Topology BigOperators Classical
namespace Ueda.Oka
noncomputable section
open Extension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {ι : Type} [Fintype ι]

theorem PlaneRelationGenerators.of_unit_multiple {h : ι → ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (D : PlaneRelationGenerators h p) (V : Set (ℂ × ℂ)) (hV : IsOpen V) (hpV : p ∈ V)
    (f u : ι → ℂ × ℂ → ℂ) (hf : ∀ i, AnalyticOnNhd ℂ (f i) V)
    (hu : ∀ i, AnalyticOnNhd ℂ (u i) V) (hun : ∀ i z, z ∈ V → u i z ≠ 0)
    (he : ∀ i z, z ∈ V → f i z = u i z * h i z) :
    Nonempty (PlaneRelationGenerators f p) := by
  let U := D.domain ∩ V
  have hU : IsOpen U := D.isOpen.inter hV
  have hpU : p ∈ U := ⟨D.point_mem, hpV⟩
  have hfU (i : ι) : AnalyticOnNhd ℂ (f i) U := fun z hz => hf i z hz.2
  let G (l : Fin D.count) (i : ι) (z : ℂ × ℂ) := D.generator l i z / u i z
  have hG (l : Fin D.count) (i : ι) : AnalyticOnNhd ℂ (G l i) U :=
    fun z hz => (D.generator_analytic l i z hz.1).div (hu i z hz.2) (hun i z hz.2)
  refine ⟨{ domain := U, isOpen := hU, point_mem := hpU, analytic := hfU,
            count := D.count, generator := G, generator_analytic := hG,
            relation := ?_, generates := ?_ }⟩
  · intro l z hz
    calc
      (∑ i, f i z * G l i z) = ∑ i, h i z * D.generator l i z := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [G]
        rw [he i z hz.2]
        field_simp [hun i z hz.2]
      _ = 0 := D.relation l z hz.1
  · intro q hq g hg
    let uq (i : ι) := planeGermAt (u i) q (hu i q hq.2)
    let hqg (i : ι) := planeGermAt (h i) q (D.analytic i q hq.1)
    have hfe (i : ι) : planeGermAt (f i) q (hfU i q hq) = uq i * hqg i := by
      exact (planeGermAt_congr (hfU i q hq)
        ((hu i q hq.2).mul (D.analytic i q hq.1))
        (by filter_upwards [hV.mem_nhds hq.2] with z hz; exact he i z hz)).trans
          (planeGermAt_mul _ _ _ _ _)
    have hrel : (∑ i, hqg i * (uq i * g i)) = 0 := by
      calc
        _ = ∑ i, (uq i * hqg i) * g i := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = 0 := by simpa only [hfe] using hg
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun AnalyticPlaneGerm).mp
      (D.generates q hq.1 (fun i => uq i * g i) hrel)
    have hcancel (l : Fin D.count) (i : ι) :
        uq i * planeGermAt (G l i) q (hG l i q hq) =
          planeGermAt (D.generator l i) q (D.generator_analytic l i q hq.1) := by
      rw [← planeGermAt_mul]
      apply planeGermAt_congr
      filter_upwards [hU.mem_nhds hq] with z hz
      dsimp [G]
      exact mul_div_cancel₀ _ (hun i z hz.2)
    have heq : g = ∑ l, c l • (fun i => planeGermAt (G l i) q (hG l i q hq)) := by
      funext i
      have hn : uq i ≠ 0 := by
        intro hz
        have hv := congrArg AnalyticPlaneGerm.value hz
        exact hun i q hq.2 (by simpa only [uq, planeGermAt_value, map_zero] using hv)
      apply mul_left_cancel₀ hn
      have hh := (congrFun hc i).symm
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hh ⊢
      rw [hh, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [← hcancel l i]
      ring
    let K := Submodule.span AnalyticPlaneGerm
      (range (fun l i => planeGermAt (G l i) q (hG l i q hq)))
    rw [heq]
    exact K.sum_mem (fun l _ => K.smul_mem _ (Submodule.subset_span (mem_range_self l)))

theorem PlaneRelationGenerators.of_linear {f : ι → ℂ × ℂ → ℂ}
    (L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ)) {p : ℂ × ℂ}
    (D : PlaneRelationGenerators (fun i z => f i (L z)) p) :
    Nonempty (PlaneRelationGenerators f (L p)) := by
  let U := L.symm ⁻¹' D.domain
  have hU : IsOpen U := D.isOpen.preimage L.symm.continuous
  have hpU : L p ∈ U := by simpa only [U, mem_preimage, L.symm_apply_apply] using D.point_mem
  have hfU (i : ι) : AnalyticOnNhd ℂ (f i) U := by
    intro z hz
    have ha := (D.analytic i (L.symm z) hz).comp_of_eq (L.symm.analyticAt z) rfl
    simpa only [Function.comp_def, L.apply_symm_apply] using ha
  let G (l : Fin D.count) (i : ι) (z : ℂ × ℂ) := D.generator l i (L.symm z)
  have hG (l : Fin D.count) (i : ι) : AnalyticOnNhd ℂ (G l i) U :=
    fun z hz => (D.generator_analytic l i (L.symm z) hz).comp_of_eq (L.symm.analyticAt z) rfl
  refine ⟨{ domain := U, isOpen := hU, point_mem := hpU, analytic := hfU,
            count := D.count, generator := G, generator_analytic := hG,
            relation := ?_, generates := ?_ }⟩
  · intro l z hz
    simpa only [L.apply_symm_apply] using D.relation l (L.symm z) hz
  · intro q hq g hg
    let e := AnalyticPlaneGerm.linearEquiv L
    let r := L.symm q
    have hfe (i : ι) : planeGermAt (fun z => f i (L z)) r (D.analytic i r hq) =
        e (planeGermAt (f i) q (hfU i q hq)) := by
      simpa only [r, L.apply_symm_apply] using
        planeGermAt_comp_linear L (f i) (L.symm q) (by simpa using hfU i q hq)
    have hrel : (∑ i, planeGermAt (fun z => f i (L z)) r (D.analytic i r hq) * e (g i)) = 0 := by
      rw [show (∑ i, planeGermAt (fun z => f i (L z)) r (D.analytic i r hq) * e (g i)) =
        e (∑ i, planeGermAt (f i) q (hfU i q hq) * g i) by simp only [map_sum, map_mul, hfe],
        hg, map_zero]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun AnalyticPlaneGerm).mp
      (D.generates r hq (fun i => e (g i)) hrel)
    have hGe (l : Fin D.count) (i : ι) : planeGermAt (G l i) q (hG l i q hq) =
        e.symm (planeGermAt (D.generator l i) r (D.generator_analytic l i r hq)) :=
      planeGermAt_comp_linear L.symm (D.generator l i) q (D.generator_analytic l i r hq)
    have heq : g = ∑ l, e.symm (c l) • (fun i => planeGermAt (G l i) q (hG l i q hq)) := by
      funext i
      have hh := congrArg e.symm ((congrFun hc i).symm)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
        e.symm_apply_apply, ← hGe] at hh
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hh
    let K := Submodule.span AnalyticPlaneGerm
      (range (fun l i => planeGermAt (G l i) q (hG l i q hq)))
    rw [heq]
    exact K.sum_mem (fun l _ => K.smul_mem _ (Submodule.subset_span (mem_range_self l)))

end
end Ueda.Oka

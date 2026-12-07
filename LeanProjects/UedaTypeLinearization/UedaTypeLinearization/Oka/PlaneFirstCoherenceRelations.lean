module
public import UedaTypeLinearization.Oka.PlaneRelationsAtOrigin

/-! Oka's first coherence theorem in its local relation form, on complex
two-dimensional coordinate domains. Every finite tuple has one finite
analytic family generating the relation module at all nearby points.
The categorical `AnalyticSheaf.Coherent` bridge is a separate assertion. -/
@[expose] public section
open Set Filter
open scoped Topology BigOperators Classical
namespace Ueda.Oka
noncomputable section
open Extension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {ι : Type} [Fintype ι]

theorem planeGermAt_comp_add (b : ℂ × ℂ) (f : ℂ × ℂ → ℂ) (p : ℂ × ℂ)
    (hf : AnalyticAt ℂ f (p + b)) :
    planeGermAt (fun z => f (z + b)) p
      (hf.comp_of_eq (analyticAt_id.add analyticAt_const) rfl) = planeGermAt f (p + b) hf := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall (fun z => by simp only [add_assoc])

theorem PlaneRelationGenerators.of_translation {f : ι → ℂ × ℂ → ℂ}
    (b : ℂ × ℂ) {p : ℂ × ℂ} (D : PlaneRelationGenerators (fun i z => f i (z + b)) p) :
    Nonempty (PlaneRelationGenerators f (p + b)) := by
  let U := (fun z => z + -b) ⁻¹' D.domain
  have hU : IsOpen U := D.isOpen.preimage (continuous_id.add continuous_const)
  have hpU : p + b ∈ U := by simpa only [U, mem_preimage, add_neg_cancel_right] using D.point_mem
  have hfU (i : ι) : AnalyticOnNhd ℂ (f i) U := by
    intro z hz
    have hh := (D.analytic i (z + -b) hz).comp_of_eq (analyticAt_id.add analyticAt_const) rfl
    simpa only [Function.comp_def, Pi.add_apply, id_eq, neg_add_cancel_right] using hh
  let G (l : Fin D.count) (i : ι) (z : ℂ × ℂ) := D.generator l i (z + -b)
  have hG (l : Fin D.count) (i : ι) : AnalyticOnNhd ℂ (G l i) U :=
    fun z hz => (D.generator_analytic l i (z + -b) hz).comp_of_eq
      (analyticAt_id.add analyticAt_const) rfl
  refine ⟨{ domain := U, isOpen := hU, point_mem := hpU, analytic := hfU,
            count := D.count, generator := G, generator_analytic := hG,
            relation := ?_, generates := ?_ }⟩
  · intro l z hz
    simpa only [neg_add_cancel_right] using D.relation l (z + -b) hz
  · intro q hq g hg
    let r := q + -b
    have hfe (i : ι) : planeGermAt (fun z => f i (z + b)) r (D.analytic i r hq) =
        planeGermAt (f i) q (hfU i q hq) := by
      simpa only [r, neg_add_cancel_right] using
        planeGermAt_comp_add b (f i) (q + -b) (by simpa only [neg_add_cancel_right] using hfU i q hq)
    have hrel : (∑ i, planeGermAt (fun z => f i (z + b)) r (D.analytic i r hq) * g i) = 0 := by
      simpa only [hfe] using hg
    have hGe (l : Fin D.count) (i : ι) : planeGermAt (G l i) q (hG l i q hq) =
        planeGermAt (D.generator l i) r (D.generator_analytic l i r hq) :=
      planeGermAt_comp_add (-b) (D.generator l i) q (D.generator_analytic l i r hq)
    simpa only [hGe] using D.generates r hq g hrel

theorem exists_planeRelationGenerators (f : ι → ℂ × ℂ → ℂ) (p : ℂ × ℂ)
    (hf : ∀ i, AnalyticAt ℂ (f i) p) : Nonempty (PlaneRelationGenerators f p) := by
  have ha (i : ι) : AnalyticAt ℂ (fun z => f i (z + p)) 0 :=
    (hf i).comp_of_eq (analyticAt_id.add analyticAt_const) (zero_add p)
  obtain ⟨D⟩ := exists_planeRelationGenerators_zero_center (fun i z => f i (z + p)) ha
  simpa only [zero_add] using D.of_translation p

end
end Ueda.Oka

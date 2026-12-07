module
public import UedaTypeLinearization.Oka.PlaneFirstCoherenceRelations

/-! Local relation generators give equalities of actual analytic functions
after shrinking; coefficients are not merely formal or stalkwise symbols. -/
@[expose] public section
open Set Filter
open scoped Topology BigOperators Classical
namespace Ueda.Oka
noncomputable section
open Extension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem planeGermAt_eq_iff {f g : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) :
    planeGermAt f p hf = planeGermAt g p hg ↔ f =ᶠ[𝓝 p] g := by
  refine ⟨?_, fun h => planeGermAt_congr hf hg h⟩
  intro h
  have he : (fun z => f (z + p)) =ᶠ[𝓝 (0 : ℂ × ℂ)] (fun z => g (z + p)) :=
    Germ.coe_eq.mp (congrArg Subtype.val h)
  have ht : Tendsto (fun z : ℂ × ℂ => z - p) (𝓝 p) (𝓝 0) := by
    simpa only [ContinuousAt, sub_self] using
      (show ContinuousAt (fun z : ℂ × ℂ => z - p) p from continuousAt_id.sub continuousAt_const)
  change ∀ᶠ z in 𝓝 p, f z = g z
  filter_upwards [ht.eventually he] with z hz
  simpa only [sub_add_cancel] using hz

theorem exists_planeGermAt_representative (a : AnalyticPlaneGerm) (p : ℂ × ℂ) :
    ∃ (f : ℂ × ℂ → ℂ) (hf : AnalyticAt ℂ f p), planeGermAt f p hf = a := by
  let f := fun z : ℂ × ℂ => a.representative (z - p)
  have hf : AnalyticAt ℂ f p := a.representative_analytic.comp_of_eq
    (analyticAt_id.sub analyticAt_const) (sub_self p)
  refine ⟨f, hf, ?_⟩
  apply Subtype.ext
  change ((fun z => a.representative (z + p - p)) : Germ (𝓝 (0 : ℂ × ℂ)) ℂ) = a.val
  simpa only [add_sub_cancel_right] using a.representative_germ

theorem PlaneRelationGenerators.local_combination {ι : Type} [Fintype ι]
    {f : ι → ℂ × ℂ → ℂ} {p : ℂ × ℂ} (D : PlaneRelationGenerators f p)
    (q : ℂ × ℂ) (hq : q ∈ D.domain) (g : ι → ℂ × ℂ → ℂ)
    (hg : ∀ i, AnalyticAt ℂ (g i) q)
    (hrel : ∀ᶠ z in 𝓝 q, ∑ i, f i z * g i z = 0) :
    ∃ (c : Fin D.count → ℂ × ℂ → ℂ),
      (∀ l, AnalyticAt ℂ (c l) q) ∧
      ∀ᶠ z in 𝓝 q, ∀ i, g i z = ∑ l, c l z * D.generator l i z := by
  have ha : AnalyticAt ℂ (fun z => ∑ i, f i z * g i z) q := by
    convert Finset.analyticAt_sum Finset.univ (fun i _ => (D.analytic i q hq).mul (hg i)) using 1
    funext z; simp only [Finset.sum_apply, Pi.mul_apply]
  have he : (∑ i, planeGermAt (f i) q (D.analytic i q hq) * planeGermAt (g i) q (hg i)) = 0 := by
    have hh := planeGermAt_congr ha analyticAt_const hrel
    rw [planeGermAt_sum (fun i z => f i z * g i z) q
      (fun i => (D.analytic i q hq).mul (hg i)) ha] at hh
    exact hh
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun AnalyticPlaneGerm).mp
    (D.generates q hq (fun i => planeGermAt (g i) q (hg i)) he)
  choose c hc hce using fun l => exists_planeGermAt_representative (d l) q
  refine ⟨c, hc, Filter.eventually_all.mpr (fun i => ?_)⟩
  have hs : AnalyticAt ℂ (fun z => ∑ l, c l z * D.generator l i z) q := by
    convert Finset.analyticAt_sum Finset.univ
      (fun l _ => (hc l).mul (D.generator_analytic l i q hq)) using 1
    funext z; simp only [Finset.sum_apply, Pi.mul_apply]
  apply (planeGermAt_eq_iff (hg i) hs).mp
  rw [planeGermAt_sum (fun l z => c l z * D.generator l i z) q
    (fun l => (hc l).mul (D.generator_analytic l i q hq)) hs]
  change planeGermAt (g i) q (hg i) =
    ∑ l, planeGermAt (c l) q (hc l) * planeGermAt (D.generator l i) q (D.generator_analytic l i q hq)
  simp only [hce]
  have hi := congrFun hd i
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi.symm

end
end Ueda.Oka

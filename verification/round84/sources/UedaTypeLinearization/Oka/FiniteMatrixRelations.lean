module
public import UedaTypeLinearization.Oka.OneVariableMatrixRelations

/-! Reindexing the one-variable finite-matrix theorem by arbitrary finite
sets. This includes the pairs (function index, polynomial coefficient). -/
@[expose] public section
open Set Filter
open scoped Topology BigOperators
namespace Ueda.Oka
noncomputable section
open Extension
set_option backward.isDefEq.respectTransparency false

structure FiniteMatrixGenerators {ρ ι : Type} [Fintype ρ] [Fintype ι]
    (A : ρ → ι → ℂ → ℂ) (p : ℂ) where
  domain : Set ℂ
  isOpen : IsOpen domain
  point_mem : p ∈ domain
  analytic : ∀ r i, AnalyticOnNhd ℂ (A r i) domain
  count : ℕ
  generator : ι → Fin count → ℂ → ℂ
  generator_analytic : ∀ i l, AnalyticOnNhd ℂ (generator i l) domain
  relation : ∀ r l x, x ∈ domain → (∑ i, A r i x * generator i l x) = 0
  generates : ∀ q (hq : q ∈ domain) (g : ι → AnalyticCoefficientGerm),
    (∀ r, (∑ i, coefficientGermAt (A r i) q (analytic r i q hq) * g i) = 0) →
    ∃ c : Fin count → AnalyticCoefficientGerm,
      ∀ i, g i = ∑ l, coefficientGermAt (generator i l) q (generator_analytic i l q hq) * c l

theorem exists_finiteMatrixGenerators_zero_center {ρ ι : Type} [Fintype ρ] [Fintype ι]
    (A : ρ → ι → ℂ → ℂ) (hA : ∀ r i, AnalyticAt ℂ (A r i) 0) :
    Nonempty (FiniteMatrixGenerators A 0) := by
  classical
  let er := Fintype.equivFin ρ
  let ei := Fintype.equivFin ι
  let B (r : Fin (Fintype.card ρ)) (i : Fin (Fintype.card ι)) := A (er.symm r) (ei.symm i)
  obtain ⟨D⟩ := exists_oneVariableMatrixGenerators_zero_center _ _ B (fun r i => hA _ _)
  have ha (r : ρ) (i : ι) : AnalyticOnNhd ℂ (A r i) D.domain := by
    simpa only [B, er.symm_apply_apply, ei.symm_apply_apply] using D.analytic (er r) (ei i)
  refine ⟨{ domain := D.domain, isOpen := D.isOpen, point_mem := D.point_mem,
            analytic := ha, count := D.count, generator := fun i l => D.generator (ei i) l,
            generator_analytic := fun i l => D.generator_analytic (ei i) l,
            relation := ?_, generates := ?_ }⟩
  · intro r l x hx
    have he := D.relation (er r) l x hx
    rw [← ei.sum_comp] at he
    simpa only [B, er.symm_apply_apply, ei.symm_apply_apply] using he
  · intro q hq g hg
    have hB (r : Fin (Fintype.card ρ)) :
        (∑ i, coefficientGermAt (B r i) q (D.analytic r i q hq) * g (ei.symm i)) = 0 := by
      rw [← ei.sum_comp]
      simpa only [B, ei.symm_apply_apply] using hg (er.symm r)
    obtain ⟨c, hc⟩ := D.generates q hq (fun i => g (ei.symm i)) hB
    refine ⟨c, fun i => ?_⟩
    simpa only [ei.symm_apply_apply] using hc (ei i)

end
end Ueda.Oka

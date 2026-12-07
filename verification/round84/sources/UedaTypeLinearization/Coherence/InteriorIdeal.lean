module
public import UedaTypeLinearization.Coherence.CenteredIdealEquation

/-! The full vanishing ideal is zero on an interior neighbourhood. -/
@[expose] public section
open Set Filter
open scoped Topology Manifold ContDiff
namespace Ueda.Oka
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]

theorem centerStalkIdeal_eq_bot_of_mem_nhds (C : Set X) (p : X) (hC : C ∈ 𝓝 p) :
    centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C p = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro a ha
  change a = 0
  obtain ⟨f, hf, _⟩ := a.property
  have hv := (mem_centerStalkIdeal_representative 𝓘(ℂ, ℂ × ℂ) C p a f hf).mp ha
  have hv' : ∀ᶠ q in 𝓝 p, q ∈ C → f q = 0 := by
    simpa only [nhdsWithin, eventually_inf_principal] using hv
  apply Subtype.ext
  rw [← hf]
  apply Germ.coe_eq.mpr
  rw [nhdsSet_singleton]
  filter_upwards [hv', hC] with q hq hqC
  exact hq hqC

theorem CenteredCurveEquation.uniform_of_center_zero
    {C : Set X} {p : X} (D : CenteredCurveEquation C p) (hpC : p ∈ C)
    (hz : Main.scalarPointGerm D.domain D.isOpen D.func D.holomorphic p D.point_mem = 0) :
    Nonempty (Conormal.DefiningEquationAt (E := ℂ × ℂ) C ⟨p, hpC⟩) := by
  have he : ∀ᶠ q in 𝓝 p, D.func q = 0 := by
    change D.func =ᶠ[𝓝 p] fun _ => 0
    simpa only [nhdsSet_singleton] using Germ.coe_eq.mp (congrArg Subtype.val hz)
  obtain ⟨V, hVsub, hV, hpV⟩ := mem_nhds_iff.mp he
  let U := D.domain ∩ V
  have hU : IsOpen U := D.isOpen.inter hV
  have hUC : U ⊆ C := fun q hq => (D.zero_iff q hq.1).mp (hVsub hq.2)
  have hhol := D.holomorphic.mono (show U ⊆ D.domain from inter_subset_left)
  refine ⟨{
    domain := U
    isOpen := hU
    point_mem := ⟨D.point_mem, hpV⟩
    func := D.func
    holomorphic := hhol
    zero_iff := fun q hq => D.zero_iff q hq.1
    generates := ?_ }⟩
  intro q hq
  rw [centerStalkIdeal_eq_bot_of_mem_nhds C q (Filter.mem_of_superset (hU.mem_nhds hq.2) hUC)]
  have hfq : Main.scalarPointGerm U hU D.func hhol q hq.2 = 0 := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    rw [nhdsSet_singleton]
    filter_upwards [hU.mem_nhds hq.2] with r hr
    exact hVsub hr.2
  rw [hfq]
  simp

end
end Ueda.Oka

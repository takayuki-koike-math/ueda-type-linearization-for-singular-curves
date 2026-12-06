module
public import Mathlib.Geometry.Manifold.Complex
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Tactic

/-! Maximum-modulus rigidity for local holomorphic functions whose norms
glue on a compact Riemann surface. All assertions in this file are proved. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ∞ Y]

theorem eventually_eq_of_holomorphic_local_max {f : Y → ℂ} {x : Y}
    (hf : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y)
    (hmax : IsLocalMax (norm ∘ f) x) : ∀ᶠ y in 𝓝 x, f y = f x := by
  have h₁ := Complex.norm_eventually_eq_of_mdifferentiableAt_of_isLocalMax hf hmax
  have h₂ := Complex.norm_eventually_eq_of_mdifferentiableAt_of_isLocalMax
    (hf.mono (fun y hy => hy.add mdifferentiableAt_const)) hmax.norm_add_self
  filter_upwards [h₁, h₂] with y hy₁ hy₂
  change ‖f y + f x‖ = ‖f x + f x‖ at hy₂
  exact eq_of_norm_eq_of_norm_add_eq hy₁ (by
    simpa only [SameRay.rfl.norm_add, hy₁] using hy₂)

theorem locally_norm_holomorphic_isLocallyConstant [CompactSpace Y]
    (F : Y → ℝ)
    (hlocal : ∀ x : Y, ∃ f : Y → ℂ,
      (∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) ∧
      F =ᶠ[𝓝 x] norm ∘ f) : IsLocallyConstant F := by
  have : LocallyConnectedSpace Y := ChartedSpace.locallyConnectedSpace ℂ Y
  have hcont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨f, hf, heq⟩ := hlocal x
    exact hf.self_of_nhds.continuousAt.norm.congr_of_eventuallyEq heq
  apply IsLocallyConstant.of_constant_on_preconnected_clopens
  intro U hpc hclo a ha b hb
  obtain ⟨c, hcU, hmax⟩ := hclo.isClosed.isCompact.exists_isMaxOn ⟨a, ha⟩ hcont.continuousOn
  let V := U ∩ {y | F y = F c}
  have hVo : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨f, hf, heq⟩ := hlocal x
    have hm : IsLocalMax (norm ∘ f) x := by
      filter_upwards [hclo.isOpen.mem_nhds hx.1, heq] with y hy hye
      change (norm ∘ f) y ≤ (norm ∘ f) x
      rw [← hye, ← heq.self_of_nhds]
      exact (hmax hy).out.trans_eq hx.2.symm
    have hn := Complex.norm_eventually_eq_of_mdifferentiableAt_of_isLocalMax hf hm
    filter_upwards [hclo.isOpen.mem_nhds hx.1, heq, hn] with y hy hye hne
    exact ⟨hy, hye.trans (hne.trans (heq.self_of_nhds.symm.trans hx.2))⟩
  let W := U ∩ {y | F y = F c}ᶜ
  have hWo : IsOpen W := hclo.isOpen.inter (isClosed_eq hcont continuous_const).isOpen_compl
  have hd : Disjoint V W := disjoint_compl_right.mono inter_subset_right inter_subset_right
  have hsub : U ⊆ V ∪ W := fun y hy => (eq_or_ne (F y) (F c)).imp (.intro hy) (.intro hy)
  have hall := hpc.subset_left_of_subset_union hVo hWo hd hsub
    (show (U ∩ V).Nonempty from ⟨c, hcU, hcU, rfl⟩)
  exact (hall hb).2.trans (hall ha).2.symm

theorem compact_holomorphic_norm_cover_rigidity [CompactSpace Y]
    {J : Type} (V : J → Set Y) (hV : ∀ j, IsOpen (V j))
    (hcover : ∀ y, ∃ j, y ∈ V j) (f : J → Y → ℂ)
    (hf : ∀ j, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (f j) (V j))
    (hnorm : ∀ j k y, y ∈ V j → y ∈ V k → ‖f j y‖ = ‖f k y‖) :
    ∀ j y, y ∈ V j → ∀ᶠ z in 𝓝 y, f j z = f j y := by
  classical
  choose index hi using hcover
  let F : Y → ℝ := fun y => ‖f (index y) y‖
  have heq (j : J) (y : Y) (hy : y ∈ V j) : F =ᶠ[𝓝 y] norm ∘ f j := by
    filter_upwards [(hV j).mem_nhds hy] with z hz
    exact hnorm (index z) j z (hi z) hz
  have hdiff (j : J) (y : Y) (hy : y ∈ V j) :
      ∀ᶠ z in 𝓝 y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f j) z := by
    filter_upwards [(hV j).mem_nhds hy] with z hz
    exact (hf j).mdifferentiableAt ((hV j).mem_nhds hz)
  have hF := locally_norm_holomorphic_isLocallyConstant F (fun y =>
    ⟨f (index y), hdiff _ _ (hi y), heq _ _ (hi y)⟩)
  intro j y hy
  apply eventually_eq_of_holomorphic_local_max (hdiff j y hy)
  filter_upwards [heq j y hy, hF.eventually_eq y] with z hze hzF
  change (norm ∘ f j) z ≤ (norm ∘ f j) y
  rw [← hze, hzF, (heq j y hy).self_of_nhds]

end
end Ueda

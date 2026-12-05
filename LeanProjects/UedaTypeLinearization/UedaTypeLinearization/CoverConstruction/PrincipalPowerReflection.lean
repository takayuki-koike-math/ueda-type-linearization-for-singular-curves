module

public import UedaTypeLinearization.FramedCoefficientAssembly

/-! Stalkwise powers of a globally principal reduced ideal reflect to
section powers on every open subchart. Local division and uniqueness
prove the statement directly; no Stein or Cartan premise is used. -/

@[expose] public section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

theorem glue_unique_holomorphic_factors
    (Z W : Set X) (hthin : interior Z = ∅) (hW : IsOpen W)
    (g f : X → ℂ) (q : ℕ)
    (hne : ∀ x ∈ W, x ∉ Z → g x ≠ 0)
    (hloc : ∀ p ∈ W, ∃ (U : Set X) (a : X → ℂ), IsOpen U ∧ p ∈ U ∧ U ⊆ W ∧
      ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ a U ∧ EqOn f (fun x => g x ^ q * a x) U) :
    ∃ a : X → ℂ, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ a W ∧
      EqOn f (fun x => g x ^ q * a x) W := by
  classical
  choose U a hU hpU hUW ha he using (fun p : W => hloc p p.property)
  have hcompat (p r : W) : EqOn (a p) (a r) (U p ∩ U r) := by
    apply Main.continuousOn_mul_cancel_off_empty_interior Z (U p ∩ U r) hthin
      ((hU p).inter (hU r)) (a p) (a r) (fun x => g x ^ q)
      ((ha p).continuousOn.mono inter_subset_left)
      ((ha r).continuousOn.mono inter_subset_right)
      (fun x hx hz => pow_ne_zero q (hne x (hUW p hx.1) hz))
    intro x hx
    simpa only [mul_comm] using (he p hx.1).symm.trans (he r hx.2)
  let b : X → ℂ := fun x => if hx : x ∈ W then a ⟨x, hx⟩ x else 0
  have hba (p : W) : EqOn b (a p) (U p) := by
    intro x hx
    have hxW := hUW p hx
    dsimp only [b]
    rw [dif_pos hxW]
    exact hcompat ⟨x, hxW⟩ p ⟨hpU ⟨x, hxW⟩, hx⟩
  refine ⟨b, ?_, ?_⟩
  · intro x hx
    have heq : b =ᶠ[𝓝 x] a ⟨x, hx⟩ := by
      filter_upwards [(hU ⟨x, hx⟩).mem_nhds (hpU ⟨x, hx⟩)] with y hy
      exact hba ⟨x, hx⟩ hy
    exact (((ha ⟨x, hx⟩).contMDiffAt ((hU ⟨x, hx⟩).mem_nhds (hpU ⟨x, hx⟩))).congr_of_eventuallyEq
      heq).contMDiffWithinAt
  · intro x hx
    change f x = g x ^ q * b x
    rw [hba ⟨x, hx⟩ (hpU ⟨x, hx⟩)]
    exact he ⟨x, hx⟩ (hpU ⟨x, hx⟩)

theorem principal_section_power_reflection
    (Z W : Set X) (hthin : interior Z = ∅) (hW : IsOpen W)
    (g : X → ℂ) (hg : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ g W)
    (hzero : ∀ x ∈ W, g x = 0 ↔ x ∈ Z)
    (hgen : ∀ x (hx : x ∈ Z ∩ W),
      Ideal.span {Main.scalarPointGerm W hW g hg x hx.2} = centerStalkIdeal 𝓘(ℂ, E) Z x)
    (q : ℕ) (f : HolomorphicAlong 𝓘(ℂ, E) W)
    (hmem : ∀ x (hx : x ∈ Z ∩ W), sectionPointRestriction 𝓘(ℂ, E) W x hx.2 f ∈
      centerStalkIdeal 𝓘(ℂ, E) Z x ^ q) :
    f ∈ sectionCenterIdeal 𝓘(ℂ, E) Z W ^ q := by
  obtain ⟨f₀, hf₀, hhol⟩ := f.property
  have hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f₀ W := fun x hx =>
    (mem_of_mem_nhds (hhol.filter_mono (nhds_le_nhdsSet hx))).contMDiffWithinAt
  have hne : ∀ x ∈ W, x ∉ Z → g x ≠ 0 := fun x hx hz h => hz ((hzero x hx).mp h)
  have hloc : ∀ p ∈ W, ∃ (U : Set X) (a : X → ℂ), IsOpen U ∧ p ∈ U ∧ U ⊆ W ∧
      ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ a U ∧ EqOn f₀ (fun x => g x ^ q * a x) U := by
    intro p hp
    by_cases hpZ : p ∈ Z
    · apply exists_local_factor_of_center_power Z W hW g f₀ hg hf p hp (hgen p ⟨hpZ, hp⟩) q
      have he : Main.scalarPointGerm W hW f₀ hf p hp = sectionPointRestriction 𝓘(ℂ, E) W p hp f := by
        apply Subtype.ext
        change _ = restrictFunctionGerm _ f.val
        rw [← hf₀]
        rfl
      rw [he]
      exact hmem p ⟨hpZ, hp⟩
    · let U := W ∩ g ⁻¹' ({0}ᶜ)
      have hU : IsOpen U := hg.continuousOn.isOpen_inter_preimage hW isClosed_singleton.isOpen_compl
      refine ⟨U, fun x => f₀ x / g x ^ q, hU, ⟨hp, hne p hp hpZ⟩,
        inter_subset_left, ?_, ?_⟩
      · exact (hf.mono inter_subset_left).div₀ ((hg.mono inter_subset_left).pow q)
          (fun x hx => pow_ne_zero q hx.2)
      · intro x hx
        exact (mul_div_cancel₀ (f₀ x) (pow_ne_zero q hx.2)).symm
  obtain ⟨a, ha, he⟩ := glue_unique_holomorphic_factors Z W hthin hW g f₀ q hne hloc
  have hWnhds : W ∈ 𝓝ˢ W := mem_nhdsSet_iff_forall.mpr (fun x hx => hW.mem_nhds hx)
  let gs := HolomorphicAlong.ofFun 𝓘(ℂ, E) g (by
    filter_upwards [hWnhds] with x hx
    exact hg.contMDiffAt (hW.mem_nhds hx))
  let as := HolomorphicAlong.ofFun 𝓘(ℂ, E) a (by
    filter_upwards [hWnhds] with x hx
    exact ha.contMDiffAt (hW.mem_nhds hx))
  have hgs : gs ∈ sectionCenterIdeal 𝓘(ℂ, E) Z W := by
    rw [mem_sectionCenterIdeal]
    intro x hx
    exact (hzero x hx.2).mpr hx.1
  have heq : f = gs ^ q * as := by
    apply holomorphic_open_section_ext 𝓘(ℂ, E) W hW
    intro x hx
    rw [holomorphicValue_representative 𝓘(ℂ, E) f f₀ hf₀ x hx, map_mul, map_pow]
    exact he hx
  rw [heq]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hgs q)

namespace Geometry.FramedMixedCover
variable {Λ J K : Type} [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  {C : Set X} {p : J → X} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
  {frames : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (V a) (hV a))}
  {A : Conormal.FramedAuxiliaryCover C p V hV frames K} (G : FramedMixedCover A)

theorem subordinateSteinPower {L : Type} (W : L → Set X) (hW : ∀ a, IsOpen (W a))
    (ρ : L → G.Index) (hWV : ∀ a, W a ⊆ G.domain (ρ a)) :
    SteinSectionPowerReflection (I := 𝓘(ℂ, ℂ × ℂ)) (Z := C) W hW := by
  intro a q f hf
  apply principal_section_power_reflection C (W a) G.center_has_empty_interior (hW a)
    (G.func (ρ a)) ((G.holomorphic (ρ a)).mono (hWV a))
    (fun x hx => G.zero_iff (ρ a) x (hWV a hx)) ?_ q f
    (fun x hx => hf ⟨⟨x, hx.1⟩, hx.2⟩)
  intro x hx
  rw [Main.scalarPointGerm_restrict (G.domain (ρ a)) (W a) (G.isOpen (ρ a))
    (hW a) (hWV a)]
  exact G.generates (ρ a) x ⟨hx.1, hWV a hx.2⟩

end Geometry.FramedMixedCover
end
end Ueda

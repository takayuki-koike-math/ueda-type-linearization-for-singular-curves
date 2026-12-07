module
public import UedaTypeLinearization.Coherence.SurfaceStalkDichotomy
public import UedaTypeLinearization.Oka.CurveSetEquation

@[expose] public section
open Set Filter
open scoped Topology Manifold ContDiff
namespace Ueda.Oka
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]

def LocalAnalyticPresentation (C : Set X) (p : X) : Prop :=
  ∃ (V : Set X) (hV : IsOpen V), p ∈ V ∧
    ∃ (n : ℕ) (f : Fin n → X → ℂ),
      (∀ i, ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ (f i) V) ∧
      ∀ q ∈ V, q ∈ C ↔ ∀ i, f i q = 0

theorem exists_centeredEquation_of_principal (C : Set X) (p : X)
    (hlocal : LocalAnalyticPresentation C p)
    (hprincipal : (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C p).IsPrincipal) : Nonempty (CenteredCurveEquation C p) := by
  classical
  obtain ⟨V, hV, hpV, n, f, hf, hzeros⟩ := hlocal
  obtain ⟨a, ha⟩ := hprincipal
  obtain ⟨g, hg, hhol⟩ := a.property
  have haI : a ∈ centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C p := by
    rw [ha]; exact Ideal.subset_span (mem_singleton a)
  have hz := (mem_centerStalkIdeal_representative 𝓘(ℂ, ℂ × ℂ) C p a g hg).mp haI
  have hz' : ∀ᶠ q in 𝓝 p, q ∈ C → g q = 0 := by
    simpa only [nhdsWithin, eventually_inf_principal] using hz
  have hh : ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ g q := by
    simpa only [nhdsSet_singleton] using hhol
  have hVe : ∀ᶠ q in 𝓝 p, q ∈ V := hV.mem_nhds hpV
  obtain ⟨G, hGsub, hG, hpG⟩ := mem_nhds_iff.mp (hVe.and (hh.and hz'))
  have hGV : G ⊆ V := fun q hq => (hGsub hq).1
  have hgG : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ g G :=
    fun q hq => (hGsub hq).2.1.contMDiffWithinAt
  have hgzero : ∀ q ∈ C ∩ G, g q = 0 := fun q hq => (hGsub hq.2).2.2 hq.1
  have hga : Main.scalarPointGerm G hG g hgG p hpG = a := Subtype.ext hg
  have hgen : Ideal.span {Main.scalarPointGerm G hG g hgG p hpG} =
      centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C p := by rw [hga, ha]
  have hex (i : Fin n) : ∃ (W : Set X) (b : X → ℂ), IsOpen W ∧ p ∈ W ∧ W ⊆ G ∧
      ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ b W ∧ EqOn (f i) (fun x => g x * b x) W := by
    have hmem := scalarPointGerm_mem_center_of_vanishing_anywhere C G hG (f i)
      ((hf i).mono hGV) (fun q hq => (hzeros q (hGV hq.2)).mp hq.1 i) p hpG
    simpa only [pow_one] using exists_local_factor_of_center_power
      C G hG g (f i) hgG ((hf i).mono hGV) p hpG hgen 1
        (by simpa only [pow_one] using hmem)
  choose W b hW hpW hWG hb hfactor using hex
  let U := G ∩ ⋂ i, W i
  have hU : IsOpen U := hG.inter (isOpen_iInter_of_finite hW)
  have hpU : p ∈ U := ⟨hpG, mem_iInter.mpr hpW⟩
  have hUG : U ⊆ G := inter_subset_left
  have hUW (i : Fin n) : U ⊆ W i := fun q hq => mem_iInter.mp hq.2 i
  refine ⟨{ domain := U, isOpen := hU, point_mem := hpU, func := g
            holomorphic := hgG.mono hUG, zero_iff := ?_, center_generates := ?_ }⟩
  · intro q hq
    constructor
    · intro hgq
      apply (hzeros q (hGV (hUG hq))).mpr
      intro i
      simpa only [hgq, zero_mul] using hfactor i (hUW i hq)
    · intro hqC
      exact hgzero q ⟨hqC, hUG hq⟩
  · rw [Main.scalarPointGerm_restrict G U hG hU hUG g hgG p hpU]
    exact hgen

end
end Ueda.Oka

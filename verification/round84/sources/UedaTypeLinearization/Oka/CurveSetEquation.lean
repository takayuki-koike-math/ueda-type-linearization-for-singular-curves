module
public import UedaTypeLinearization.Analyticity.UnconditionalLocalAlgebra

/-! A local set equation for a reduced analytic curve, obtained from
factoriality and its given finite analytic zero-set presentation. No coherence
theorem is used. Generation of the full ideal is asserted at the centre only;
propagation to every nearby stalk is proved separately. -/
@[expose] public section
open Set Filter
open scoped Topology Manifold ContDiff
namespace Ueda.Oka
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]

theorem curve_stalk_principal (C : Set X) (hC : Geometry.ReducedAnalyticCurve C)
    (p : X) (hp : p ∈ C) :
    (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C p).IsPrincipal := by
  let R := HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({p} : Set X)
  let e := analyticPlaneSurfaceEquiv Background.planeHolomorphicAnalytic_proved p
  letI : NoZeroDivisors R := by
    refine { eq_zero_or_eq_zero_of_mul_eq_zero := ?_ }
    intro a b hab
    have h : e.symm a * e.symm b = 0 := by rw [← map_mul, hab, map_zero]
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (e.symm.injective (by simpa only [map_zero] using h))
    · exact Or.inr (e.symm.injective (by simpa only [map_zero] using h))
  letI : IsDomain R := NoZeroDivisors.to_isDomain R
  letI : IsRegularLocalRing R := surfacePoint_regularLocal
    Background.planeWeierstrassPreparation_unconditional
    Background.planeHolomorphicAnalytic_proved p
  letI : UniqueFactorizationMonoid R := Background.surfacePoint_uniqueFactorization_unconditional X p
  exact radical_curve_ideal_isPrincipal
    (Background.surfacePointKrullDimensionTwo_unconditional X p)
    (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C p) (centerStalkIdeal_isRadical C p)
    (hC.dimension_one p hp)

structure CenteredCurveEquation (C : Set X) (p : X) where
  domain : Set X
  isOpen : IsOpen domain
  point_mem : p ∈ domain
  func : X → ℂ
  holomorphic : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ func domain
  zero_iff : ∀ q ∈ domain, func q = 0 ↔ q ∈ C
  center_generates : Ideal.span {Main.scalarPointGerm domain isOpen func holomorphic p point_mem} =
    centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C p

theorem exists_centeredCurveEquation (C : Set X) (hC : Geometry.ReducedAnalyticCurve C)
    (p : X) (hp : p ∈ C) : Nonempty (CenteredCurveEquation C p) := by
  classical
  obtain ⟨V, hV, hpV, n, f, hf, hzeros⟩ := hC.locally_analytic p hp
  obtain ⟨a, ha⟩ := curve_stalk_principal C hC p hp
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

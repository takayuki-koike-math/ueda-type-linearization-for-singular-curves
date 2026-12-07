module
public import UedaTypeLinearization.Background.RadicalCurveIdealPrincipal
public import UedaTypeLinearization.CoverConstruction.ConormalLocalAgreement

/-! The local finite-generation consequence of Oka II is kept explicit.
Finite simultaneous shrinking, the passage from a principal stalk to one
generator on a neighborhood, and the original C06 interface are proved. -/
@[expose] public section
open Set Filter
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]

def LocallyAnalyticSubset (C : Set X) : Prop :=
  ∀ p ∈ C, ∃ (V : Set X) (hV : IsOpen V), p ∈ V ∧
    ∃ (n : ℕ) (f : Fin n → X → ℂ),
      (∀ i, ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ (f i) V) ∧
      ∀ q ∈ V, q ∈ C ↔ ∀ i, f i q = 0

namespace Background
/-- Oka II, used through its local finite-generation consequence for the full
vanishing ideal. This is explicitly a consequence of coherence, not a claim
that the complete definition of a coherent analytic module is encoded here.
No principal generator, dimension-one condition, or Ueda datum occurs. -/
def OkaSecondIdealFiniteGeneration (X : Type) [TopologicalSpace X]
    [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] : Prop :=
  ∀ C : Set X, IsClosed C → LocallyAnalyticSubset C → ∀ p ∈ C,
    ∃ (V : Set X) (hV : IsOpen V), p ∈ V ∧
      ∃ (n : ℕ) (f : Fin n → X → ℂ)
        (hf : ∀ i, ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ (f i) V),
        ∀ q (hq : q ∈ V),
          Ideal.span (Set.range (fun i => Main.scalarPointGerm V hV (f i) (hf i) q hq)) =
            centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C q
end Background

theorem centerStalkIdeal_eq_top_of_not_mem (C : Set X) (hC : IsClosed C)
    (q : X) (hq : q ∉ C) : centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C q = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  apply (mem_centerStalkIdeal_representative 𝓘(ℂ, ℂ × ℂ) C q 1 (fun _ => 1) rfl).mpr
  filter_upwards [nhdsWithin_le_nhds (hC.isOpen_compl.mem_nhds hq), self_mem_nhdsWithin]
    with z hz hn
  exact (hz hn).elim

theorem scalarPointGerm_mem_center_of_vanishing_anywhere
    (C V : Set X) (hV : IsOpen V) (g : X → ℂ)
    (hg : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ g V)
    (hzero : ∀ q ∈ C ∩ V, g q = 0) (p : X) (hp : p ∈ V) :
    Main.scalarPointGerm V hV g hg p hp ∈ centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C p := by
  apply (mem_centerStalkIdeal_representative 𝓘(ℂ, ℂ × ℂ) C p _ g rfl).mpr
  filter_upwards [nhdsWithin_le_nhds (hV.mem_nhds hp), self_mem_nhdsWithin] with q hqV hqC
  exact hzero q ⟨hqC, hqV⟩

theorem definingEquationAt_of_finite_generators
    (C : Set X) (hC : IsClosed C) (p : C)
    (V : Set X) (hV : IsOpen V) (hp : (p : X) ∈ V)
    (n : ℕ) (f : Fin n → X → ℂ)
    (hf : ∀ i, ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ (f i) V)
    (hfg : ∀ q (hq : q ∈ V),
      Ideal.span (Set.range (fun i => Main.scalarPointGerm V hV (f i) (hf i) q hq)) =
        centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C q)
    (hprincipal : (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C (p : X)).IsPrincipal) :
    Nonempty (Conormal.DefiningEquationAt (E := ℂ × ℂ) C p) := by
  classical
  obtain ⟨a, ha⟩ := hprincipal
  obtain ⟨g, hg, hhol⟩ := a.property
  have haI : a ∈ centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C (p : X) := by
    rw [ha]; exact Ideal.subset_span (mem_singleton a)
  have hz := (mem_centerStalkIdeal_representative 𝓘(ℂ, ℂ × ℂ) C (p : X) a g hg).mp haI
  have hz' : ∀ᶠ q in 𝓝 (p : X), q ∈ C → g q = 0 := by
    simpa only [nhdsWithin, eventually_inf_principal] using hz
  have hh : ∀ᶠ q in 𝓝 (p : X), ContMDiffAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ g q := by
    simpa only [nhdsSet_singleton] using hhol
  have hVe : ∀ᶠ q in 𝓝 (p : X), q ∈ V := hV.mem_nhds hp
  obtain ⟨G, hGsub, hG, hpG⟩ := mem_nhds_iff.mp (hVe.and (hh.and hz'))
  have hGV : G ⊆ V := fun q hq => (hGsub hq).1
  have hgG : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ g G :=
    fun q hq => (hGsub hq).2.1.contMDiffWithinAt
  have hgzero : ∀ q ∈ C ∩ G, g q = 0 := fun q hq => (hGsub hq.2).2.2 hq.1
  have hga : Main.scalarPointGerm G hG g hgG (p : X) hpG = a := Subtype.ext hg
  have hgen : Ideal.span {Main.scalarPointGerm G hG g hgG (p : X) hpG} =
      centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C (p : X) := by rw [hga, ha]
  have hex (i : Fin n) : ∃ (W : Set X) (b : X → ℂ), IsOpen W ∧ (p : X) ∈ W ∧ W ⊆ G ∧
      ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ b W ∧ EqOn (f i) (fun x => g x * b x) W := by
    have hmem : Main.scalarPointGerm G hG (f i) ((hf i).mono hGV) (p : X) hpG ∈
        centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C (p : X) := by
      rw [← hfg (p : X) hp]
      exact Ideal.subset_span (mem_range_self i)
    simpa only [pow_one] using exists_local_factor_of_center_power
      C G hG g (f i) hgG ((hf i).mono hGV) (p : X) hpG hgen 1
        (by simpa only [pow_one] using hmem)
  choose W b hW hpW hWG hb hfactor using hex
  let U := G ∩ ⋂ i, W i
  have hU : IsOpen U := hG.inter (isOpen_iInter_of_finite hW)
  have hpU : (p : X) ∈ U := ⟨hpG, mem_iInter.mpr hpW⟩
  have hUG : U ⊆ G := inter_subset_left
  have hUW (i : Fin n) : U ⊆ W i := fun q hq => mem_iInter.mp hq.2 i
  have hgU := hgG.mono hUG
  have hgenU (q : X) (hq : q ∈ U) :
      Ideal.span {Main.scalarPointGerm U hU g hgU q hq} = centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C q := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro s ⟨rfl⟩
      exact scalarPointGerm_mem_center_of_vanishing_anywhere C U hU g hgU
        (fun x hx => hgzero x ⟨hx.1, hUG hx.2⟩) q hq
    · rw [← hfg q (hGV (hUG hq))]
      apply Ideal.span_le.mpr
      rintro s ⟨i, rfl⟩
      apply Ideal.mem_span_singleton.mpr
      refine ⟨Main.scalarPointGerm (W i) (hW i) (b i) (hb i) q (hUW i hq), ?_⟩
      apply Subtype.ext
      apply Germ.coe_eq.mpr
      change ∀ᶠ x in 𝓝ˢ ({q} : Set X), f i x = g x * b i x
      rw [nhdsSet_singleton]
      filter_upwards [(hW i).mem_nhds (hUW i hq)] with x hx
      exact hfactor i hx
  refine ⟨{
    domain := U
    isOpen := hU
    point_mem := hpU
    func := g
    holomorphic := hgU
    zero_iff := ?_
    generates := fun q hq => hgenU q hq.2 }⟩
  intro q hq
  constructor
  · intro hzero
    by_contra hn
    have htop := (hgenU q hq).trans (centerStalkIdeal_eq_top_of_not_mem C hC q hn)
    have hu : IsUnit (Main.scalarPointGerm U hU g hgU q hq) := Ideal.span_singleton_eq_top.mp htop
    have hnzero := (hu.map (holomorphicValue 𝓘(ℂ, ℂ × ℂ) q (mem_singleton q))).ne_zero
    exact hnzero hzero
  · intro hqC; exact hgzero q ⟨hqC, hUG hq⟩

theorem Background.reducedCurveLocalEquations_of_regular_factorial_oka
    (hPrep : Background.PlaneWeierstrassPreparation)
    (hAnalytic : Background.PlaneHolomorphicAnalytic)
    (hFactorial : Background.RegularLocalFactoriality)
    (hOka : Background.OkaSecondIdealFiniteGeneration X) : Background.ReducedCurveLocalEquations X := by
  intro C hC p
  obtain ⟨V, hV, hp, n, f, hf, hfg⟩ := hOka C hC.isClosed hC.locally_analytic p p.property
  apply definingEquationAt_of_finite_generators C hC.isClosed p V hV hp n f hf hfg
  let R := HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X)
  let e := analyticPlaneSurfaceEquiv hAnalytic (p : X)
  letI : NoZeroDivisors R := by
    refine { eq_zero_or_eq_zero_of_mul_eq_zero := ?_ }
    intro a b hab
    have h : e.symm a * e.symm b = 0 := by rw [← map_mul, hab, map_zero]
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (e.symm.injective (by simpa only [map_zero] using h))
    · exact Or.inr (e.symm.injective (by simpa only [map_zero] using h))
  letI : IsDomain R := NoZeroDivisors.to_isDomain R
  letI : IsRegularLocalRing R := surfacePoint_regularLocal hPrep hAnalytic (p : X)
  letI : UniqueFactorizationMonoid R := hFactorial R
  exact radical_curve_ideal_isPrincipal
    (Background.surfacePointKrullDimensionTwo_proved hPrep hAnalytic (p : X))
    (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C (p : X)) (centerStalkIdeal_isRadical C (p : X))
    (hC.dimension_one (p : X) p.property)

end
end Ueda

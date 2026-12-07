module
public import UedaTypeLinearization.Coherence.IdealUniformGeneration

/-! Actual ideal sheaves with local full defining equations are of finite type. -/
@[expose] public section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff
namespace Ueda.AnalyticSheaf
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]
variable (D : Opens X) (Z : Set D)

theorem exists_uniformIdealSection_of_equation (p : D) (hp : p ∈ Z)
    (G : Conormal.DefiningEquationAt (E := ℂ × ℂ) (ambientSubset D Z) ⟨p, ⟨p, hp, rfl⟩⟩) :
    ∃ (U : Opens D), p ∈ U ∧ ∃ s : IdealSection (E := ℂ × ℂ) D Z U,
      ∀ q : U, Ideal.span {sectionGerm D U q (idealInclusion D Z U s)} =
        centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) (ambientSubset D Z) (q.val : X) := by
  let U := centerOpen (D : Set X) G.domain G.isOpen
  have hf : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ G.func (ambientOpen D U) := by
    apply G.holomorphic.mono
    rintro x ⟨q, hq, rfl⟩
    exact hq
  let a := sectionOfFunction D U G.func hf
  have ha : toSubset D Z U a = 0 := by
    apply (restriction_eq_zero_iff D Z U a).mpr
    intro q hqZ
    exact (G.zero_iff q.val q.property).mpr ⟨q.val, hqZ, rfl⟩
  obtain ⟨s, hs⟩ := exists_idealSection D Z U a ha
  refine ⟨U, G.point_mem, s, ?_⟩
  intro q
  have he : sectionGerm D U q (idealInclusion D Z U s) =
      Main.scalarPointGerm G.domain G.isOpen G.func G.holomorphic (q.val : X) q.property := by
    rw [hs]
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    change ∀ᶠ x in 𝓝ˢ ({(q.val : X)} : Set X), functionOfSection D U a x = G.func x
    rw [nhdsSet_singleton]
    filter_upwards [(ambientOpen D U).isOpen.mem_nhds ⟨q.val, q.property, rfl⟩] with x hx
    obtain ⟨r, hr, rfl⟩ := hx
    rw [functionOfSection_at D U a ⟨r, hr⟩]
    rfl
  rw [he]
  exact G.generates_all_points _ q.property

theorem ideal_isFiniteType_of_local_equations (hZ : IsClosed Z)
    (h : ∀ (p : D) (hp : p ∈ Z), Nonempty
      (Conormal.DefiningEquationAt (E := ℂ × ℂ) (ambientSubset D Z) ⟨p, ⟨p, hp, rfl⟩⟩)) :
    (idealSheaf (E := ℂ × ℂ) D Z).IsFiniteType := by
  apply SiteSections.isFiniteType_of_generators
  intro p
  by_cases hp : p ∈ Z
  · obtain ⟨G⟩ := h p hp
    obtain ⟨U, hpU, s, hs⟩ := exists_uniformIdealSection_of_equation D Z p hp G
    exact ⟨U, hpU, idealGeneratingSections D Z U s hs, inferInstance⟩
  · let U : Opens D := ⟨Zᶜ, hZ.isOpen_compl⟩
    have h1 : toSubset (E := ℂ × ℂ) D Z U 1 = 0 := by
      apply (restriction_eq_zero_iff D Z U 1).mpr
      intro q hqZ
      exact (q.property hqZ).elim
    obtain ⟨s, hs⟩ := exists_idealSection D Z U 1 h1
    have hgen (q : U) : Ideal.span {sectionGerm D U q (idealInclusion D Z U s)} =
        centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) (ambientSubset D Z) (q.val : X) := by
      have hm := idealSection_germ_mem D Z U q s
      rw [hs, map_one] at hm ⊢
      apply le_antisymm
      · exact Ideal.span_le.mpr (by rintro _ rfl; exact hm)
      · rw [Ideal.span_singleton_one]
        exact le_top
    exact ⟨U, hp, idealGeneratingSections D Z U s hgen, inferInstance⟩

end
end Ueda.AnalyticSheaf

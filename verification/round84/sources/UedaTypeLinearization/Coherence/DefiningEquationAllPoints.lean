module
public import UedaTypeLinearization.Coherence.UniformPrincipalEquation

@[expose] public section
open Set
open scoped Manifold ContDiff
namespace Ueda.Conormal
noncomputable section
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]
set_option backward.isDefEq.respectTransparency false

theorem DefiningEquationAt.generates_all_points {C : Set X} {p : C}
    (G : DefiningEquationAt (E := ℂ × ℂ) C p) (q : X) (hq : q ∈ G.domain) :
    Ideal.span {Main.scalarPointGerm G.domain G.isOpen G.func G.holomorphic q hq} =
      centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C q := by
  by_cases hqC : q ∈ C
  · exact G.generates q ⟨hqC, hq⟩
  let a := Main.scalarPointGerm G.domain G.isOpen G.func G.holomorphic q hq
  have ha : a ∈ centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C q :=
    scalarPointGerm_mem_center_of_vanishing_anywhere C G.domain G.isOpen G.func G.holomorphic
      (fun r hr => (G.zero_iff r hr.2).mpr hr.1) q hq
  have hu : IsUnit a := isUnit_holomorphicAlong_of_value_ne_zero 𝓘(ℂ, ℂ × ℂ) q a
    (fun h => hqC ((G.zero_iff q hq).mp h))
  have hs : Ideal.span {a} = ⊤ := Ideal.span_singleton_eq_top.mpr hu
  apply le_antisymm
  · exact Ideal.span_le.mpr (by rintro _ rfl; exact ha)
  · rw [show Ideal.span {Main.scalarPointGerm G.domain G.isOpen G.func G.holomorphic q hq} = ⊤ from hs]
    exact le_top

end
end Ueda.Conormal

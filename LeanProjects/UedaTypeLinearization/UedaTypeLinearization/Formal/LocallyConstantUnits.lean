module

public import UedaTypeLinearization.Ordinary.UnitaryRefinements

/-! Locally constant center functions determine actual analytic unit germs,
and hence units of the genuine formal completion, at every order. -/

@[expose] public section
open Set Filter TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option Elab.async false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] (C : Set X)

def circleGerm (p : C) : Circle →* (HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X))ˣ where
  toFun z := Units.map (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X)).toMonoidHom
    (Units.mk0 (z : ℂ) (Circle.coe_ne_zero z))
  map_one' := by apply Units.ext; exact map_one _
  map_mul' z w := by apply Units.ext; exact map_mul _ _ _

def lcGermFamily (U : Opens C) (u : LocallyConstant U Circle) :
    GermUnitFamily (E := ℂ × ℂ) C U where
  value p := circleGerm C p.val (u p)
  locally_represented := by
    intro p
    have ho := u.isLocallyConstant.isOpen_fiber (u p)
    obtain ⟨A, hA, heA⟩ := isOpen_induced_iff.mp ho
    obtain ⟨B, hB, heB⟩ := isOpen_induced_iff.mp hA
    have hpB : (p.val : X) ∈ B := by
      have hp : p ∈ {q : U | u.toFun q = u p} := rfl
      rw [← heA] at hp
      change p.val ∈ A at hp
      rw [← heB] at hp
      exact hp
    refine ⟨B, hB, hpB, fun _ => (u p : ℂ), contMDiffOn_const,
      (fun _ _ => Circle.coe_ne_zero _), ?_⟩
    intro q hq
    have he : u q = u p := by
      have hqA : q.val ∈ A := by rw [← heB]; exact hq
      have hq' : q ∈ (Subtype.val : U → C) ⁻¹' A := hqA
      rw [heA] at hq'
      exact hq'
    change holomorphicConstant _ _ (u q : ℂ) = _
    rw [he]
    rfl

def lcFormalUnit (U : Opens C) : LocallyConstant U Circle →* (SectionRing (E := ℂ × ℂ) C U)ˣ where
  toFun u := toSectionUnit (lcGermFamily C U u).toCompletionUnit
  map_one' := by
    apply Units.ext; apply Subtype.ext; funext n; apply Subtype.ext; funext p
    change Ideal.Quotient.mk _ (holomorphicConstant _ _ (1 : ℂ)) = 1
    rw [map_one, map_one]
  map_mul' u v := by
    apply Units.ext; apply Subtype.ext; funext n; apply Subtype.ext; funext p
    change Ideal.Quotient.mk _ (holomorphicConstant _ _ ((u p : ℂ) * (v p : ℂ))) = _
    rw [map_mul, map_mul]
    rfl

theorem lcFormalUnit_jet (U : Opens C) (u : LocallyConstant U Circle) (n : ℕ) (p : U) :
    unitJetAt (E := ℂ × ℂ) (lcFormalUnit C U u) n p =
      Ideal.Quotient.mk _ (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(p.val : X)} : Set X) (u p : ℂ)) := rfl

theorem lcFormalUnit_restrict {U V : Opens C} (i : U ⟶ V) (u : LocallyConstant V Circle) :
    Units.map (sectionRingRestriction (E := ℂ × ℂ) C i).toMonoidHom (lcFormalUnit C V u) =
      lcFormalUnit C U (u.comap ⟨fun p => ⟨p.val, i.le p.property⟩,
        continuous_subtypeVal.subtype_mk _⟩) := by
  apply Units.ext; apply Subtype.ext; funext n; apply Subtype.ext; funext p
  rfl

end
end Ueda.Formal

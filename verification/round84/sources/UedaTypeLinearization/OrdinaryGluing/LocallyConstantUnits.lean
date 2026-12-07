module
public import UedaTypeLinearization.OrdinaryGluing.PicardTensorClasses
public import UedaTypeLinearization.Formal.LocallyConstantUnits

/-! Locally constant unitary functions give units of the actual O_C.
No comparison with the formal Picard group is used. -/

@[expose] public section
open Set Filter TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.OrdinaryGluing
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1600000
set_option Elab.async false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] (C : Set X)

def germScalar {U : Opens C} (F : Formal.GermUnitFamily (E := ℂ × ℂ) C U) : SectionRing C U :=
  ⟨fun p => Ideal.Quotient.mk _ (F.value p : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p.val : X)} : Set X)), by
    intro p
    obtain ⟨B, hB, hpB, a, ha, _hne, hrep⟩ := F.locally_represented p
    let V := U ⊓ Conormal.centerOpen C B hB
    let A : Conormal.ScalarRepresentative (E := ℂ × ℂ) C V := {
      domain := B, isOpen := hB, contains q := q.property.2,
      func := a, holomorphic := ha }
    refine ⟨V, ⟨p.property, hpB⟩, homOfLE inf_le_left, A, ?_⟩
    funext q
    exact congrArg (Ideal.Quotient.mk _) (hrep ⟨q.val, q.property.1⟩ q.property.2).symm⟩

def germScalarUnit {U : Opens C} (F : Formal.GermUnitFamily (E := ℂ × ℂ) C U) :
    (SectionRing C U)ˣ where
  val := germScalar C F
  inv := germScalar C F.inverse
  val_inv := by
    apply Subtype.ext; funext p
    change Ideal.Quotient.mk _ (F.value p : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p.val : X)} : Set X)) *
      Ideal.Quotient.mk _ (↑((F.value p)⁻¹) : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p.val : X)} : Set X)) = 1
    rw [← map_mul, Units.mul_inv, map_one]
  inv_val := by
    apply Subtype.ext; funext p
    change Ideal.Quotient.mk _ (↑((F.value p)⁻¹) : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p.val : X)} : Set X)) *
      Ideal.Quotient.mk _ (F.value p : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p.val : X)} : Set X)) = 1
    rw [← map_mul, Units.inv_mul, map_one]

def lcUnit (U : Opens C) : LocallyConstant U Circle →* (SectionRing C U)ˣ where
  toFun u := germScalarUnit C (Formal.lcGermFamily C U u)
  map_one' := by
    apply Units.ext; apply Subtype.ext; funext p
    change Ideal.Quotient.mk _ (holomorphicConstant _ _ (1 : ℂ)) = 1
    rw [map_one, map_one]
  map_mul' u v := by
    apply Units.ext; apply Subtype.ext; funext p
    change Ideal.Quotient.mk _ (holomorphicConstant _ _ ((u p : ℂ) * (v p : ℂ))) = _
    rw [map_mul, map_mul]
    rfl

theorem lcUnit_value (U : Opens C) (u : LocallyConstant U Circle) (p : U) :
    unitAt (lcUnit C U u) p =
      Ideal.Quotient.mk _ (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(p.val : X)} : Set X) (u p : ℂ)) := rfl

theorem lcUnit_restrict {U V : Opens C} (i : U ⟶ V) (u : LocallyConstant V Circle) :
    Units.map (sectionRingRestriction C i).toMonoidHom (lcUnit C V u) =
      lcUnit C U (u.comap ⟨fun p => ⟨p.val, i.le p.property⟩,
        continuous_subtypeVal.subtype_mk _⟩) := by
  apply Units.ext; apply Subtype.ext; funext p
  rfl

end
end Ueda.OrdinaryGluing

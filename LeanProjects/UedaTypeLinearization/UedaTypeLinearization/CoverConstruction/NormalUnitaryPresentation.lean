module

public import UedaTypeLinearization.CoverConstruction.NormalLocalDuality

/-! Unitary conormal presentations induce unitary presentations of the actual dual sheaf. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option Elab.async false

namespace Flat.Cocycle
variable {Z J : Type} [TopologicalSpace Z] {V : J → Set Z}

theorem complex_inv (t : Flat.Cocycle V) (a b : J) (p : Z) :
    t⁻¹.toComplex V a b p = (t.toComplex V a b p)⁻¹ := by
  classical
  unfold toComplex
  split_ifs with h
  · exact Circle.coe_inv (t.val a b ⟨p, h⟩)
  · exact (inv_one).symm

theorem complex_reverse (t : Flat.Cocycle V) (a b : J) (p : Z)
    (ha : p ∈ V a) (hb : p ∈ V b) :
    t.toComplex V b a p = (t.toComplex V a b p)⁻¹ := by
  have h : t.val b a ⟨p, hb, ha⟩ = (t.val a b ⟨p, ha, hb⟩)⁻¹ := by
    apply mul_left_cancel (a := t.val a b ⟨p, ha, hb⟩)
    exact (t.law V a b a p ha hb ha).trans
      ((t.diagonal V a p ha).trans (mul_inv_cancel _).symm)
  exact (t.toComplex_on V b a p hb ha).trans
    ((congrArg ((↑) : Circle → ℂ) h).trans
      ((Circle.coe_inv _).trans (congrArg Inv.inv (t.toComplex_on V a b p ha hb)).symm))

end Flat.Cocycle

namespace Conormal
variable {X Λ : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  {C : Set X} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
  {M : SheafOfModules.{0} (scalarRingSheaf (E := ℂ × ℂ) C)}

namespace UnitarySheafPresentation
variable (F : UnitarySheafPresentation C V hV M) (e : M ≅ moduleSheaf (E := ℂ × ℂ) C)
  (D : ∀ p : C, PrincipalEquationAt (E := ℂ × ℂ) C p)

theorem dualGenerator_change (a b : Λ) (p : C) (ha : (p : X) ∈ V a) (hb : (p : X) ∈ V b) :
    ((F.conormalBasis e).dualGenerator D a (centerOpen C (V a) (hV a)) le_rfl).val ⟨p, ha⟩ =
      (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C (p : X))
        (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X)
          ((F.transition.toComplex _ a b p)⁻¹))) •
      ((F.conormalBasis e).dualGenerator D b (centerOpen C (V b) (hV b)) le_rfl).val ⟨p, hb⟩ := by
  apply dual_frame_transition _ _ _ _ _ ((F.centerFraming e D).frame a b p ha hb)
  have hn : F.transition.toComplex _ a b p ≠ 0 := by
    intro hz
    have hu := F.transition.toComplex_unit _ a b p
    rw [hz, norm_zero] at hu
    exact zero_ne_one hu
  dsimp only [centerFraming]
  rw [← map_mul, ← map_mul, inv_mul_cancel₀ hn, map_one, map_one]

/-- The induced presentation lives on the actual dual sheaf; its transition is inverse. -/
def normalPresentation : UnitarySheafPresentation C V hV (normalModuleSheaf (E := ℂ × ℂ) C) where
  covers := F.covers
  basis := (F.conormalBasis e).normalBasis D
  transition := F.transition⁻¹
  change a b := by
    obtain ⟨c, hc, _⟩ := F.change b a
    let Wa := centerOpen C (V a) (hV a)
    let Wb := centerOpen C (V b) (hV b)
    let i : Wa ⊓ Wb ⟶ Wb ⊓ Wa := homOfLE (le_of_eq (inf_comm Wa Wb))
    let d := scalarRestriction C i c
    refine ⟨d, ?_, ?_⟩
    · intro p
      exact (hc ⟨p.val, p.property.2, p.property.1⟩).trans
        (congrArg (fun z => Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C (p.val : X))
          (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(p.val : X)} : Set X) z))
          ((F.transition.complex_reverse a b p.val p.property.1 p.property.2).trans
            (F.transition.complex_inv a b p.val).symm))
    · change normalRestriction C (homOfLE (show Wa ⊓ Wb ≤ Wa from inf_le_left))
          (((F.conormalBasis e).normalBasis D).equiv a Wa le_rfl 1) =
        d • normalRestriction C (homOfLE (show Wa ⊓ Wb ≤ Wb from inf_le_right))
          (((F.conormalBasis e).normalBasis D).equiv b Wb le_rfl 1)
      rw [(F.conormalBasis e).normalBasis_generator D a,
        (F.conormalBasis e).normalBasis_generator D b]
      apply Subtype.ext
      funext p
      have hd : d.val p = Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C (p.val : X))
          (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(p.val : X)} : Set X)
            ((F.transition.toComplex _ a b p.val)⁻¹)) :=
        (hc ⟨p.val, p.property.2, p.property.1⟩).trans
          (congrArg (fun z => Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C (p.val : X))
            (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(p.val : X)} : Set X) z))
            (F.transition.complex_reverse a b p.val p.property.1 p.property.2))
      exact (F.dualGenerator_change e D a b p.val p.property.1 p.property.2).trans
        (congrArg (· • ((F.conormalBasis e).dualGenerator D b Wb le_rfl).val
          ⟨p.val, p.property.2⟩) hd.symm)

theorem normalPresentation_flat_class :
    Flat.classOf _ (F.normalPresentation e D).transition = F.normalClass := rfl

theorem normalPresentation_torsion (m : ℕ) :
    Flat.classOf _ (F.normalPresentation e D).transition ^ m = 1 ↔ F.normalClass ^ m = 1 :=
  Iff.rfl

include F e D in
theorem normal_class_unitary :
    IsUnitaryFlatClass C (ordinaryClassOf C (normalModuleSheaf (E := ℂ × ℂ) C)) :=
  ⟨Λ, V, hV, normalModuleSheaf C, ⟨F.normalPresentation e D⟩, rfl⟩

end UnitarySheafPresentation
end Conormal
end
end Ueda

module

public import UedaTypeLinearization.Ordinary.CartierRestriction

/-! The ideal transition used for the restricted Cartier presentation is
the reduction of the actual ambient unit f_r/f_s, not a numerical ratio. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Conormal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option Elab.async false
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {C : Set X} (D : ∀ p : C, DefiningEquationAt (E := E) C p)

def equationGerm (r : C) (p : C) (hp : p ∈ equationCover D r) :
    HolomorphicAlong 𝓘(ℂ, E) ({(p : X)} : Set X) :=
  Main.scalarPointGerm (D r).domain (D r).isOpen (D r).func (D r).holomorphic p hp

theorem exists_equationRatio (r s p : C) (hr : p ∈ equationCover D r) (hs : p ∈ equationCover D s) :
    ∃ u : (HolomorphicAlong 𝓘(ℂ, E) ({(p : X)} : Set X))ˣ,
      equationGerm D r p hr = u.val * equationGerm D s p hs := by
  apply Main.exists_unit_mul_of_span_singleton_eq
  exact ((D r).generates p ⟨p.property, hr⟩).trans ((D s).generates p ⟨p.property, hs⟩).symm

def equationRatio (r s p : C) (hr : p ∈ equationCover D r) (hs : p ∈ equationCover D s) :
    (HolomorphicAlong 𝓘(ℂ, E) ({(p : X)} : Set X))ˣ :=
  Classical.choose (exists_equationRatio D r s p hr hs)

theorem equationRatio_spec (r s p : C) (hr : p ∈ equationCover D r) (hs : p ∈ equationCover D s) :
    equationGerm D r p hr = (equationRatio D r s p hr hs).val * equationGerm D s p hs :=
  Classical.choose_spec (exists_equationRatio D r s p hr hs)

theorem equationRatio_conormal (r s p : C) (hr : p ∈ equationCover D r) (hs : p ∈ equationCover D s) :
    (D r).representative.value ⟨p, hr⟩ =
      (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, E) C (p : X))
        (equationRatio D r s p hr hs).val) • (D s).representative.value ⟨p, hs⟩ := by
  let I := centerStalkIdeal 𝓘(ℂ, E) C (p : X)
  let a : I := ⟨equationGerm D r p hr,
    scalarPointGerm_mem_center_of_vanishing C (D r).domain (D r).isOpen (D r).func
      (D r).holomorphic (D r).vanishes p ⟨p.property, hr⟩⟩
  let b : I := ⟨equationGerm D s p hs,
    scalarPointGerm_mem_center_of_vanishing C (D s).domain (D s).isOpen (D s).func
      (D s).holomorphic (D s).vanishes p ⟨p.property, hs⟩⟩
  change I.toCotangent a = (equationRatio D r s p hr hs).val • I.toCotangent b
  rw [← LinearMap.map_smul]
  exact congrArg I.toCotangent (Subtype.ext (equationRatio_spec D r s p hr hs))

variable (hthin : interior C = ∅)

theorem equationBasis_generator (r : C) :
    (equationNaturalBasis D hthin).generator r = (D r).representative.toSection :=
  framesNaturalBasis_generator (fun p => (D p).frame hthin) (fun p => (D p).toPrincipal) r

theorem equationChange_reduces_actual_ratio (r s : C)
    (p : (equationCover D r ⊓ equationCover D s : Opens C)) :
    (((equationNaturalBasis D hthin).changeUnit r s _ inf_le_left inf_le_right).val).val p =
      Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, E) C (p.val : X))
        (equationRatio D r s p.val p.property.1 p.property.2).val := by
  let B := equationNaturalBasis D hthin
  let O := equationCover D r ⊓ equationCover D s
  let a := B.changeUnit r s O inf_le_left inf_le_right
  have he := congrArg (fun v : Section (E := E) C O => v.val p)
    (Formal.frameChange_one (A := ScalarSection (E := E) C O)
      (B.equiv r O inf_le_left) (B.equiv s O inf_le_right))
  have he' : a.val.val p • (B.generator s).val ⟨p.val, p.property.2⟩ =
      (B.generator r).val ⟨p.val, p.property.1⟩ :=
    (B.equiv_value s O inf_le_right a.val p).symm.trans
      (he.trans ((B.equiv_value r O inf_le_left 1 p).trans (one_smul _ _)))
  apply (B.pointEquiv (fun q => (D q).toPrincipal) s ⟨p.val, p.property.2⟩).injective
  change a.val.val p • (B.generator s).val ⟨p.val, p.property.2⟩ =
    (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, E) C (p.val : X))
      (equationRatio D r s p.val p.property.1 p.property.2).val) •
        (B.generator s).val ⟨p.val, p.property.2⟩
  rw [he']
  change (B.generator r).val ⟨p.val, p.property.1⟩ = _
  dsimp only [B]
  rw [equationBasis_generator, equationBasis_generator]
  exact equationRatio_conormal D r s p.val p.property.1 p.property.2

/-- The normal transition is the reduction of (f_r/f_s)^(-1),
which is precisely the transition of the meromorphic frames 1/f_r. -/
theorem cartierChange_reduces_reciprocal (r s : C)
    (p : (equationCover D r ⊓ equationCover D s : Opens C)) :
    (((equationNaturalBasis D hthin).changeUnit r s _ inf_le_left inf_le_right)⁻¹.val).val p =
      Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, E) C (p.val : X))
        ((equationRatio D r s p.val p.property.1 p.property.2)⁻¹.val) := by
  let a := (equationNaturalBasis D hthin).changeUnit r s _ inf_le_left inf_le_right
  let u := equationRatio D r s p.val p.property.1 p.property.2
  let q := Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, E) C (p.val : X))
  have ha : a.val.val p = q u.val := equationChange_reduces_actual_ratio D hthin r s p
  have hi : a.inv.val p * a.val.val p = 1 :=
    congrArg (fun b : ScalarSection (E := E) C _ => b.val p) a.inv_val
  calc
    a.inv.val p = a.inv.val p * (q u.val * q u.inv) := by rw [← map_mul, u.val_inv, map_one, mul_one]
    _ = q u.inv := by rw [← ha, ← mul_assoc, hi, one_mul]

end
end Ueda.Conormal

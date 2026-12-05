module

public import UedaTypeLinearization.Formal.GaugeInverse

/-! The Cartier and flat normal sheaves themselves, with their actual formal transitions. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

theorem quotient_equation_scalar {A : Type*} [CommRing A] (b bi a x y : A) (hb : b * bi = 1) :
    x = (a * bi) * y ↔ b * x = y * a := by
  constructor
  · intro h
    calc
      b * x = (b * bi) * (y * a) := by rw [h]; ring
      _ = y * a := by rw [hb, one_mul]
  · intro h
    calc
      x = (bi * b) * x := by rw [mul_comm bi b, hb, one_mul]
      _ = (a * bi) * y := by rw [mul_assoc, h]; ring

theorem units_inverse_cocycle_map {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (x y z : Aˣ) (h : x * y = z) :
    f (x⁻¹).val * f (y⁻¹).val = f (z⁻¹).val := by
  have hi : x⁻¹ * y⁻¹ = z⁻¹ := by rw [← mul_inv, h]
  exact (map_mul f (x⁻¹).val (y⁻¹).val).symm.trans (congrArg (fun v : Aˣ => f v.val) hi)

namespace Descent
variable {E X R : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  (C : Set X) (W : R → Opens C)
  (a b : ∀ r s, (SectionRing (E := E) C (W r ⊓ W s))ˣ)
  (u : ∀ r, (SectionRing (E := E) C (W r))ˣ)

theorem quotientEquation_iff_gauge :
    UnitDescentEquation (E := E) C W (fun r s => a r s * (b r s)⁻¹) u ↔ GaugeEquation C W a b u := by
  constructor
  · intro h r s p hr hs n
    exact (quotient_equation_scalar _ _ _ _ _
      (jet_val_inv (E := E) C (b r s) n ⟨p, hr, hs⟩)).mp (h r s p hr hs n)
  · intro h r s p hr hs n
    exact (quotient_equation_scalar _ _ _ _ _
      (jet_val_inv (E := E) C (b r s) n ⟨p, hr, hs⟩)).mpr (h r s p hr hs n)

end Descent

variable {X J R : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  (P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1))

namespace ComparisonAtlas
variable {P} (A : ComparisonAtlas P R)

def cartierTransitions (hthin : interior P.Z = ∅) (r s : R) :
    (SectionRing (E := ℂ × ℂ) P.Z (A.centerOpens r ⊓ A.centerOpens s))ˣ :=
  toSectionUnit (Units.map
    (completionRestriction (E := ℂ × ℂ) P.Z
      (overlapOriginal P A.domain A.isOpen A.source A.subordinate r s)).toMonoidHom
    (cartierTransition P hthin (A.source r) (A.source s)))

def normalTransitions (r s : R) :
    (SectionRing (E := ℂ × ℂ) P.Z (A.centerOpens r ⊓ A.centerOpens s))ˣ :=
  toSectionUnit (Units.map
    (completionRestriction (E := ℂ × ℂ) P.Z
      (overlapOriginal P A.domain A.isOpen A.source A.subordinate r s)).toMonoidHom
    (normalTransition P (A.source r) (A.source s)))

theorem transitions_eq_quotient (hthin : interior P.Z = ∅) (r s : R) :
    A.transitions hthin r s = A.cartierTransitions hthin r s * (A.normalTransitions r s)⁻¹ := by
  apply Units.ext
  apply Subtype.ext
  funext n
  apply Subtype.ext
  funext p
  exact congrArg (fun v : (Completion (E := ℂ × ℂ) P.Z
      (overlapOpen P (A.source r) (A.source s)))ˣ => unitJetAt (E := ℂ × ℂ) v n
    ⟨p.val, A.subordinate r p.property.1, A.subordinate s p.property.2⟩)
    (comparison_eq_cartier_mul_normal_inv P hthin (A.source r) (A.source s))

theorem cartier_cocycle (hthin : interior P.Z = ∅) :
    Descent.CocycleLaw P.Z A.centerOpens (A.cartierTransitions hthin) := by
  intro r s k p hr hs hk n
  let mk := Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) P.Z (p : X) ^ (n + 1))
  exact units_inverse_cocycle_map mk _ _ _
    (generatorRatio_cocycle P hthin (A.source r) (A.source s) (A.source k) p
      (A.subordinate r hr) (A.subordinate s hs) (A.subordinate k hk))

theorem normal_cocycle : Descent.CocycleLaw P.Z A.centerOpens A.normalTransitions := by
  intro r s k p hr hs hk n
  let mk := Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) P.Z (p : X) ^ (n + 1))
  exact units_inverse_cocycle_map mk _ _ _
    (flatUnit_cocycle P (A.source r) (A.source s) (A.source k) p
      (A.subordinate r hr) (A.subordinate s hs) (A.subordinate k hk))

def cartierSheaf (hthin : interior P.Z = ∅) : SheafOfModules (sectionRingSheaf (E := ℂ × ℂ) P.Z) :=
  Descent.moduleSheaf P.Z A.centerOpens (A.cartierTransitions hthin)

def normalSheaf : SheafOfModules (sectionRingSheaf (E := ℂ × ℂ) P.Z) :=
  Descent.moduleSheaf P.Z A.centerOpens A.normalTransitions

def HasCartierNormalIso (hthin : interior P.Z = ∅) : Prop :=
  Nonempty (A.cartierSheaf hthin ≅ A.normalSheaf)

theorem cartierNormalIso_iff_comparisonIso (hthin : interior P.Z = ∅) :
    A.HasCartierNormalIso hthin ↔ A.HasSheafIso hthin := by
  have he : A.transitions hthin = fun r s => A.cartierTransitions hthin r s * (A.normalTransitions r s)⁻¹ :=
    funext (fun r => funext (A.transitions_eq_quotient hthin r))
  have hco : (∃ u, Descent.GaugeEquation P.Z A.centerOpens (A.cartierTransitions hthin) A.normalTransitions u) ↔
      ∃ u, UnitDescentEquation P.Z A.centerOpens (A.transitions hthin) u := by
    rw [he]
    exact exists_congr (fun u =>
      (Descent.quotientEquation_iff_gauge P.Z A.centerOpens (A.cartierTransitions hthin) A.normalTransitions u).symm)
  exact (Descent.sheafIso_iff_gauge P.Z A.centerOpens (A.cartierTransitions hthin) A.normalTransitions
    (A.cartier_cocycle hthin) A.normal_cocycle).trans
      (hco.trans (Descent.sheafIso_iff_cochain P.Z A.centerOpens (A.transitions hthin)
        (A.transitions_cocycle hthin) A.covers_center).symm)

end ComparisonAtlas

def HasFormalCartierNormalIso (hthin : interior P.Z = ∅) : Prop :=
  ∃ R : Type, ∃ A : ComparisonAtlas P R, A.HasCartierNormalIso hthin

theorem cartierNormalIso_iff_sheafTrivialization (hthin : interior P.Z = ∅) :
    HasFormalCartierNormalIso P hthin ↔ HasFormalSheafTrivialization P hthin :=
  exists_congr (fun R => exists_congr (fun A => A.cartierNormalIso_iff_comparisonIso hthin))

theorem cartierNormalIso_iff_cartier (hthin : interior P.Z = ∅) :
    HasFormalCartierNormalIso P hthin ↔ HasFormalCartierTrivialization P hthin :=
  (cartierNormalIso_iff_sheafTrivialization P hthin).trans (sheafTrivialization_iff_cartier P hthin)

theorem cartierNormalIso_iff_infiniteType (hthin : interior P.Z = ∅)
    (hmax : Background.CompactReducedNormRigidity X) (hC : Geometry.ReducedAnalyticCurve P.Z)
    (hadmissible : ∀ W, P.admissible W) (control : Main.SmallDivisorControl P.K P.D) :
    HasFormalCartierNormalIso P hthin ↔ P.InfiniteType :=
  (cartierNormalIso_iff_sheafTrivialization P hthin).trans
    (sheafTrivialization_iff_infiniteType P hthin hmax hC hadmissible control)

theorem cartierNormalIso_iff_finiteFlat (hthin : interior P.Z = ∅)
    (hmax : Background.CompactReducedNormRigidity X) (hC : Geometry.ReducedAnalyticCurve P.Z)
    (hadmissible : ∀ W, P.admissible W) (control : Main.SmallDivisorControl P.K P.D) :
    HasFormalCartierNormalIso P hthin ↔ Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X P.Z :=
  (cartierNormalIso_iff_sheafTrivialization P hthin).trans
    (sheafTrivialization_iff_finiteFlat P hthin hmax hC hadmissible control)

end
end Ueda.Formal

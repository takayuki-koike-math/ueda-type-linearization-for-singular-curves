module

public import UedaTypeLinearization.Formal.DescentIsoUnits

/-! Formal Cartier comparison formulated by actual module-sheaf isomorphisms. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {X J R : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  (P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1))

structure ComparisonAtlas (R : Type) where
  domain : R → Set X
  isOpen : ∀ r, IsOpen (domain r)
  source : R → J
  subordinate : ∀ r, domain r ⊆ P.V (source r)
  covers : P.Z ⊆ ⋃ r, domain r

def ofSectionUnit {D : Set X} {U : Opens D} (u : (SectionRing (E := ℂ × ℂ) D U)ˣ) :
    (Completion (E := ℂ × ℂ) D U)ˣ where
  val := u.val
  inv := u.inv
  val_inv := u.val_inv
  inv_val := u.inv_val

namespace ComparisonAtlas
variable {P} (A : ComparisonAtlas P R)

def centerOpens (r : R) : Opens P.Z := Conormal.centerOpen P.Z (A.domain r) (A.isOpen r)

def transitions (hthin : interior P.Z = ∅) (r s : R) :
    (SectionRing (E := ℂ × ℂ) P.Z (A.centerOpens r ⊓ A.centerOpens s))ˣ :=
  toSectionUnit (comparisonOnRefinement P A.domain A.isOpen hthin A.source A.subordinate r s)

theorem transitions_cocycle (hthin : interior P.Z = ∅) :
    Descent.CocycleLaw P.Z A.centerOpens (A.transitions hthin) := by
  intro r s k p hr hs hk n
  exact comparisonTransition_cocycle P hthin (A.source r) (A.source s) (A.source k) n p
    (A.subordinate r hr) (A.subordinate s hs) (A.subordinate k hk)

theorem covers_center (p : P.Z) : ∃ r, p ∈ A.centerOpens r := by
  obtain ⟨r, hr⟩ := mem_iUnion.mp (A.covers p.property)
  exact ⟨r, hr⟩

def sheaf (hthin : interior P.Z = ∅) : SheafOfModules (sectionRingSheaf (E := ℂ × ℂ) P.Z) :=
  Descent.moduleSheaf P.Z A.centerOpens (A.transitions hthin)

def HasSheafIso (hthin : interior P.Z = ∅) : Prop :=
  Nonempty (SheafOfModules.unit (sectionRingSheaf (E := ℂ × ℂ) P.Z) ≅ A.sheaf hthin)

def trivializationOfIso (hthin : interior P.Z = ∅)
    (e : SheafOfModules.unit (sectionRingSheaf (E := ℂ × ℂ) P.Z) ≅ A.sheaf hthin) :
    BundleTrivialization P hthin R where
  domain := A.domain
  isOpen := A.isOpen
  source := A.source
  subordinate := A.subordinate
  covers := A.covers
  coefficient r := ofSectionUnit
    (Descent.extractedUnits P.Z A.centerOpens (A.transitions hthin) (A.transitions_cocycle hthin) e r)
  equation n r s p :=
    Descent.extractedUnits_equation P.Z A.centerOpens (A.transitions hthin)
      (A.transitions_cocycle hthin) e r s ⟨p.val, p.property.1⟩ p.property.2.1 p.property.2.2 n

end ComparisonAtlas

namespace BundleTrivialization
variable {P} {hthin : interior P.Z = ∅} (H : BundleTrivialization P hthin R)

def comparisonAtlas : ComparisonAtlas P R where
  domain := H.domain
  isOpen := H.isOpen
  source := H.source
  subordinate := H.subordinate
  covers := H.covers

theorem comparisonAtlas_hasSheafIso : H.comparisonAtlas.HasSheafIso hthin :=
  ⟨H.formalSheafIso⟩

end BundleTrivialization

def HasFormalSheafTrivialization (hthin : interior P.Z = ∅) : Prop :=
  ∃ R : Type, ∃ A : ComparisonAtlas P R, A.HasSheafIso hthin

def HasFiniteFormalSheafTrivialization (hthin : interior P.Z = ∅) : Prop :=
  ∃ R : Type, ∃ _ : Fintype R, ∃ A : ComparisonAtlas P R, A.HasSheafIso hthin

theorem sheafTrivialization_iff_cartier (hthin : interior P.Z = ∅) :
    HasFormalSheafTrivialization P hthin ↔ HasFormalCartierTrivialization P hthin := by
  constructor
  · rintro ⟨R, A, ⟨e⟩⟩
    exact ⟨R, ⟨A.trivializationOfIso hthin e⟩⟩
  · rintro ⟨R, ⟨H⟩⟩
    exact ⟨R, H.comparisonAtlas, H.comparisonAtlas_hasSheafIso⟩

theorem finiteSheafTrivialization_iff_finiteCartier (hthin : interior P.Z = ∅) :
    HasFiniteFormalSheafTrivialization P hthin ↔ HasFiniteFormalCartierTrivialization P hthin := by
  constructor
  · rintro ⟨R, hR, A, ⟨e⟩⟩
    exact ⟨R, hR, ⟨A.trivializationOfIso hthin e⟩⟩
  · rintro ⟨R, hR, ⟨H⟩⟩
    exact ⟨R, hR, H.comparisonAtlas, H.comparisonAtlas_hasSheafIso⟩

theorem finiteSheafTrivialization_iff_sheaf (hthin : interior P.Z = ∅) :
    HasFiniteFormalSheafTrivialization P hthin ↔ HasFormalSheafTrivialization P hthin :=
  (finiteSheafTrivialization_iff_finiteCartier P hthin).trans
    ((finiteCartier_iff_cartier P hthin).trans (sheafTrivialization_iff_cartier P hthin).symm)

theorem sheafTrivialization_iff_infiniteType (hthin : interior P.Z = ∅)
    (hmax : Background.CompactReducedNormRigidity X) (hC : Geometry.ReducedAnalyticCurve P.Z)
    (hadmissible : ∀ W, P.admissible W) (control : Main.SmallDivisorControl P.K P.D) :
    HasFormalSheafTrivialization P hthin ↔ P.InfiniteType :=
  (sheafTrivialization_iff_cartier P hthin).trans
    (cartierTrivialization_iff_infiniteType P hthin hmax hC hadmissible control)

theorem sheafTrivialization_iff_finiteFlat (hthin : interior P.Z = ∅)
    (hmax : Background.CompactReducedNormRigidity X) (hC : Geometry.ReducedAnalyticCurve P.Z)
    (hadmissible : ∀ W, P.admissible W) (control : Main.SmallDivisorControl P.K P.D) :
    HasFormalSheafTrivialization P hthin ↔ Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X P.Z :=
  (sheafTrivialization_iff_cartier P hthin).trans
    (cartierTrivialization_iff_finiteFlat P hthin hmax hC hadmissible control)

theorem sheafTrivialization_choice_independent {K : Type} [Fintype K]
    (Q : Main.PreparedCover (ℂ × ℂ) X K (Fin 1)) (hcenter : P.Z = Q.Z)
    (hp : interior P.Z = ∅) (hq : interior Q.Z = ∅)
    (hmax : Background.CompactReducedNormRigidity X) (hC : Geometry.ReducedAnalyticCurve P.Z)
    (hpa : ∀ W, P.admissible W) (hqa : ∀ W, Q.admissible W)
    (cp : Main.SmallDivisorControl P.K P.D) (cq : Main.SmallDivisorControl Q.K Q.D) :
    HasFormalSheafTrivialization P hp ↔ HasFormalSheafTrivialization Q hq :=
  (sheafTrivialization_iff_cartier P hp).trans
    ((cartierTrivialization_choice_independent P Q hcenter hp hq hmax hC hpa hqa cp cq).trans
      (sheafTrivialization_iff_cartier Q hq).symm)

end
end Ueda.Formal

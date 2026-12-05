module

public import UedaTypeLinearization.Formal.SectionCompatibility

/-! Compatible local linear isomorphisms from the canonical formal
Cartier/normal rank-one module atlas to the trivial module atlas.
The maps are genuine linear equivalences over rings of formal sections.
Restriction naturality is supplied by restrictRankOne_naturality. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {X J R : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  (P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1))

/-- Actual completion with a fixed commutative-ring instance. -/
def ModuleRing (C : Set X) (U : Opens C) : Type := Completion (E := ℂ × ℂ) C U

instance moduleRingCommRing (C : Set X) (U : Opens C) : CommRing (ModuleRing C U) := by
  unfold ModuleRing
  infer_instance

def moduleRingEquiv (C : Set X) (U : Opens C) :
    ModuleRing C U ≃+* Completion (E := ℂ × ℂ) C U where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def toModuleUnit {C : Set X} {U : Opens C} (u : (Completion (E := ℂ × ℂ) C U)ˣ) :
    (ModuleRing C U)ˣ where
  val := u.val
  inv := u.inv
  val_inv := u.val_inv
  inv_val := u.inv_val

def ofModuleUnit {C : Set X} {U : Opens C} (u : (ModuleRing C U)ˣ) :
    (Completion (E := ℂ × ℂ) C U)ˣ where
  val := u.val
  inv := u.inv
  val_inv := u.val_inv
  inv_val := u.inv_val

theorem of_toModuleUnit {C : Set X} {U : Opens C} (u : (Completion (E := ℂ × ℂ) C U)ˣ) :
    ofModuleUnit (toModuleUnit u) = u := rfl

theorem to_ofModuleUnit {C : Set X} {U : Opens C} (u : (ModuleRing C U)ˣ) :
    toModuleUnit (ofModuleUnit u) = u := rfl

theorem toModuleUnit_injective {C : Set X} {U : Opens C} :
    Function.Injective (toModuleUnit (C := C) (U := U)) := by
  intro a b h
  exact congrArg ofModuleUnit h

abbrev RankOneAut (A : Type*) [CommRing A] := A ≃ₗ[A] A

def ModuleEquations (hthin : interior P.Z = ∅)
    (domain : R → Set X) (hW : ∀ r, IsOpen (domain r))
    (source : R → J) (subordinate : ∀ r, domain r ⊆ P.V (source r))
    (localMap : ∀ r, RankOneAut (ModuleRing P.Z (Conormal.centerOpen P.Z (domain r) (hW r)))) :
    Prop := ∀ r s,
      unitLinearEquiv (toModuleUnit
        (leftCoefficient P domain hW (fun r => ofModuleUnit (rankOneUnit (localMap r))) r s)) =
      unitLinearEquiv (toModuleUnit
        (comparisonOnRefinement P domain hW hthin source subordinate r s *
          rightCoefficient P domain hW (fun r => ofModuleUnit (rankOneUnit (localMap r))) r s))

theorem moduleEquations_iff_sections (hthin : interior P.Z = ∅)
    (domain : R → Set X) (hW : ∀ r, IsOpen (domain r))
    (source : R → J) (subordinate : ∀ r, domain r ⊆ P.V (source r))
    (localMap : ∀ r, RankOneAut (ModuleRing P.Z (Conormal.centerOpen P.Z (domain r) (hW r)))) :
    ModuleEquations P hthin domain hW source subordinate localMap ↔
      SectionBundleEquations P domain hW hthin source subordinate
        (fun r => ofModuleUnit (rankOneUnit (localMap r))) := by
  constructor
  · intro H r s
    exact toModuleUnit_injective (unitLinearEquiv_injective (H r s))
  · intro H r s
    exact congrArg (fun u => unitLinearEquiv (toModuleUnit u)) (H r s)

structure ModuleTrivialization (hthin : interior P.Z = ∅) (R : Type) where
  domain : R → Set X
  isOpen : ∀ r, IsOpen (domain r)
  source : R → J
  subordinate : ∀ r, domain r ⊆ P.V (source r)
  covers : P.Z ⊆ ⋃ r, domain r
  localMap : ∀ r, RankOneAut (ModuleRing P.Z
    (Conormal.centerOpen P.Z (domain r) (isOpen r)))
  compatible : ModuleEquations P hthin domain isOpen source subordinate localMap

def BundleTrivialization.toModuleTrivialization {P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1)}
    {hthin : interior P.Z = ∅} (H : BundleTrivialization P hthin R) : ModuleTrivialization P hthin R where
  domain := H.domain
  isOpen := H.isOpen
  source := H.source
  subordinate := H.subordinate
  covers := H.covers
  localMap r := unitLinearEquiv (toModuleUnit (H.coefficient r))
  compatible := by
    apply (moduleEquations_iff_sections P hthin H.domain H.isOpen H.source H.subordinate _).mpr
    have hs := (sectionBundleEquations_iff P H.domain H.isOpen hthin H.source H.subordinate H.coefficient).mpr H.equation
    simpa only [rankOneUnit_unitLinearEquiv, of_toModuleUnit] using hs

def ModuleTrivialization.toBundleTrivialization {P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1)}
    {hthin : interior P.Z = ∅} (H : ModuleTrivialization P hthin R) : BundleTrivialization P hthin R where
  domain := H.domain
  isOpen := H.isOpen
  source := H.source
  subordinate := H.subordinate
  covers := H.covers
  coefficient r := ofModuleUnit (rankOneUnit (H.localMap r))
  equation := (sectionBundleEquations_iff P H.domain H.isOpen hthin H.source H.subordinate _).mp
    ((moduleEquations_iff_sections P hthin H.domain H.isOpen H.source H.subordinate H.localMap).mp H.compatible)

def HasFormalModuleTrivialization (hthin : interior P.Z = ∅) : Prop :=
  ∃ R : Type, Nonempty (ModuleTrivialization P hthin R)

def HasFiniteFormalModuleTrivialization (hthin : interior P.Z = ∅) : Prop :=
  ∃ (R : Type) (_ : Fintype R), Nonempty (ModuleTrivialization P hthin R)

theorem moduleTrivialization_iff_cartier (hthin : interior P.Z = ∅) :
    HasFormalModuleTrivialization P hthin ↔ HasFormalCartierTrivialization P hthin := by
  constructor
  · rintro ⟨R, ⟨H⟩⟩
    exact ⟨R, ⟨H.toBundleTrivialization⟩⟩
  · rintro ⟨R, ⟨H⟩⟩
    exact ⟨R, ⟨H.toModuleTrivialization⟩⟩

theorem finiteModuleTrivialization_iff_finiteCartier (hthin : interior P.Z = ∅) :
    HasFiniteFormalModuleTrivialization P hthin ↔ HasFiniteFormalCartierTrivialization P hthin := by
  constructor
  · rintro ⟨R, hR, ⟨H⟩⟩
    exact ⟨R, hR, ⟨H.toBundleTrivialization⟩⟩
  · rintro ⟨R, hR, ⟨H⟩⟩
    exact ⟨R, hR, ⟨H.toModuleTrivialization⟩⟩

theorem finiteModuleTrivialization_iff_module (hthin : interior P.Z = ∅) :
    HasFiniteFormalModuleTrivialization P hthin ↔ HasFormalModuleTrivialization P hthin :=
  (finiteModuleTrivialization_iff_finiteCartier P hthin).trans
    ((finiteCartier_iff_cartier P hthin).trans (moduleTrivialization_iff_cartier P hthin).symm)

theorem moduleTrivialization_iff_infiniteType (hthin : interior P.Z = ∅)
    (hmax : Background.CompactReducedNormRigidity X)
    (hC : Geometry.ReducedAnalyticCurve P.Z) (hadmissible : ∀ W, P.admissible W)
    (control : Main.SmallDivisorControl P.K P.D) :
    HasFormalModuleTrivialization P hthin ↔ P.InfiniteType :=
  (moduleTrivialization_iff_cartier P hthin).trans
    (cartierTrivialization_iff_infiniteType P hthin hmax hC hadmissible control)

theorem moduleTrivialization_iff_finiteFlat (hthin : interior P.Z = ∅)
    (hmax : Background.CompactReducedNormRigidity X)
    (hC : Geometry.ReducedAnalyticCurve P.Z) (hadmissible : ∀ W, P.admissible W)
    (control : Main.SmallDivisorControl P.K P.D) :
    HasFormalModuleTrivialization P hthin ↔ Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X P.Z :=
  (moduleTrivialization_iff_cartier P hthin).trans
    (cartierTrivialization_iff_finiteFlat P hthin hmax hC hadmissible control)

end
end Ueda.Formal

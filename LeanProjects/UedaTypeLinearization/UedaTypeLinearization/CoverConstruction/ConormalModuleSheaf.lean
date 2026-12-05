module

public import UedaTypeLinearization.CoverConstruction.ConormalScalarSheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.Grp.Limits

/-! The actual conormal sheaf as a sheaf of modules over the locally
represented reduced structure sheaf. Operations are induced by ambient
holomorphic functions, and restriction is semilinear for scalar restriction. -/

@[expose] public section
open Set Filter TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Conormal
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

namespace Representative
variable {Z : Set X} {U V : Opens Z}

def zero (Z : Set X) (U : Opens Z) : Representative (E := E) Z U where
  domain := univ
  isOpen := isOpen_univ
  contains _ := mem_univ _
  func := 0
  holomorphic := contMDiffOn_const
  vanishes _ _ := rfl

def add (A : Representative (E := E) Z U) (B : Representative (E := E) Z V) :
    Representative (E := E) Z (U ⊓ V) where
  domain := A.domain ∩ B.domain
  isOpen := A.isOpen.inter B.isOpen
  contains p := ⟨A.contains ⟨p.val, p.property.1⟩, B.contains ⟨p.val, p.property.2⟩⟩
  func := A.func + B.func
  holomorphic := (A.holomorphic.mono inter_subset_left).add (B.holomorphic.mono inter_subset_right)
  vanishes q hq := by
    change A.func q + B.func q = 0
    rw [A.vanishes q ⟨hq.1, hq.2.1⟩, B.vanishes q ⟨hq.1, hq.2.2⟩, add_zero]

def neg (A : Representative (E := E) Z U) : Representative (E := E) Z U where
  domain := A.domain
  isOpen := A.isOpen
  contains := A.contains
  func := -A.func
  holomorphic := A.holomorphic.neg
  vanishes q hq := by change -A.func q = 0; rw [A.vanishes q hq, neg_zero]

def scalarMul (a : ScalarRepresentative (E := E) Z U) (A : Representative (E := E) Z V) :
    Representative (E := E) Z (U ⊓ V) where
  domain := a.domain ∩ A.domain
  isOpen := a.isOpen.inter A.isOpen
  contains p := ⟨a.contains ⟨p.val, p.property.1⟩, A.contains ⟨p.val, p.property.2⟩⟩
  func := a.func * A.func
  holomorphic := (a.holomorphic.mono inter_subset_left).mul (A.holomorphic.mono inter_subset_right)
  vanishes q hq := by change a.func q * A.func q = 0; rw [A.vanishes q ⟨hq.1, hq.2.2⟩, mul_zero]

theorem value_zero (Z : Set X) (U : Opens Z) (p : U) :
    (zero (E := E) Z U).value p = 0 := by
  unfold value conormalClassOfFunction
  rw [← map_zero (centerStalkIdeal 𝓘(ℂ, E) Z (p.val : X)).toCotangent]
  congr 1

theorem value_add (A : Representative (E := E) Z U) (B : Representative (E := E) Z V)
    (p : (U ⊓ V : Opens Z)) :
    (A.add B).value p = A.value ⟨p.val, p.property.1⟩ + B.value ⟨p.val, p.property.2⟩ := by
  unfold value conormalClassOfFunction
  rw [← map_add]
  congr 1

theorem value_neg (A : Representative (E := E) Z U) (p : U) : A.neg.value p = -A.value p := by
  unfold value conormalClassOfFunction
  rw [← map_neg]
  congr 1

theorem value_scalarMul (a : ScalarRepresentative (E := E) Z U)
    (A : Representative (E := E) Z V) (p : (U ⊓ V : Opens Z)) :
    (A.scalarMul a).value p = a.value ⟨p.val, p.property.1⟩ • A.value ⟨p.val, p.property.2⟩ := by
  unfold value conormalClassOfFunction ScalarRepresentative.value
  change _ = (algebraMap _ _ _) • _
  rw [IsScalarTower.algebraMap_smul, ← map_smul]
  congr 1

end Representative

theorem representedLocal_zero (Z : Set X) (U : Opens Z) :
    (representedLocal (E := E) Z).pred (U := U) 0 :=
  TopCat.PrelocalPredicate.sheafifyOf (P := representedPrelocal (E := E) Z)
    ⟨Representative.zero Z U, funext (Representative.value_zero Z U)⟩

theorem representedLocal_add (Z : Set X) {U : Opens Z}
    {a b : ∀ p : U, PointModule (E := E) Z p.val}
    (ha : (representedLocal (E := E) Z).pred a) (hb : (representedLocal (E := E) Z).pred b) :
    (representedLocal (E := E) Z).pred (a + b) := by
  apply (representedPrelocal (E := E) Z).sheafify_inductionOn₂'
    (representedPrelocal (E := E) Z) (representedPrelocal (E := E) Z) (fun a b => a + b) ?_ ha hb
  intro U V a b ha hb
  obtain ⟨A, rfl⟩ := ha
  obtain ⟨B, rfl⟩ := hb
  exact ⟨A.add B, funext (A.value_add B)⟩

theorem representedLocal_smul (Z : Set X) {U : Opens Z}
    {a : ∀ p : U, PointRing (E := E) Z p.val} {s : ∀ p : U, PointModule (E := E) Z p.val}
    (ha : (scalarLocal (E := E) Z).pred a) (hs : (representedLocal (E := E) Z).pred s) :
    (representedLocal (E := E) Z).pred (fun p => a p • s p) := by
  apply (scalarPrelocal (E := E) Z).sheafify_inductionOn₂'
    (representedPrelocal (E := E) Z) (representedPrelocal (E := E) Z) (fun a s => a • s) ?_ ha hs
  intro U V a s ha hs
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨A, rfl⟩ := hs
  exact ⟨A.scalarMul a, funext (Representative.value_scalarMul a A)⟩

instance sectionFunctionModule (Z : Set X) (U : Opens Z) :
    Module (ScalarSection (E := E) Z U) (∀ p : U, PointModule (E := E) Z p.val) :=
  Module.compHom _ (scalarSections (E := E) Z U).subtype

def sectionSubmodule (Z : Set X) (U : Opens Z) :
    Submodule (ScalarSection (E := E) Z U) (∀ p : U, PointModule (E := E) Z p.val) where
  carrier := {s | (representedLocal (E := E) Z).pred (U := U) s}
  zero_mem' := representedLocal_zero Z U
  add_mem' := representedLocal_add Z
  smul_mem' a _ hs := representedLocal_smul Z a.property hs

instance sectionAddCommGroup (Z : Set X) (U : Opens Z) : AddCommGroup (Section (E := E) Z U) :=
  inferInstanceAs (AddCommGroup ↥(sectionSubmodule (E := E) Z U))

instance sectionModule (Z : Set X) (U : Opens Z) :
    Module (ScalarSection (E := E) Z U) (Section (E := E) Z U) :=
  inferInstanceAs (Module (ScalarSection (E := E) Z U) ↥(sectionSubmodule (E := E) Z U))

def sectionRestriction (Z : Set X) {U V : Opens Z} (i : U ⟶ V) :
    Section (E := E) Z V →ₛₗ[scalarRestriction (E := E) Z i] Section (E := E) Z U where
  toFun s := ⟨fun p => s.val ⟨p.val, i.le p.property⟩,
    (representedLocal (E := E) Z).res i s.val s.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sectionEvaluation (Z : Set X) (U : Opens Z) (p : U) :
    Section (E := E) Z U →ₛₗ[scalarEvaluation (E := E) Z U p] PointModule (E := E) Z p.val where
  toFun s := s.val p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The actual module-valued presheaf, with scalar restriction built in. -/
def modulePresheaf (Z : Set X) : PresheafOfModules (scalarRingPresheaf (E := E) Z) where
  obj U := ModuleCat.of (ScalarSection (E := E) Z U.unop) (Section (E := E) Z U.unop)
  map {U V} i := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars ((scalarRingPresheaf (E := E) Z).map i).hom).obj
      (ModuleCat.of (ScalarSection (E := E) Z V.unop) (Section (E := E) Z V.unop)))
    { toFun := sectionRestriction Z i.unop
      map_add' := (sectionRestriction Z i.unop).map_add
      map_smul' := (sectionRestriction Z i.unop).map_smul' }
  map_id _ := by ext s p; rfl
  map_comp _ _ := by ext s p; rfl

theorem module_forget (Z : Set X) :
    (modulePresheaf (E := E) Z).presheaf ⋙ forget Ab = (sheaf (E := E) Z).obj := rfl

/-- A genuine sheaf of modules, with the previously constructed sheaf as
its underlying sheaf of sets. No new geometric hypothesis is needed. -/
def moduleSheaf (Z : Set X) : SheafOfModules (scalarRingSheaf (E := E) Z) where
  val := modulePresheaf Z
  isSheaf := by
    apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget Ab)
      (X := TopCat.of Z) (modulePresheaf (E := E) Z).presheaf).mpr
    rw [module_forget]
    exact (sheaf (E := E) Z).property

end
end Ueda.Conormal

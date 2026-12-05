module

public import UedaTypeLinearization.GeometricFramedCover
public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.Topology.Sheaves.Forget
public import Mathlib.Algebra.Category.Ring.Limits

/-! The reduced structure sheaf in the same actual point-germ model as
the conormal sheaf. Scalars are locally represented classes in O_X,p/I_p,
not just numerical values at p. All ring operations are pointwise and
their local representability is proved. -/

@[expose] public section
open Set Filter TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Conormal
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

abbrev PointRing (Z : Set X) (p : Z) :=
  ↥(HolomorphicAlong 𝓘(ℂ, E) ({(p : X)} : Set X)) ⧸ centerStalkIdeal 𝓘(ℂ, E) Z p

/-- A local ambient holomorphic representative of a reduced scalar
section. No vanishing or generating condition is imposed. -/
structure ScalarRepresentative (Z : Set X) (U : Opens Z) where
  domain : Set X
  isOpen : IsOpen domain
  contains : ∀ p : U, (p.val : X) ∈ domain
  func : X → ℂ
  holomorphic : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ func domain

namespace ScalarRepresentative
variable {Z : Set X} {U V : Opens Z}

def value (A : ScalarRepresentative (E := E) Z U) (p : U) : PointRing (E := E) Z p.val :=
  Ideal.Quotient.mk _ (Main.scalarPointGerm A.domain A.isOpen A.func A.holomorphic p.val (A.contains p))

def restrict (A : ScalarRepresentative (E := E) Z V) (i : U ⟶ V) :
    ScalarRepresentative (E := E) Z U where
  domain := A.domain
  isOpen := A.isOpen
  contains p := A.contains ⟨p.val, i.le p.property⟩
  func := A.func
  holomorphic := A.holomorphic

def const (Z : Set X) (U : Opens Z) (c : ℂ) : ScalarRepresentative (E := E) Z U where
  domain := univ
  isOpen := isOpen_univ
  contains _ := mem_univ _
  func := fun _ => c
  holomorphic := contMDiffOn_const

def add (A : ScalarRepresentative (E := E) Z U) (B : ScalarRepresentative (E := E) Z V) :
    ScalarRepresentative (E := E) Z (U ⊓ V) where
  domain := A.domain ∩ B.domain
  isOpen := A.isOpen.inter B.isOpen
  contains p := ⟨A.contains ⟨p.val, p.property.1⟩, B.contains ⟨p.val, p.property.2⟩⟩
  func := A.func + B.func
  holomorphic := (A.holomorphic.mono inter_subset_left).add (B.holomorphic.mono inter_subset_right)

def mul (A : ScalarRepresentative (E := E) Z U) (B : ScalarRepresentative (E := E) Z V) :
    ScalarRepresentative (E := E) Z (U ⊓ V) where
  domain := A.domain ∩ B.domain
  isOpen := A.isOpen.inter B.isOpen
  contains p := ⟨A.contains ⟨p.val, p.property.1⟩, B.contains ⟨p.val, p.property.2⟩⟩
  func := A.func * B.func
  holomorphic := (A.holomorphic.mono inter_subset_left).mul (B.holomorphic.mono inter_subset_right)

def neg (A : ScalarRepresentative (E := E) Z U) : ScalarRepresentative (E := E) Z U where
  domain := A.domain
  isOpen := A.isOpen
  contains := A.contains
  func := -A.func
  holomorphic := A.holomorphic.neg

theorem value_add (A : ScalarRepresentative (E := E) Z U)
    (B : ScalarRepresentative (E := E) Z V) (p : (U ⊓ V : Opens Z)) :
    (A.add B).value p = A.value ⟨p.val, p.property.1⟩ + B.value ⟨p.val, p.property.2⟩ := by
  unfold value
  rw [← map_add]
  congr 1

theorem value_mul (A : ScalarRepresentative (E := E) Z U)
    (B : ScalarRepresentative (E := E) Z V) (p : (U ⊓ V : Opens Z)) :
    (A.mul B).value p = A.value ⟨p.val, p.property.1⟩ * B.value ⟨p.val, p.property.2⟩ := by
  unfold value
  rw [← map_mul]
  congr 1

theorem value_neg (A : ScalarRepresentative (E := E) Z U) (p : U) :
    A.neg.value p = -A.value p := by
  unfold value
  rw [← map_neg]
  congr 1

end ScalarRepresentative

def scalarPrelocal (Z : Set X) :
    TopCat.PrelocalPredicate (X := TopCat.of Z) (PointRing (E := E) Z) where
  pred {U} s := ∃ A : ScalarRepresentative (E := E) Z U, A.value = s
  res i s hs := by
    obtain ⟨A, rfl⟩ := hs
    exact ⟨A.restrict i, rfl⟩

def scalarLocal (Z : Set X) :
    TopCat.LocalPredicate (X := TopCat.of Z) (PointRing (E := E) Z) :=
  (scalarPrelocal (E := E) Z).sheafify

def scalarTypeSheaf (Z : Set X) : TopCat.Sheaf (Type _) (TopCat.of Z) :=
  TopCat.subsheafToTypes (scalarLocal (E := E) Z)

theorem scalarLocal_add (Z : Set X) {U : Opens Z}
    {a b : ∀ p : U, PointRing (E := E) Z p.val}
    (ha : (scalarLocal (E := E) Z).pred a) (hb : (scalarLocal (E := E) Z).pred b) :
    (scalarLocal (E := E) Z).pred (a + b) := by
  apply (scalarPrelocal (E := E) Z).sheafify_inductionOn₂'
    (scalarPrelocal (E := E) Z) (scalarPrelocal (E := E) Z) (fun a b => a + b) ?_ ha hb
  intro U V a b ha hb
  obtain ⟨A, rfl⟩ := ha
  obtain ⟨B, rfl⟩ := hb
  exact ⟨A.add B, funext (A.value_add B)⟩

theorem scalarLocal_mul (Z : Set X) {U : Opens Z}
    {a b : ∀ p : U, PointRing (E := E) Z p.val}
    (ha : (scalarLocal (E := E) Z).pred a) (hb : (scalarLocal (E := E) Z).pred b) :
    (scalarLocal (E := E) Z).pred (a * b) := by
  apply (scalarPrelocal (E := E) Z).sheafify_inductionOn₂'
    (scalarPrelocal (E := E) Z) (scalarPrelocal (E := E) Z) (fun a b => a * b) ?_ ha hb
  intro U V a b ha hb
  obtain ⟨A, rfl⟩ := ha
  obtain ⟨B, rfl⟩ := hb
  exact ⟨A.mul B, funext (A.value_mul B)⟩

theorem scalarLocal_neg (Z : Set X) {U : Opens Z}
    {a : ∀ p : U, PointRing (E := E) Z p.val} (ha : (scalarLocal (E := E) Z).pred a) :
    (scalarLocal (E := E) Z).pred (-a) := by
  apply (scalarPrelocal (E := E) Z).sheafify_inductionOn' (fun a => -a) ?_ ha
  intro U a ha
  obtain ⟨A, rfl⟩ := ha
  exact ⟨A.neg, funext A.value_neg⟩

def scalarSections (Z : Set X) (U : Opens Z) : Subring (∀ p : U, PointRing (E := E) Z p.val) where
  carrier := {s | (scalarLocal (E := E) Z).pred (U := U) s}
  zero_mem' := by
    apply TopCat.PrelocalPredicate.sheafifyOf (P := scalarPrelocal (E := E) Z)
    refine ⟨ScalarRepresentative.const Z U 0, funext ?_⟩
    intro p
    change Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, E) Z (p.val : X)) _ = 0
    rw [← map_zero (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, E) Z (p.val : X)))]
    congr 1
  one_mem' := by
    apply TopCat.PrelocalPredicate.sheafifyOf (P := scalarPrelocal (E := E) Z)
    refine ⟨ScalarRepresentative.const Z U 1, funext ?_⟩
    intro p
    change Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, E) Z (p.val : X)) _ = 1
    rw [← map_one (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, E) Z (p.val : X)))]
    congr 1
  add_mem' := scalarLocal_add Z
  mul_mem' := scalarLocal_mul Z
  neg_mem' := scalarLocal_neg Z

abbrev ScalarSection (Z : Set X) (U : Opens Z) := ↥(scalarSections (E := E) Z U)

def scalarRestriction (Z : Set X) {U V : Opens Z} (i : U ⟶ V) :
    ScalarSection (E := E) Z V →+* ScalarSection (E := E) Z U where
  toFun a := ⟨fun p => a.val ⟨p.val, i.le p.property⟩, (scalarLocal (E := E) Z).res i a.val a.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def scalarEvaluation (Z : Set X) (U : Opens Z) (p : U) :
    ScalarSection (E := E) Z U →+* PointRing (E := E) Z p.val where
  toFun a := a.val p
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def scalarRingPresheaf (Z : Set X) : (Opens Z)ᵒᵖ ⥤ RingCat where
  obj U := RingCat.of (ScalarSection (E := E) Z U.unop)
  map i := RingCat.ofHom (scalarRestriction Z i.unop)
  map_id _ := by ext a p; rfl
  map_comp _ _ := by ext a p; rfl

theorem scalar_forget (Z : Set X) :
    scalarRingPresheaf (E := E) Z ⋙ forget RingCat = (scalarTypeSheaf (E := E) Z).obj := rfl

/-- The locally represented quotient rings form a genuine sheaf of rings. -/
def scalarRingSheaf (Z : Set X) : TopCat.Sheaf RingCat (TopCat.of Z) :=
  ⟨scalarRingPresheaf (E := E) Z, by
    apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget RingCat)
      (X := TopCat.of Z) (scalarRingPresheaf (E := E) Z)).mpr
    rw [scalar_forget]
    exact (scalarTypeSheaf (E := E) Z).property⟩

end
end Ueda.Conormal

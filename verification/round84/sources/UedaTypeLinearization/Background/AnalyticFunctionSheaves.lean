module
public import UedaTypeLinearization.CoverConstruction.ConormalScalarSheaf
public import Mathlib.Topology.Sheaves.LocallySurjective

/-! Actual locally ambient-holomorphic numerical functions on an open
domain, and on a closed subset viewed as a sheaf on that domain.
Sections are functions, not unspecified extension data. The restriction
map will be locally surjective by construction, not globally surjective. -/
@[expose] public section
open Set Filter TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.AnalyticSheaf
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

abbrev Fibre (D : Opens X) (Z : Set D) (p : D) := PLift (p ∈ Z) → ℂ
abbrev Representative (D : Opens X) (U : Opens D) :=
  Conormal.ScalarRepresentative (E := E) (D : Set X) U

def Representative.values {D : Opens X} (Z : Set D) {U : Opens D}
    (A : Representative (E := E) D U) : ∀ p : U, Fibre D Z p.val :=
  fun p _ => A.func (p.val : X)

def prelocal (D : Opens X) (Z : Set D) :
    TopCat.PrelocalPredicate (X := TopCat.of D) (Fibre D Z) where
  pred {U} s := ∃ A : Representative (E := E) D U, A.values Z = s
  res i s hs := by
    obtain ⟨A, rfl⟩ := hs
    exact ⟨A.restrict i, rfl⟩

def localPredicate (D : Opens X) (Z : Set D) :
    TopCat.LocalPredicate (X := TopCat.of D) (Fibre D Z) :=
  (prelocal (E := E) D Z).sheafify

def typeSheaf (D : Opens X) (Z : Set D) : TopCat.Sheaf (Type _) (TopCat.of D) :=
  TopCat.subsheafToTypes (localPredicate (E := E) D Z)

theorem local_add (D : Opens X) (Z : Set D) {U : Opens D}
    {a b : ∀ p : U, Fibre D Z p.val}
    (ha : (localPredicate (E := E) D Z).pred a)
    (hb : (localPredicate (E := E) D Z).pred b) :
    (localPredicate (E := E) D Z).pred (a + b) := by
  apply (prelocal (E := E) D Z).sheafify_inductionOn₂'
    (prelocal (E := E) D Z) (prelocal (E := E) D Z) (fun a b => a + b) ?_ ha hb
  intro U V a b ha hb
  obtain ⟨A, rfl⟩ := ha
  obtain ⟨B, rfl⟩ := hb
  exact ⟨A.add B, rfl⟩

theorem local_mul (D : Opens X) (Z : Set D) {U : Opens D}
    {a b : ∀ p : U, Fibre D Z p.val}
    (ha : (localPredicate (E := E) D Z).pred a)
    (hb : (localPredicate (E := E) D Z).pred b) :
    (localPredicate (E := E) D Z).pred (a * b) := by
  apply (prelocal (E := E) D Z).sheafify_inductionOn₂'
    (prelocal (E := E) D Z) (prelocal (E := E) D Z) (fun a b => a * b) ?_ ha hb
  intro U V a b ha hb
  obtain ⟨A, rfl⟩ := ha
  obtain ⟨B, rfl⟩ := hb
  exact ⟨A.mul B, rfl⟩

theorem local_neg (D : Opens X) (Z : Set D) {U : Opens D}
    {a : ∀ p : U, Fibre D Z p.val} (ha : (localPredicate (E := E) D Z).pred a) :
    (localPredicate (E := E) D Z).pred (-a) := by
  apply (prelocal (E := E) D Z).sheafify_inductionOn' (fun a => -a) ?_ ha
  intro U a ha
  obtain ⟨A, rfl⟩ := ha
  exact ⟨A.neg, rfl⟩

def sections (D : Opens X) (Z : Set D) (U : Opens D) :
    Subring (∀ p : U, Fibre D Z p.val) where
  carrier := {s | (localPredicate (E := E) D Z).pred (U := U) s}
  zero_mem' := TopCat.PrelocalPredicate.sheafifyOf (P := prelocal (E := E) D Z)
    ⟨Conormal.ScalarRepresentative.const (E := E) (D : Set X) U 0, rfl⟩
  one_mem' := TopCat.PrelocalPredicate.sheafifyOf (P := prelocal (E := E) D Z)
    ⟨Conormal.ScalarRepresentative.const (E := E) (D : Set X) U 1, rfl⟩
  add_mem' := local_add D Z
  mul_mem' := local_mul D Z
  neg_mem' := local_neg D Z

abbrev Section (D : Opens X) (Z : Set D) (U : Opens D) :=
  ↥(sections (E := E) D Z U)

def restriction (D : Opens X) (Z : Set D) {U V : Opens D} (i : U ⟶ V) :
    Section (E := E) D Z V →+* Section (E := E) D Z U where
  toFun a := ⟨fun p => a.val ⟨p.val, i.le p.property⟩,
    (localPredicate (E := E) D Z).res i a.val a.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def ringPresheaf (D : Opens X) (Z : Set D) : (Opens D)ᵒᵖ ⥤ RingCat where
  obj U := RingCat.of (Section (E := E) D Z U.unop)
  map i := RingCat.ofHom (restriction D Z i.unop)
  map_id _ := by ext a p h; rfl
  map_comp _ _ := by ext a p h; rfl

def ringSheaf (D : Opens X) (Z : Set D) : TopCat.Sheaf RingCat (TopCat.of D) :=
  ⟨ringPresheaf (E := E) D Z, by
    apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget RingCat)
      (X := TopCat.of D) (ringPresheaf (E := E) D Z)).mpr
    exact (typeSheaf (E := E) D Z).property⟩

/-- The sheaf O_D of actual locally holomorphic functions on D. -/
abbrev structureSheaf (D : Opens X) := ringSheaf (E := E) D Set.univ

def ofRepresentative {D : Opens X} (Z : Set D) {U : Opens D}
    (A : Representative (E := E) D U) : Section (E := E) D Z U :=
  ⟨A.values Z, TopCat.PrelocalPredicate.sheafifyOf (P := prelocal (E := E) D Z) ⟨A, rfl⟩⟩

/-- Restriction of an actual holomorphic section to the subset. -/
def toSubset (D : Opens X) (Z : Set D) (U : Opens D) :
    Section (E := E) D univ U →+* Section (E := E) D Z U where
  toFun s := ⟨fun p _ => s.val p ⟨mem_univ _⟩, by
    intro p
    obtain ⟨V, hpV, i, A, hA⟩ := s.property p
    refine ⟨V, hpV, i, A, ?_⟩
    funext q hq
    exact congrFun (congrFun hA q) ⟨mem_univ _⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

end
end Ueda.AnalyticSheaf

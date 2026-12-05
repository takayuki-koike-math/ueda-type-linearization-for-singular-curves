module

public import UedaTypeLinearization.CoverConstruction.GradedIdealQuotient

/-! The actual associated-graded module sheaves on the reduced centre.
Their sections are locally represented by coherent ambient holomorphic
germs of order q, modulo the (q+1)-st centre ideal at every point. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.GradedGerm
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

abbrev Point (Z : Set X) (q : ℕ) (p : Z) :=
  Graded.Piece (centerStalkIdeal 𝓘(ℂ, E) Z (p : X)) q

abbrev Orders (Z : Set X) (q : ℕ) (U : Opens Z) :=
  coherentOrderVectors (I := 𝓘(ℂ, E)) (ι := Fin 1) U q

def principal (Z : Set X) (q : ℕ) (U : Opens Z) :
    Orders (E := E) Z q U →+ (∀ p : U, Point (E := E) Z q p.val) where
  toFun f p := Graded.mk _ q ⟨f.val 0 p, f.property.2 0 p⟩
  map_zero' := by funext p; exact map_zero (Graded.mk (centerStalkIdeal 𝓘(ℂ, E) Z (p.val : X)) q)
  map_add' f g := by
    funext p
    exact map_add (Graded.mk (centerStalkIdeal 𝓘(ℂ, E) Z (p.val : X)) q)
      ⟨f.val 0 p, f.property.2 0 p⟩ ⟨g.val 0 p, g.property.2 0 p⟩

theorem principal_kernel (Z : Set X) (q : ℕ) (U : Opens Z) (f : Orders (E := E) Z q U) :
    principal Z q U f = 0 ↔ RegionVectorOrder U (q + 1) f.val := by
  constructor
  · intro h i p
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact (Graded.mk_eq_zero _ q _).mp (congrFun h p)
  · intro h
    funext p
    exact (Graded.mk_eq_zero _ q _).mpr (h 0 p)

def representedPrelocal (Z : Set X) (q : ℕ) :
    TopCat.PrelocalPredicate (X := TopCat.of Z) (Point (E := E) Z q) where
  pred {U} s := ∃ f : Orders (E := E) Z q U, principal Z q U f = s
  res i s hs := by
    obtain ⟨f, rfl⟩ := hs
    exact ⟨restrictCoherentOrder i.le q f, rfl⟩

def representedLocal (Z : Set X) (q : ℕ) :
    TopCat.LocalPredicate (X := TopCat.of Z) (Point (E := E) Z q) :=
  (representedPrelocal (E := E) Z q).sheafify

def typeSheaf (Z : Set X) (q : ℕ) : TopCat.Sheaf (Type _) (TopCat.of Z) :=
  TopCat.subsheafToTypes (representedLocal (E := E) Z q)

abbrev Section (Z : Set X) (q : ℕ) (U : Opens Z) :=
  (typeSheaf (E := E) Z q).obj.obj (op U)

theorem local_zero (Z : Set X) (q : ℕ) (U : Opens Z) :
    (representedLocal (E := E) Z q).pred (U := U) 0 :=
  TopCat.PrelocalPredicate.sheafifyOf (P := representedPrelocal (E := E) Z q)
    ⟨0, (principal Z q U).map_zero⟩

theorem local_add (Z : Set X) (q : ℕ) {U : Opens Z}
    {a b : ∀ p : U, Point (E := E) Z q p.val}
    (ha : (representedLocal (E := E) Z q).pred a)
    (hb : (representedLocal (E := E) Z q).pred b) :
    (representedLocal (E := E) Z q).pred (a + b) := by
  apply (representedPrelocal (E := E) Z q).sheafify_inductionOn₂'
    (representedPrelocal (E := E) Z q) (representedPrelocal (E := E) Z q)
    (fun a b => a + b) ?_ ha hb
  intro U V a b ha hb
  obtain ⟨f, rfl⟩ := ha
  obtain ⟨g, rfl⟩ := hb
  exact ⟨restrictCoherentOrder inf_le_left q f + restrictCoherentOrder inf_le_right q g,
    (principal Z q (U ⊓ V)).map_add _ _⟩

theorem local_neg (Z : Set X) (q : ℕ) {U : Opens Z}
    {a : ∀ p : U, Point (E := E) Z q p.val}
    (ha : (representedLocal (E := E) Z q).pred a) :
    (representedLocal (E := E) Z q).pred (-a) := by
  apply (representedPrelocal (E := E) Z q).sheafify_inductionOn' (fun a => -a) ?_ ha
  intro U a ha
  obtain ⟨f, rfl⟩ := ha
  exact ⟨-f, map_neg (principal Z q U) f⟩

def sectionGroup (Z : Set X) (q : ℕ) (U : Opens Z) :
    AddSubgroup (∀ p : U, Point (E := E) Z q p.val) where
  carrier := {a | (representedLocal (E := E) Z q).pred a}
  zero_mem' := local_zero Z q U
  add_mem' := local_add Z q
  neg_mem' := local_neg Z q

instance sectionAddCommGroup (Z : Set X) (q : ℕ) (U : Opens Z) :
    AddCommGroup (Section (E := E) Z q U) :=
  inferInstanceAs (AddCommGroup ↥(sectionGroup (E := E) Z q U))

def restriction (Z : Set X) (q : ℕ) {U V : Opens Z} (i : U ⟶ V) :
    Section (E := E) Z q V →+ Section (E := E) Z q U where
  toFun s := ⟨fun p => s.val ⟨p.val, i.le p.property⟩,
    (representedLocal (E := E) Z q).res i s.val s.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def principalSection (Z : Set X) (q : ℕ) (U : Opens Z) :
    Orders (E := E) Z q U →+ Section (E := E) Z q U where
  toFun f := ⟨principal Z q U f,
    TopCat.PrelocalPredicate.sheafifyOf (P := representedPrelocal (E := E) Z q) ⟨f, rfl⟩⟩
  map_zero' := Subtype.ext ((principal Z q U).map_zero)
  map_add' f g := Subtype.ext ((principal Z q U).map_add f g)

theorem principalSection_kernel (Z : Set X) (q : ℕ) (U : Opens Z)
    (f : Orders (E := E) Z q U) :
    principalSection Z q U f = 0 ↔ RegionVectorOrder U (q + 1) f.val := by
  rw [← principal_kernel Z q U f]
  exact Subtype.ext_iff

theorem principalSection_restrict (Z : Set X) (q : ℕ) {U V : Opens Z} (i : U ⟶ V)
    (f : Orders (E := E) Z q V) :
    restriction Z q i (principalSection Z q V f) =
      principalSection Z q U (restrictCoherentOrder i.le q f) := rfl

/-- Every section is locally in the image of the ACTUAL coherent germ
principal map. Global surjectivity is deliberately not asserted. -/
theorem locally_principal (Z : Set X) (q : ℕ) {U : Opens Z}
    (s : Section (E := E) Z q U) (p : U) :
    ∃ (V : Opens Z) (_ : p.val ∈ V) (i : V ⟶ U) (f : Orders (E := E) Z q V),
      principalSection Z q V f = restriction Z q i s := by
  obtain ⟨V, hp, i, f, hf⟩ := s.property p
  exact ⟨V, hp, i, f, Subtype.ext hf⟩

def scalarFamily {Z : Set X} {U : Opens Z}
    (a : Conormal.ScalarRepresentative (E := E) Z U) : RegionStalkFamily 𝓘(ℂ, E) Z U :=
  fun p => Main.scalarPointGerm a.domain a.isOpen a.func a.holomorphic p.val (a.contains p)

theorem scalarFamily_coherent {Z : Set X} {U : Opens Z}
    (a : Conormal.ScalarRepresentative (E := E) Z U) :
    StalkFamilyCoherent 𝓘(ℂ, E) Z U (scalarFamily a) := by
  intro p
  exact ⟨a.domain, a.isOpen, a.contains p,
    HolomorphicAlong.ofFun 𝓘(ℂ, E) a.func
      (contMDiffOn_near_subset _ a.isOpen subset_rfl _ a.holomorphic), fun _ _ => rfl⟩

def scalarMulOrders {Z : Set X} {q : ℕ} {U V : Opens Z}
    (a : Conormal.ScalarRepresentative (E := E) Z U) (f : Orders (E := E) Z q V) :
    Orders (E := E) Z q (U ⊓ V) :=
  ⟨fun i p => scalarFamily a ⟨p.val, p.property.1⟩ * f.val i ⟨p.val, p.property.2⟩,
    fun i => stalkFamilyCoherent_mul _ _
      (stalkFamilyCoherent_restrict inf_le_left _ (scalarFamily_coherent a))
      (stalkFamilyCoherent_restrict inf_le_right _ (f.property.1 i)),
    fun i p => (centerStalkIdeal 𝓘(ℂ, E) Z (p.val : X) ^ q).mul_mem_left _
      (f.property.2 i ⟨p.val, p.property.2⟩)⟩

theorem principal_scalarMul {Z : Set X} {q : ℕ} {U V : Opens Z}
    (a : Conormal.ScalarRepresentative (E := E) Z U) (f : Orders (E := E) Z q V)
    (p : (U ⊓ V : Opens Z)) :
    principal Z q (U ⊓ V) (scalarMulOrders a f) p =
      a.value ⟨p.val, p.property.1⟩ • principal Z q V f ⟨p.val, p.property.2⟩ := by
  exact (Graded.mk (centerStalkIdeal 𝓘(ℂ, E) Z (p.val : X)) q).map_smul
    (scalarFamily a ⟨p.val, p.property.1⟩) ⟨_, f.property.2 0 ⟨p.val, p.property.2⟩⟩

theorem local_smul (Z : Set X) (q : ℕ) {U : Opens Z}
    {a : ∀ p : U, Conormal.PointRing (E := E) Z p.val}
    {s : ∀ p : U, Point (E := E) Z q p.val}
    (ha : (Conormal.scalarLocal (E := E) Z).pred a)
    (hs : (representedLocal (E := E) Z q).pred s) :
    (representedLocal (E := E) Z q).pred (fun p => a p • s p) := by
  apply (Conormal.scalarPrelocal (E := E) Z).sheafify_inductionOn₂'
    (representedPrelocal (E := E) Z q) (representedPrelocal (E := E) Z q)
    (fun a s => a • s) ?_ ha hs
  intro U V a s ha hs
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨f, rfl⟩ := hs
  exact ⟨scalarMulOrders a f, funext (principal_scalarMul a f)⟩

instance functionModule (Z : Set X) (q : ℕ) (U : Opens Z) :
    Module (Conormal.ScalarSection (E := E) Z U) (∀ p : U, Point (E := E) Z q p.val) :=
  Module.compHom _ (Conormal.scalarSections (E := E) Z U).subtype

def sectionSubmodule (Z : Set X) (q : ℕ) (U : Opens Z) :
    Submodule (Conormal.ScalarSection (E := E) Z U) (∀ p : U, Point (E := E) Z q p.val) where
  carrier := {s | (representedLocal (E := E) Z q).pred s}
  zero_mem' := local_zero Z q U
  add_mem' := local_add Z q
  smul_mem' a _ hs := local_smul Z q a.property hs

instance sectionModule (Z : Set X) (q : ℕ) (U : Opens Z) :
    Module (Conormal.ScalarSection (E := E) Z U) (Section (E := E) Z q U) :=
  inferInstanceAs (Module (Conormal.ScalarSection (E := E) Z U)
    ↥(sectionSubmodule (E := E) Z q U))

def linearRestriction (Z : Set X) (q : ℕ) {U V : Opens Z} (i : U ⟶ V) :
    Section (E := E) Z q V →ₛₗ[Conormal.scalarRestriction (E := E) Z i]
      Section (E := E) Z q U where
  toFun := restriction Z q i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def modulePresheaf (Z : Set X) (q : ℕ) :
    PresheafOfModules (Conormal.scalarRingPresheaf (E := E) Z) where
  obj U := ModuleCat.of (Conormal.ScalarSection (E := E) Z U.unop) (Section (E := E) Z q U.unop)
  map {U V} i := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars ((Conormal.scalarRingPresheaf (E := E) Z).map i).hom).obj
      (ModuleCat.of (Conormal.ScalarSection (E := E) Z V.unop) (Section (E := E) Z q V.unop)))
    { toFun := linearRestriction Z q i.unop
      map_add' := (linearRestriction Z q i.unop).map_add
      map_smul' := (linearRestriction Z q i.unop).map_smul' }
  map_id _ := by ext s p; rfl
  map_comp _ _ := by ext s p; rfl

def moduleSheaf (Z : Set X) (q : ℕ) :
    SheafOfModules (Conormal.scalarRingSheaf (E := E) Z) where
  val := modulePresheaf Z q
  isSheaf := by
    apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget Ab)
      (X := TopCat.of Z) (modulePresheaf (E := E) Z q).presheaf).mpr
    exact (typeSheaf (E := E) Z q).property

end
end Ueda.GradedGerm

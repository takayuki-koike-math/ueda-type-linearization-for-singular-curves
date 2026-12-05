module

public import UedaTypeLinearization.CoverConstruction.ConormalModuleSheaf

/-! Linear comparison with the ideal of the centre inside its first
infinitesimal neighbourhood. The target is the actual ideal in O_X/I².
Its O_X-action descends to O_C because I annihilates it. The comparison
respects actual representative germs, restrictions and specified frames. -/

@[expose] public section
open Set Filter TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Conormal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

section Algebra
variable {R : Type*} [CommRing R]

/-- The ideal of C in O_X/I² is annihilated by I. -/
theorem firstIdeal_torsion (I : Ideal R) :
    Module.IsTorsionBySet R I.cotangentIdeal I := by
  intro m a
  obtain ⟨v, rfl⟩ := I.cotangentEquivIdeal.surjective m
  rw [← I.cotangentEquivIdeal.map_smul, Ideal.Cotangent.smul_eq_zero_of_mem a.property, map_zero]

instance firstIdealModule (I : Ideal R) : Module (R ⧸ I) I.cotangentIdeal :=
  (firstIdeal_torsion I).module

/-- The action is multiplication by ANY ambient lift of the scalar. -/
theorem firstIdeal_mk_smul (I : Ideal R) (a : R) (v : I.cotangentIdeal) :
    Ideal.Quotient.mk I a • v = a • v := rfl

/-- I/I² as a quotient of I and as an ideal of O_X/I² agree O_C-linearly. -/
def firstIdealEquiv (I : Ideal R) : I.Cotangent ≃ₗ[R ⧸ I] I.cotangentIdeal :=
  { I.cotangentEquivIdeal.toAddEquiv with
    map_smul' := by
      intro a v
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact I.cotangentEquivIdeal.map_smul a v }

theorem firstIdealEquiv_representative (I : Ideal R) (f : I) :
    (firstIdealEquiv I (I.toCotangent f)).val = Ideal.Quotient.mk (I ^ 2) (f : R) := rfl

theorem firstIdeal_square_zero (I : Ideal R) : I.cotangentIdeal ^ 2 = ⊥ :=
  I.cotangentIdeal_square

def firstToReduced (I : Ideal R) : R ⧸ I ^ 2 →+* R ⧸ I :=
  Ideal.Quotient.factor (Ideal.pow_le_self two_ne_zero)

theorem firstToReduced_kernel (I : Ideal R) :
    RingHom.ker (firstToReduced I) = I.cotangentIdeal := by
  ext z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  simp only [RingHom.mem_ker, firstToReduced, Ideal.Quotient.factor_mk,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mk_mem_cotangentIdeal]

end Algebra

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

abbrev FirstPoint (Z : Set X) (p : Z) := ↥(centerStalkIdeal 𝓘(ℂ, E) Z (p : X)).cotangentIdeal

def firstPointEquiv (Z : Set X) (p : Z) :
    PointModule (E := E) Z p ≃ₗ[PointRing (E := E) Z p] FirstPoint (E := E) Z p :=
  firstIdealEquiv _

def firstLocal (Z : Set X) :
    TopCat.LocalPredicate (X := TopCat.of Z) (FirstPoint (E := E) Z) where
  pred {U} s := (representedLocal (E := E) Z).pred (U := U)
    (fun p => (firstPointEquiv Z p.val).symm (s p))
  res i s hs := (representedLocal (E := E) Z).res i _ hs
  locality s hs := (representedLocal (E := E) Z).locality _ hs

/-- The comparison target consists of locally represented classes of
vanishing holomorphic functions modulo I², not arbitrary pointwise classes. -/
theorem firstLocal_iff (Z : Set X) {U : Opens Z} (s : ∀ p : U, FirstPoint (E := E) Z p.val) :
    (firstLocal Z).pred s ↔ ∀ p : U, ∃ (V : Opens Z) (_ : p.val ∈ V) (i : V ⟶ U),
      ∃ A : Representative (E := E) Z V,
        ∀ q : V, firstPointEquiv Z q.val (A.value q) = s ⟨q.val, i.le q.property⟩ := by
  constructor
  · intro h p
    obtain ⟨V, hp, i, A, hA⟩ := h p
    refine ⟨V, hp, i, A, fun q => ?_⟩
    rw [congrFun hA q]
    exact (firstPointEquiv Z q.val).apply_symm_apply _
  · intro h p
    obtain ⟨V, hp, i, A, hA⟩ := h p
    refine ⟨V, hp, i, A, funext (fun q => ?_)⟩
    exact (LinearEquiv.eq_symm_apply _).mpr (hA q)

def firstTypeSheaf (Z : Set X) : TopCat.Sheaf (Type _) (TopCat.of Z) :=
  TopCat.subsheafToTypes (firstLocal (E := E) Z)

abbrev FirstSection (Z : Set X) (U : Opens Z) := (firstTypeSheaf (E := E) Z).obj.obj (op U)

instance firstFunctionModule (Z : Set X) (U : Opens Z) :
    Module (ScalarSection (E := E) Z U) (∀ p : U, FirstPoint (E := E) Z p.val) :=
  Module.compHom _ (scalarSections (E := E) Z U).subtype

def firstSubmodule (Z : Set X) (U : Opens Z) :
    Submodule (ScalarSection (E := E) Z U) (∀ p : U, FirstPoint (E := E) Z p.val) where
  carrier := {s | (firstLocal (E := E) Z).pred (U := U) s}
  zero_mem' := by
    change (representedLocal (E := E) Z).pred (fun p : U => (firstPointEquiv Z p.val).symm 0)
    have he : (fun p : U => (firstPointEquiv (E := E) Z p.val).symm 0) = 0 :=
      funext (fun p => (firstPointEquiv Z p.val).symm.map_zero)
    rw [he]
    exact representedLocal_zero Z U
  add_mem' ha hb := by
    simp only [Set.mem_setOf_eq, firstLocal] at ha hb ⊢
    simpa only [Pi.add_def, map_add] using representedLocal_add (E := E) Z ha hb
  smul_mem' a s hs := by
    change (representedLocal (E := E) Z).pred
      (fun p : U => (firstPointEquiv Z p.val).symm (s p)) at hs
    change (representedLocal (E := E) Z).pred
      (fun p : U => (firstPointEquiv Z p.val).symm (a.val p • s p))
    simpa only [map_smul] using representedLocal_smul (E := E) Z a.property hs

instance firstSectionAddCommGroup (Z : Set X) (U : Opens Z) :
    AddCommGroup (FirstSection (E := E) Z U) :=
  inferInstanceAs (AddCommGroup ↥(firstSubmodule (E := E) Z U))

instance firstSectionModule (Z : Set X) (U : Opens Z) :
    Module (ScalarSection (E := E) Z U) (FirstSection (E := E) Z U) :=
  inferInstanceAs (Module (ScalarSection (E := E) Z U) ↥(firstSubmodule (E := E) Z U))

/-- The comparison on every open set is O_C(U)-linear. -/
def linearComparison (Z : Set X) (U : Opens Z) :
    Section (E := E) Z U ≃ₗ[ScalarSection (E := E) Z U] FirstSection (E := E) Z U where
  toFun s := ⟨fun p => firstPointEquiv Z p.val (s.val p), by
    change (representedLocal (E := E) Z).pred
      (fun p : U => (firstPointEquiv Z p.val).symm (firstPointEquiv Z p.val (s.val p)))
    simpa only [LinearEquiv.symm_apply_apply] using s.property⟩
  invFun s := ⟨fun p => (firstPointEquiv Z p.val).symm (s.val p), s.property⟩
  left_inv s := by apply Subtype.ext; funext p; exact LinearEquiv.symm_apply_apply _ _
  right_inv s := by apply Subtype.ext; funext p; exact LinearEquiv.apply_symm_apply _ _
  map_add' a b := by apply Subtype.ext; funext p; exact map_add _ _ _
  map_smul' a s := by
    apply Subtype.ext
    funext p
    exact (firstPointEquiv Z p.val).map_smul (a.val p) (s.val p)

def firstRestriction (Z : Set X) {U V : Opens Z} (i : U ⟶ V) :
    FirstSection (E := E) Z V →ₛₗ[scalarRestriction (E := E) Z i] FirstSection (E := E) Z U where
  toFun s := ⟨fun p => s.val ⟨p.val, i.le p.property⟩, (firstLocal Z).res i _ s.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem linearComparison_restrict (Z : Set X) {U V : Opens Z} (i : U ⟶ V)
    (s : Section (E := E) Z V) :
    linearComparison Z U (sectionRestriction Z i s) = firstRestriction Z i (linearComparison Z V s) := rfl

def firstModulePresheaf (Z : Set X) : PresheafOfModules (scalarRingPresheaf (E := E) Z) where
  obj U := ModuleCat.of (ScalarSection (E := E) Z U.unop) (FirstSection (E := E) Z U.unop)
  map {U V} i := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars ((scalarRingPresheaf (E := E) Z).map i).hom).obj
      (ModuleCat.of (ScalarSection (E := E) Z V.unop) (FirstSection (E := E) Z V.unop)))
    { toFun := firstRestriction Z i.unop
      map_add' := (firstRestriction Z i.unop).map_add
      map_smul' := (firstRestriction Z i.unop).map_smul' }
  map_id _ := by ext s p; rfl
  map_comp _ _ := by ext s p; rfl

def firstModuleSheaf (Z : Set X) : SheafOfModules (scalarRingSheaf (E := E) Z) where
  val := firstModulePresheaf Z
  isSheaf := by
    apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget Ab)
      (X := TopCat.of Z) (firstModulePresheaf (E := E) Z).presheaf).mpr
    exact (firstTypeSheaf (E := E) Z).property

/-- A linear natural isomorphism of the actual module presheaves. -/
def moduleComparison (Z : Set X) : modulePresheaf (E := E) Z ≅ firstModulePresheaf (E := E) Z :=
  PresheafOfModules.isoMk (fun U => (linearComparison Z U.unop).toModuleIso)
    (by intro U V i; ext s p; rfl)

def sheafComparison (Z : Set X) : moduleSheaf (E := E) Z ≅ firstModuleSheaf (E := E) Z where
  hom := ⟨(moduleComparison Z).hom⟩
  inv := ⟨(moduleComparison Z).inv⟩
  hom_inv_id := by ext1; exact (moduleComparison Z).hom_inv_id
  inv_hom_id := by ext1; exact (moduleComparison Z).inv_hom_id

/-- Frames in the first-neighbourhood model, prior to any choice of
ambient defining functions. -/
structure FirstFrame (Z : Set X) (U : Opens Z) where
  section_ : FirstSection (E := E) Z U
  atPoint : ∀ p : U, PointRing (E := E) Z p.val ≃ₗ[PointRing (E := E) Z p.val]
    FirstPoint (E := E) Z p.val
  basis : ∀ p : U, section_.val p = atPoint p 1

def Frame.toFirst {Z : Set X} {U : Opens Z} (F : Frame (E := E) Z U) : FirstFrame (E := E) Z U where
  section_ := linearComparison Z U F.section_
  atPoint p := (F.atPoint p).trans (firstPointEquiv Z p.val)
  basis p := congrArg (firstPointEquiv Z p.val) (F.basis p)

def FirstFrame.toConormal {Z : Set X} {U : Opens Z} (F : FirstFrame (E := E) Z U) :
    Frame (E := E) Z U where
  section_ := (linearComparison Z U).symm F.section_
  atPoint p := (F.atPoint p).trans (firstPointEquiv Z p.val).symm
  basis p := congrArg (firstPointEquiv Z p.val).symm (F.basis p)

/-- A prescribed scalar transition is preserved, including point-dependent
locally constant transitions. No replacement flat structure is chosen. -/
theorem firstPoint_transition_iff (Z : Set X) (p : Z)
    (a : PointRing (E := E) Z p) (s t : PointModule (E := E) Z p) :
    firstPointEquiv Z p s = a • firstPointEquiv Z p t ↔ s = a • t := by
  rw [← map_smul, (firstPointEquiv Z p).injective.eq_iff]

end
end Ueda.Conormal

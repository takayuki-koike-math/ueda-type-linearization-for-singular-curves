module

public import UedaTypeLinearization.UnitarySheafEntryAssembly

/-! The actual dual conormal sheaf, defined by regular evaluation on all subopens. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Conormal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option Elab.async false
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  (C : Set X)

abbrev NormalPoint (p : C) :=
  PointModule (E := E) C p →ₗ[PointRing (E := E) C p] PointRing (E := E) C p

/-- A field of linear functionals is regular when it evaluates every local
conormal section to a section of the actual reduced structure sheaf. -/
def normalLocal : TopCat.LocalPredicate (X := TopCat.of C) (NormalPoint (E := E) C) where
  pred {U} f := ∀ (V : Opens C) (i : V ⟶ U) (s : Section (E := E) C V),
    (scalarLocal (E := E) C).pred (fun p => f ⟨p.val, i.le p.property⟩ (s.val p))
  res i f hf V j s := hf V (j ≫ i) s
  locality {U} f hf V i s := by
    apply (scalarLocal (E := E) C).locality
    intro p
    obtain ⟨W, hpW, j, hj⟩ := hf ⟨p.val, i.le p.property⟩
    let O := V ⊓ W
    let k : O ⟶ V := homOfLE inf_le_left
    let l : O ⟶ W := homOfLE inf_le_right
    exact ⟨O, ⟨p.property, hpW⟩, k, hj O l (sectionRestriction C k s)⟩

def normalTypeSheaf : TopCat.Sheaf (Type _) (TopCat.of C) :=
  TopCat.subsheafToTypes (normalLocal (E := E) C)

abbrev NormalSection (U : Opens C) := (normalTypeSheaf (E := E) C).obj.obj (op U)

instance normalFunctionModule (U : Opens C) :
    Module (ScalarSection (E := E) C U) (∀ p : U, NormalPoint (E := E) C p.val) :=
  Module.compHom _ (scalarSections (E := E) C U).subtype

def normalSubmodule (U : Opens C) :
    Submodule (ScalarSection (E := E) C U) (∀ p : U, NormalPoint (E := E) C p.val) where
  carrier := {f | (normalLocal (E := E) C).pred (U := U) f}
  zero_mem' V i s := (0 : ScalarSection (E := E) C V).property
  add_mem' hf hg V i s := scalarLocal_add C (hf V i s) (hg V i s)
  smul_mem' a f hf V i s := scalarLocal_mul C
    (scalarRestriction C i a).property (hf V i s)

instance normalAddCommGroup (U : Opens C) : AddCommGroup (NormalSection (E := E) C U) :=
  inferInstanceAs (AddCommGroup ↥(normalSubmodule (E := E) C U))

instance normalModule (U : Opens C) :
    Module (ScalarSection (E := E) C U) (NormalSection (E := E) C U) :=
  inferInstanceAs (Module (ScalarSection (E := E) C U) ↥(normalSubmodule (E := E) C U))

def normalRestriction {U V : Opens C} (i : U ⟶ V) :
    NormalSection (E := E) C V →ₛₗ[scalarRestriction (E := E) C i] NormalSection (E := E) C U where
  toFun f := ⟨fun p => f.val ⟨p.val, i.le p.property⟩, (normalLocal (E := E) C).res i f.val f.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def normalModulePresheaf : PresheafOfModules (scalarRingPresheaf (E := E) C) where
  obj U := ModuleCat.of (ScalarSection (E := E) C U.unop) (NormalSection (E := E) C U.unop)
  map {U V} i := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars ((scalarRingPresheaf (E := E) C).map i).hom).obj
      (ModuleCat.of (ScalarSection (E := E) C V.unop) (NormalSection (E := E) C V.unop)))
    { toFun := normalRestriction C i.unop
      map_add' := (normalRestriction C i.unop).map_add
      map_smul' := (normalRestriction C i.unop).map_smul' }
  map_id _ := by ext s p v; rfl
  map_comp _ _ := by ext s p v; rfl

theorem normal_forget :
    (normalModulePresheaf (E := E) C).presheaf ⋙ forget Ab =
      (normalTypeSheaf (E := E) C).obj := rfl

def normalModuleSheaf : SheafOfModules (scalarRingSheaf (E := E) C) where
  val := normalModulePresheaf C
  isSheaf := by
    apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget Ab)
      (X := TopCat.of C) (normalModulePresheaf (E := E) C).presheaf).mpr
    rw [normal_forget]
    exact (normalTypeSheaf (E := E) C).property

/-- Evaluation is valued in O_C, not merely in arbitrary point-ring functions. -/
def normalPair {U : Opens C} (f : NormalSection (E := E) C U)
    (s : Section (E := E) C U) : ScalarSection (E := E) C U :=
  ⟨fun p => f.val p (s.val p), f.property U (𝟙 U) s⟩

theorem normalPair_restrict {U V : Opens C} (i : U ⟶ V)
    (f : NormalSection (E := E) C V) (s : Section (E := E) C V) :
    scalarRestriction C i (normalPair C f s) =
      normalPair C (normalRestriction C i f) (sectionRestriction C i s) := rfl

def normalPairLinear {U : Opens C} (f : NormalSection (E := E) C U) :
    Section (E := E) C U →ₗ[ScalarSection (E := E) C U] ScalarSection (E := E) C U where
  toFun := normalPair C f
  map_add' s t := by ext p; exact (f.val p).map_add _ _
  map_smul' a s := by ext p; exact (f.val p).map_smul _ _

/-- Natural local morphisms from the conormal sheaf to O_C on an open set. -/
structure LocalConormalFunctional (U : Opens C) where
  app : ∀ (V : Opens C), V ≤ U →
    Section (E := E) C V →ₗ[ScalarSection (E := E) C V] ScalarSection (E := E) C V
  natural : ∀ (V W : Opens C) (hW : W ≤ U) (i : V ⟶ W) (s : Section (E := E) C W),
    scalarRestriction C i (app W hW s) = app V (i.le.trans hW) (sectionRestriction C i s)

def normalToFunctional {U : Opens C} (f : NormalSection (E := E) C U) :
    LocalConormalFunctional (E := E) C U where
  app V hV := normalPairLinear C (normalRestriction C (homOfLE hV) f)
  natural _ _ _ _ _ := rfl

theorem normalToFunctional_injective (U : Opens C) :
    Function.Injective (normalToFunctional (E := E) C (U := U)) := by
  intro f g h
  apply Subtype.ext
  funext p
  apply LinearMap.ext
  intro v
  obtain ⟨V, hV, hp, a, ha, hz, hv⟩ := exists_representative_of_pointClass C p.val v
  let A : Representative (E := E) C (centerOpen C V hV) := {
    domain := V, isOpen := hV, contains := fun q => q.property,
    func := a, holomorphic := ha, vanishes := hz }
  let W := centerOpen C V hV ⊓ U
  let s := sectionRestriction C (homOfLE (show W ≤ centerOpen C V hV from inf_le_left)) A.toSection
  have he := congrArg (fun F : LocalConormalFunctional (E := E) C U =>
    (F.app W inf_le_right s).val ⟨p.val, hp, p.property⟩) h
  change f.val p (A.value ⟨p.val, hp⟩) = g.val p (A.value ⟨p.val, hp⟩) at he
  change A.value ⟨p.val, hp⟩ = v at hv
  rwa [hv] at he

end
end Ueda.Conormal

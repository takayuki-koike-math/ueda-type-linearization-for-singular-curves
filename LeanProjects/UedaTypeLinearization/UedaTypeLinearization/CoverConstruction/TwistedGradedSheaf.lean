module

public import UedaTypeLinearization.CoverConstruction.GradedLocalFrames

/-! The actual coefficient sheaf Hom_O_C(I/I², I^q/I^(q+1)). Its local
predicate says precisely that the pointwise linear maps send locally
represented sections to locally represented sections. The normal-output
twist is part of the linear-map domain, not an extra arbitrary cocycle. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.TwistedGraded
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

abbrev Point (Z : Set X) (q : ℕ) (p : Z) :=
  GradedGerm.Point (E := E) Z 1 p →ₗ[Conormal.PointRing (E := E) Z p]
    GradedGerm.Point (E := E) Z q p

def regularLocal (Z : Set X) (q : ℕ) :
    TopCat.LocalPredicate (X := TopCat.of Z) (Point (E := E) Z q) where
  pred {U} s := ∀ (V : Opens Z) (h : V ≤ U) (a : GradedGerm.Section (E := E) Z 1 V),
    (GradedGerm.representedLocal (E := E) Z q).pred (fun p => s ⟨p.val, h p.property⟩ (a.val p))
  res i s hs V h a := hs V (h.trans i.le) a
  locality s hs := by
    intro V h a
    apply (GradedGerm.representedLocal (E := E) Z q).locality
    intro p
    obtain ⟨W, hpW, i, hW⟩ := hs ⟨p.val, h p.property⟩
    refine ⟨V ⊓ W, ⟨p.property, hpW⟩, homOfLE inf_le_left, ?_⟩
    exact hW (V ⊓ W) inf_le_right (GradedGerm.restriction Z 1 (homOfLE inf_le_left) a)

def typeSheaf (Z : Set X) (q : ℕ) : TopCat.Sheaf (Type _) (TopCat.of Z) :=
  TopCat.subsheafToTypes (regularLocal (E := E) Z q)

abbrev Section (Z : Set X) (q : ℕ) (U : Opens Z) :=
  (typeSheaf (E := E) Z q).obj.obj (op U)

instance functionModule (Z : Set X) (q : ℕ) (U : Opens Z) :
    Module (Conormal.ScalarSection (E := E) Z U) (∀ p : U, Point (E := E) Z q p.val) :=
  Module.compHom _ (Conormal.scalarSections (E := E) Z U).subtype

def sectionSubmodule (Z : Set X) (q : ℕ) (U : Opens Z) :
    Submodule (Conormal.ScalarSection (E := E) Z U) (∀ p : U, Point (E := E) Z q p.val) where
  carrier := {s | (regularLocal (E := E) Z q).pred s}
  zero_mem' V h a := GradedGerm.local_zero Z q V
  add_mem' hs ht V h a := GradedGerm.local_add Z q (hs V h a) (ht V h a)
  smul_mem' c s hs V h a := GradedGerm.local_smul Z q
    (Conormal.scalarRestriction Z (homOfLE h) c).property (hs V h a)

instance sectionAddCommGroup (Z : Set X) (q : ℕ) (U : Opens Z) :
    AddCommGroup (Section (E := E) Z q U) :=
  inferInstanceAs (AddCommGroup ↥(sectionSubmodule (E := E) Z q U))

instance sectionModule (Z : Set X) (q : ℕ) (U : Opens Z) :
    Module (Conormal.ScalarSection (E := E) Z U) (Section (E := E) Z q U) :=
  inferInstanceAs (Module (Conormal.ScalarSection (E := E) Z U)
    ↥(sectionSubmodule (E := E) Z q U))

def restriction (Z : Set X) (q : ℕ) {U V : Opens Z} (i : U ⟶ V) :
    Section (E := E) Z q V →ₛₗ[Conormal.scalarRestriction (E := E) Z i]
      Section (E := E) Z q U where
  toFun s := ⟨fun p => s.val ⟨p.val, i.le p.property⟩, (regularLocal Z q).res i _ s.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def modulePresheaf (Z : Set X) (q : ℕ) :
    PresheafOfModules (Conormal.scalarRingPresheaf (E := E) Z) where
  obj U := ModuleCat.of (Conormal.ScalarSection (E := E) Z U.unop) (Section (E := E) Z q U.unop)
  map {U V} i := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars ((Conormal.scalarRingPresheaf (E := E) Z).map i).hom).obj
      (ModuleCat.of (Conormal.ScalarSection (E := E) Z V.unop) (Section (E := E) Z q V.unop)))
    { toFun := restriction Z q i.unop
      map_add' := (restriction Z q i.unop).map_add
      map_smul' := (restriction Z q i.unop).map_smul' }
  map_id _ := by ext s p; rfl
  map_comp _ _ := by ext s p; rfl

def moduleSheaf (Z : Set X) (q : ℕ) :
    SheafOfModules (Conormal.scalarRingSheaf (E := E) Z) where
  val := modulePresheaf Z q
  isSheaf := by
    apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget Ab)
      (X := TopCat.of Z) (modulePresheaf (E := E) Z q).presheaf).mpr
    exact (typeSheaf (E := E) Z q).property

/-- The same actual sheaf in the inherited Cech interface. Gluing chooses
existing local section values, and compatibility makes that choice unique. -/
def sectionSheaf (Z : Set X) (q : ℕ) : SectionSheaf Z where
  Section := Section (E := E) Z q
  group U := inferInstance
  restrict h := (restriction Z q (homOfLE h)).toAddMonoidHom
  restrict_id _ := rfl
  restrict_comp _ _ _ := rfl
  local_ext W hW hc s t he := by
    apply Subtype.ext; funext p
    obtain ⟨a, ha⟩ := hc p.val p.property
    exact congrFun (congrArg Subtype.val (he a)) ⟨p.val, ha⟩
  glue {A} {V} W hW hc s he := by
    classical
    let pick (p : V) := Classical.choose (hc p.val p.property)
    have hpick (p : V) : p.val ∈ W (pick p) := Classical.choose_spec (hc p.val p.property)
    let f : ∀ p : V, Point (E := E) Z q p.val := fun p => (s (pick p)).val ⟨p.val, hpick p⟩
    have hf (a) (p : W a) : f ⟨p.val, hW a p.property⟩ = (s a).val p := by
      exact congrFun (congrArg Subtype.val (he (pick ⟨p.val, hW a p.property⟩) a))
        ⟨p.val, hpick ⟨p.val, hW a p.property⟩, p.property⟩
    have hlocal : (regularLocal (E := E) Z q).pred f := by
      apply (regularLocal (E := E) Z q).locality
      intro p
      refine ⟨W (pick p), hpick p, homOfLE (hW (pick p)), ?_⟩
      have hfun : (fun r : W (pick p) => f ⟨r.val, hW (pick p) r.property⟩) =
          (s (pick p)).val := funext (hf (pick p))
      change (regularLocal (E := E) Z q).pred
        (fun r : W (pick p) => f ⟨r.val, hW (pick p) r.property⟩)
      rw [hfun]
      exact (s (pick p)).property
    exact ⟨⟨f, hlocal⟩, fun a => Subtype.ext (funext (hf a))⟩

/-- The source is canonically the original cotangent module, not a
numerical one-dimensional vector space. -/
def cotangentPointEquiv (Z : Set X) (q : ℕ) (p : Z) :
    Point (E := E) Z q p ≃ₗ[Conormal.PointRing (E := E) Z p]
      ((centerStalkIdeal 𝓘(ℂ, E) Z (p : X)).Cotangent →ₗ[Conormal.PointRing (E := E) Z p]
        GradedGerm.Point (E := E) Z q p) where
  toFun f := f.comp (Graded.oneCotangentEquiv _).symm.toLinearMap
  invFun f := f.comp (Graded.oneCotangentEquiv _).toLinearMap
  left_inv f := by
    apply LinearMap.ext; intro v
    exact congrArg f ((Graded.oneCotangentEquiv _).symm_apply_apply v)
  right_inv f := by
    apply LinearMap.ext; intro v
    exact congrArg f ((Graded.oneCotangentEquiv _).apply_symm_apply v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {Z : Set X} (D : GradedGerm.Generator (E := E) Z)

def applyBasis (q : ℕ) (U : Opens Z) (hU : U ≤ D.region) :
    Section (E := E) Z q U →ₗ[Conormal.ScalarSection (E := E) Z U]
      GradedGerm.Section (E := E) Z q U where
  toFun s := ⟨fun p => s.val p ((D.basisSection 1 U hU).val p),
    s.property U le_rfl (D.basisSection 1 U hU)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def ofChart (q : ℕ) (U : Opens Z) (hU : U ≤ D.region) :
    GradedGerm.Section (E := E) Z q U →ₗ[Conormal.ScalarSection (E := E) Z U]
      Section (E := E) Z q U where
  toFun s := ⟨fun p => LinearMap.smulRight (D.frame 1 p.val (hU p.property)).symm.toLinearMap
      (s.val p), by
    intro V h a
    exact GradedGerm.local_smul Z q (D.coordinates 1 V (h.trans hU) a).property
      (GradedGerm.restriction Z q (homOfLE h) s).property⟩
  map_add' a b := by apply Subtype.ext; funext p; apply LinearMap.ext; intro v; exact smul_add _ _ _
  map_smul' a b := by
    apply Subtype.ext; funext p; apply LinearMap.ext; intro v
    exact smul_comm ((D.frame 1 p.val (hU p.property)).symm v) (a.val p) (b.val p)

theorem applyBasis_ofChart (q : ℕ) (U : Opens Z) (hU : U ≤ D.region)
    (s : GradedGerm.Section (E := E) Z q U) :
    applyBasis D q U hU (ofChart D q U hU s) = s := by
  apply Subtype.ext; funext p
  change (D.frame 1 p.val (hU p.property)).symm ((D.basisSection 1 U hU).val p) • s.val p = _
  rw [← D.frame_one, LinearEquiv.symm_apply_apply, one_smul]

theorem ofChart_applyBasis (q : ℕ) (U : Opens Z) (hU : U ≤ D.region)
    (s : Section (E := E) Z q U) :
    ofChart D q U hU (applyBasis D q U hU s) = s := by
  apply Subtype.ext; funext p; apply LinearMap.ext; intro v
  obtain ⟨a, rfl⟩ := (D.frame 1 p.val (hU p.property)).surjective v
  change (D.frame 1 p.val (hU p.property)).symm (D.frame 1 p.val (hU p.property) a) •
    s.val p ((D.basisSection 1 U hU).val p) = _
  rw [LinearEquiv.symm_apply_apply, ← D.frame_one, ← map_smul, ← map_smul]
  simp only [smul_eq_mul, mul_one]

def chartEquiv (q : ℕ) (U : Opens Z) (hU : U ≤ D.region) :
    Section (E := E) Z q U ≃ₗ[Conormal.ScalarSection (E := E) Z U]
      GradedGerm.Section (E := E) Z q U where
  toFun := applyBasis D q U hU
  invFun := ofChart D q U hU
  left_inv := ofChart_applyBasis D q U hU
  right_inv := applyBasis_ofChart D q U hU
  map_add' := (applyBasis D q U hU).map_add
  map_smul' := (applyBasis D q U hU).map_smul'

def coefficientEquiv (q : ℕ) (U : Opens Z) (hU : U ≤ D.region) :
    Section (E := E) Z q U ≃ₗ[Conormal.ScalarSection (E := E) Z U]
      Conormal.ScalarSection (E := E) Z U :=
  (chartEquiv D q U hU).trans (D.sectionFrame q U hU).symm

theorem coefficientEquiv_restrict (q : ℕ) {U V : Opens Z} (hV : V ≤ D.region) (h : U ≤ V)
    (s : Section (E := E) Z q V) :
    coefficientEquiv D q U (h.trans hV) (restriction Z q (homOfLE h) s) =
      Conormal.scalarRestriction Z (homOfLE h) (coefficientEquiv D q V hV s) := rfl

def principal (q : ℕ) (U : Opens Z) (hU : U ≤ D.region) :
    GradedGerm.Orders (E := E) Z q U →+ Section (E := E) Z q U :=
  (ofChart D q U hU).toAddMonoidHom.comp (GradedGerm.principalSection Z q U)

theorem principal_kernel (q : ℕ) (U : Opens Z) (hU : U ≤ D.region)
    (f : GradedGerm.Orders (E := E) Z q U) :
    principal D q U hU f = 0 ↔ RegionVectorOrder U (q + 1) f.val := by
  rw [← GradedGerm.principalSection_kernel Z q U f]
  change (chartEquiv D q U hU).symm _ = 0 ↔ _
  exact (chartEquiv D q U hU).symm.map_eq_zero_iff

theorem principal_restrict (q : ℕ) {U V : Opens Z} (hV : V ≤ D.region) (h : U ≤ V)
    (f : GradedGerm.Orders (E := E) Z q V) :
    principal D q U (h.trans hV) (restrictCoherentOrder h q f) =
      restriction Z q (homOfLE h) (principal D q V hV f) := rfl

theorem coefficientEquiv_principal (q : ℕ) (U : Opens Z) (hU : U ≤ D.region)
    (f : GradedGerm.Orders (E := E) Z q U) :
    coefficientEquiv D q U hU (principal D q U hU f) =
      D.coordinates q U hU (GradedGerm.principalSection Z q U f) := by
  change D.coordinates q U hU (applyBasis D q U hU (ofChart D q U hU _)) = _
  rw [applyBasis_ofChart]

end
end Ueda.TwistedGraded

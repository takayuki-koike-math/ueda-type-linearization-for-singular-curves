module
public import UedaTypeLinearization.Background.AnalyticFunctionSheaves
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import UedaTypeLinearization.Background.CartanCohomologyBridge

/-! The actual restriction morphism O_D → i_*O_Z. Its local surjectivity
is proved from local ambient representatives, without Cartan B. -/
@[expose] public section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff
namespace Ueda.AnalyticSheaf
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

instance sectionModule (D : Opens X) (Z : Set D) (U : Opens D) :
    Module (Section (E := E) D univ U) (Section (E := E) D Z U) :=
  Module.compHom _ (toSubset (E := E) D Z U)

def moduleRestriction (D : Opens X) (Z : Set D) {U V : Opens D} (i : U ⟶ V) :
    Section (E := E) D Z V →ₛₗ[restriction (E := E) D univ i] Section (E := E) D Z U where
  toFun := restriction D Z i
  map_add' := (restriction D Z i).map_add
  map_smul' _ _ := rfl

def modulePresheaf (D : Opens X) (Z : Set D) :
    PresheafOfModules (structureSheaf (E := E) D).obj where
  obj U := ModuleCat.of (Section (E := E) D univ U.unop) (Section (E := E) D Z U.unop)
  map {U V} i := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars (((structureSheaf (E := E) D).obj).map i).hom).obj
      (ModuleCat.of (Section (E := E) D univ V.unop) (Section (E := E) D Z V.unop)))
    { toFun := moduleRestriction D Z i.unop
      map_add' := (moduleRestriction D Z i.unop).map_add
      map_smul' := (moduleRestriction D Z i.unop).map_smul' }
  map_id _ := by ext s p h; rfl
  map_comp _ _ := by ext s p h; rfl

def moduleSheaf (D : Opens X) (Z : Set D) :
    SheafOfModules (structureSheaf (E := E) D) where
  val := modulePresheaf D Z
  isSheaf := by
    apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat)
      (X := TopCat.of D) (modulePresheaf (E := E) D Z).presheaf).mpr
    exact (typeSheaf (E := E) D Z).property

def restrictionLinear (D : Opens X) (Z : Set D) (U : Opens D) :
    Section (E := E) D univ U →ₗ[Section (E := E) D univ U] Section (E := E) D Z U where
  toFun := toSubset D Z U
  map_add' := (toSubset D Z U).map_add
  map_smul' _ _ := (toSubset D Z U).map_mul _ _

def restrictionMorphism (D : Opens X) (Z : Set D) :
    SheafOfModules.unit (structureSheaf (E := E) D) ⟶ moduleSheaf (E := E) D Z where
  val := {
    app := fun U => ModuleCat.ofHom
      (X := (SheafOfModules.unit (structureSheaf (E := E) D)).val.obj U)
      (Y := (moduleSheaf (E := E) D Z).val.obj U)
      (restrictionLinear D Z U.unop)
    naturality := fun _ => by ext s p h; rfl }

abbrev additiveRestriction (D : Opens X) (Z : Set D) :=
  (SheafOfModules.toSheaf (structureSheaf (E := E) D)).map (restrictionMorphism D Z)

theorem restriction_locallySurjective (D : Opens X) (Z : Set D) :
    TopCat.Presheaf.IsLocallySurjective (additiveRestriction (E := E) D Z).hom := by
  apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
  intro U t p hp
  obtain ⟨V, hpV, i, A, hA⟩ := t.property ⟨p, hp⟩
  refine ⟨V, i.le, ⟨ofRepresentative univ A, ?_⟩, hpV⟩
  exact Subtype.ext hA

instance additiveRestriction_epi (D : Opens X) (Z : Set D) :
    Epi (additiveRestriction (E := E) D Z) :=
  (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp (restriction_locallySurjective D Z)

instance restrictionMorphism_epi (D : Opens X) (Z : Set D) :
    Epi (restrictionMorphism (E := E) D Z) :=
  (SheafOfModules.toSheaf (structureSheaf (E := E) D)).epi_of_epi_map inferInstance

/-- The full vanishing ideal sheaf, as the categorical kernel of the
actual restriction morphism. Its sectionwise description is proved below. -/
def idealSheaf (D : Opens X) (Z : Set D) : SheafOfModules (structureSheaf (E := E) D) :=
  kernel (restrictionMorphism D Z)

def restrictionComplex (D : Opens X) (Z : Set D) :
    ShortComplex (TopCat.Sheaf AddCommGrpCat (TopCat.of D)) :=
  (ShortComplex.mk (kernel.ι (restrictionMorphism (E := E) D Z))
    (restrictionMorphism D Z) (kernel.condition _)).map
      (SheafOfModules.toSheaf (structureSheaf D))

theorem restrictionComplex_shortExact (D : Opens X) (Z : Set D) :
    (restrictionComplex (E := E) D Z).ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply ShortComplex.exact_of_f_is_kernel
    exact KernelFork.mapIsLimit _ (kernelIsKernel (restrictionMorphism D Z))
      (SheafOfModules.toSheaf (structureSheaf D))
  · dsimp [restrictionComplex]
    infer_instance
  · change Epi (additiveRestriction (E := E) D Z)
    infer_instance

theorem restriction_eq_zero_iff (D : Opens X) (Z : Set D) (U : Opens D)
    (s : Section (E := E) D univ U) :
    toSubset D Z U s = 0 ↔ ∀ p : U, ∀ hp : p.val ∈ Z, s.val p ⟨mem_univ _⟩ = 0 := by
  constructor
  · intro h p hp
    exact congrFun (congrFun (congrArg Subtype.val h) p) ⟨hp⟩
  · intro h
    apply Subtype.ext
    funext p hp
    exact h p hp.down

end
end Ueda.AnalyticSheaf

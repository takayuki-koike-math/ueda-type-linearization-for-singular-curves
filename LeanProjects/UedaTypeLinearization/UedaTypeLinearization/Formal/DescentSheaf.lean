module

public import UedaTypeLinearization.Formal.DescentRestriction
public import UedaTypeLinearization.Formal.SectionRingSheaf

/-! The sheaf of twisted formal sections and its actual module-sheaf trivialization. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Formal.Descent
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {E X R : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  (C : Set X) (W : R → Opens C)
  (t : ∀ r s, (SectionRing (E := E) C (W r ⊓ W s))ˣ)

def modulePresheaf : PresheafOfModules (sectionRingPresheaf (E := E) C) where
  obj U := ModuleCat.of (SectionRing (E := E) C U.unop) (Sections C W t U.unop)
  map {U V} i := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars ((sectionRingPresheaf (E := E) C).map i).hom).obj
      (ModuleCat.of (SectionRing (E := E) C V.unop) (Sections C W t V.unop)))
    { toFun := restrict C W t i.unop
      map_add' := (restrict C W t i.unop).map_add
      map_smul' := (restrict C W t i.unop).map_smul' }
  map_id _ := by ext f r n p; rfl
  map_comp _ _ := by ext f r n p; rfl

theorem modulePresheaf_isSheaf :
    TopCat.Presheaf.IsSheaf (X := TopCat.of C) (modulePresheaf C W t).presheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing
    (X := TopCat.of C) (modulePresheaf C W t).presheaf).mpr
  intro I U sf hc
  let Q (r : R) (i : I) : Opens C := U i ⊓ W r
  have hsub (r : R) (i : I) : Q r i ≤ (iSup U) ⊓ W r := inf_le_inf (le_iSup U i) le_rfl
  have hcover (r : R) (p : ((iSup U) ⊓ W r : Opens C)) : ∃ i, p.val ∈ Q r i := by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp p.property.1
    exact ⟨i, hi, p.property.2⟩
  have hmatch (r : R) : MatchingSections (E := E) C (Q r) (fun i => (sf i).val r) := by
    intro i j p hi hj n
    exact congrArg (fun f : Sections C W t (U i ⊓ U j) =>
      ((f.val r).val n).val ⟨p, ⟨hi.1, hj.1⟩, hi.2⟩) (hc i j)
  let g (r : R) : SectionRing (E := E) C ((iSup U) ⊓ W r) :=
    glueSectionRing (E := E) C _ (Q r) (hsub r) (hcover r) (fun i => (sf i).val r) (hmatch r)
  have hg (r : R) (i : I) :
      sectionRingRestriction (E := E) C (homOfLE (hsub r i)) (g r) = (sf i).val r :=
    glueSectionRing_restrict (E := E) C _ (Q r) (hsub r) (hcover r) _ (hmatch r) i
  have hgAt (r : R) (i : I) (p : C) (hi : p ∈ U i) (hr : p ∈ W r) (n : ℕ) :
      ((g r).val n).val ⟨p, (le_iSup U i) hi, hr⟩ =
        (((sf i).val r).val n).val ⟨p, hi, hr⟩ :=
    congrArg (fun a : SectionRing (E := E) C (Q r i) => (a.val n).val ⟨p, hi, hr⟩) (hg r i)
  have htwisted : TwistedFamily (E := E) C (onOpen C W (iSup U))
      (transitionOn C W t (iSup U)) g := by
    intro r s p hr hs n
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hr.1
    change unitJetAt (E := E) (t r s) n ⟨p, hr.2, hs.2⟩ *
      ((g r).val n).val ⟨p, hr⟩ = ((g s).val n).val ⟨p, hs⟩
    rw [hgAt r i p hi hr.2 n, hgAt s i p hi hs.2 n]
    exact (sf i).property r s p ⟨hi, hr.2⟩ ⟨hi, hs.2⟩ n
  let a : Sections C W t (iSup U) := ⟨g, htwisted⟩
  have ha : TopCat.Presheaf.IsGluing (X := TopCat.of C) (modulePresheaf C W t).presheaf U sf a := by
    intro i
    apply Subtype.ext
    funext r
    exact hg r i
  refine ⟨a, ha, ?_⟩
  intro b hb
  apply Subtype.ext
  funext r
  apply sectionRing_ext_of_cover (E := E) C _ (Q r) (hsub r) (hcover r)
  intro i
  exact (congrArg (fun f : Sections C W t (U i) => f.val r) (hb i)).trans (hg r i).symm

def moduleSheaf : SheafOfModules (sectionRingSheaf (E := E) C) where
  val := modulePresheaf C W t
  isSheaf := modulePresheaf_isSheaf C W t

variable (hcover : ∀ p : C, ∃ r, p ∈ W r)
  (u : ∀ r, (SectionRing (E := E) C (W r))ˣ)
  (hu : UnitDescentEquation (E := E) C W t u)

def modulePresheafIso :
    PresheafOfModules.unit (sectionRingPresheaf (E := E) C) ≅ modulePresheaf C W t :=
  PresheafOfModules.isoMk (fun U => (sectionEquiv C W t hcover u hu U.unop).toModuleIso)
    (by intro U V i; rfl)

def moduleSheafIso : SheafOfModules.unit (sectionRingSheaf (E := E) C) ≅ moduleSheaf C W t where
  hom := ⟨(modulePresheafIso C W t hcover u hu).hom⟩
  inv := ⟨(modulePresheafIso C W t hcover u hu).inv⟩
  hom_inv_id := by apply SheafOfModules.hom_ext; exact (modulePresheafIso C W t hcover u hu).hom_inv_id
  inv_hom_id := by apply SheafOfModules.hom_ext; exact (modulePresheafIso C W t hcover u hu).inv_hom_id

end
end Ueda.Formal.Descent

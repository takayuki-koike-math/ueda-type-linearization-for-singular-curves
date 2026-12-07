module

public import UedaTypeLinearization.OrdinaryGluing.CohomologySheaves


/-! A covering refinement preserves actual twisted ordinary sections. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.OrdinaryGluing.Descent
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option synthInstance.maxHeartbeats 200000
set_option Elab.async false
set_option maxHeartbeats 800000

structure Refinement {X R S : Type} [TopologicalSpace X]
    (C : Set X) (W : R → Opens C) (V : S → Opens C) where
  source : S → R
  subordinate : ∀ s, V s ≤ W (source s)
  covers : ∀ p : C, ∃ s, p ∈ V s

variable {X R S : Type}
  [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  {C : Set X} {W : R → Opens C} {V : S → Opens C}

namespace Refinement
variable (F : Refinement C W V)
  (t : ∀ r s, (SectionRing C (W r ⊓ W s))ˣ)

def transition (s k : S) : (SectionRing C (V s ⊓ V k))ˣ :=
  Units.map (sectionRingRestriction C
    (homOfLE (show V s ⊓ V k ≤ W (F.source s) ⊓ W (F.source k) from
      fun _ h => ⟨F.subordinate s h.1, F.subordinate k h.2⟩))).toMonoidHom
    (t (F.source s) (F.source k))

def linear (U : Opens C) : Sections C W t U →ₗ[SectionRing C U]
    Sections C V (F.transition t) U := by
  letI := familyModule C U (onOpen C W U) (fun _ => inf_le_left)
  letI := familyModule C U (onOpen C V U) (fun _ => inf_le_left)
  exact {
    toFun f := ⟨fun s => sectionRingRestriction C
      (homOfLE (show U ⊓ V s ≤ U ⊓ W (F.source s) from
        fun _ h => ⟨h.1, F.subordinate s h.2⟩)) (f.val (F.source s)), by
      intro s k p hs hk
      exact f.property (F.source s) (F.source k) p
       ⟨hs.1, F.subordinate s hs.2⟩ ⟨hk.1, F.subordinate k hk.2⟩ ⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

theorem linear_injective (U : Opens C) : Function.Injective (F.linear t U) := by
  intro f g he
  apply Subtype.ext
  funext r
  apply Subtype.ext
  funext p
  obtain ⟨s, hs⟩ := F.covers p.val
  have hp := congrArg (fun h : Sections C V (F.transition t) U =>
    (h.val s).val ⟨p.val, p.property.1, hs⟩) he
  have hf := f.property (F.source s) r p.val
   ⟨p.property.1, F.subordinate s hs⟩ p.property
  have hg := g.property (F.source s) r p.val
   ⟨p.property.1, F.subordinate s hs⟩ p.property
  exact hf.symm.trans ((congrArg
    (unitAt (t (F.source s) r)
     ⟨p.val, F.subordinate s hs, p.property.2⟩ * ·) hp).trans hg)

abbrev patch (F : Refinement C W V) (U : Opens C) (r : R) (s : S) : Opens C :=
  (U ⊓ W r) ⊓ V s

def patchCover (U : Opens C) (r : R) (p : (U ⊓ W r : Opens C)) :
    ∃ s, p.val ∈ F.patch U r s := by
  obtain ⟨s, hs⟩ := F.covers p.val
  exact ⟨s, p.property, hs⟩

def transported (U : Opens C) (f : Sections C V (F.transition t) U) (r : R) (s : S) :
    SectionRing C (F.patch U r s) :=
  sectionRingRestriction C
    (homOfLE (show F.patch U r s ≤ W (F.source s) ⊓ W r from
      fun _ h => ⟨F.subordinate s h.2, h.1.2⟩)) (t (F.source s) r).val *
  sectionRingRestriction C
    (homOfLE (show F.patch U r s ≤ U ⊓ V s from
      fun _ h => ⟨h.1.1, h.2⟩)) (f.val s)

variable (ht : CocycleLaw C W t)

include ht in
theorem transported_matching (U : Opens C) (f : Sections C V (F.transition t) U) (r : R) :
    MatchingSections C (F.patch U r) (F.transported t U f r) := by
  intro s k p hs hk
  have hcycle := ht (F.source s) (F.source k) r p
    (F.subordinate s hs.2) (F.subordinate k hk.2) hs.1.2
  have hf := f.property s k p ⟨hs.1.1, hs.2⟩ ⟨hk.1.1, hk.2⟩
  change unitAt (t (F.source s) r)
     ⟨p, F.subordinate s hs.2, hs.1.2⟩ *
      (f.val s).val ⟨p, hs.1.1, hs.2⟩ =
    unitAt (t (F.source k) r)
     ⟨p, F.subordinate k hk.2, hk.1.2⟩ *
      (f.val k).val ⟨p, hk.1.1, hk.2⟩
  rw [← hcycle, mul_comm (unitAt (t (F.source s) (F.source k))  _), mul_assoc]
  exact congrArg (unitAt (t (F.source k) r)  _ * ·) hf

def gluedCoefficient (U : Opens C) (f : Sections C V (F.transition t) U) (r : R) :
    SectionRing C (U ⊓ W r) :=
  glueSectionRing C (U ⊓ W r) (F.patch U r) (fun _ => inf_le_left)
    (F.patchCover U r) (F.transported t U f r) (F.transported_matching t ht U f r)

theorem gluedCoefficient_at (U : Opens C) (f : Sections C V (F.transition t) U)
    (r : R) (s : S) (p : C) (hU : p ∈ U) (hr : p ∈ W r) (hs : p ∈ V s)  :
    (F.gluedCoefficient t ht U f r).val ⟨p, hU, hr⟩ =
      unitAt (t (F.source s) r) ⟨p, F.subordinate s hs, hr⟩ *
        (f.val s).val ⟨p, hU, hs⟩ := by
  exact congrArg (fun a : SectionRing C (F.patch U r s) =>
    a.val ⟨p, ⟨hU, hr⟩, hs⟩)
    (glueSectionRing_restrict C (U ⊓ W r) (F.patch U r)
      (fun _ => inf_le_left) (F.patchCover U r) (F.transported t U f r)
      (F.transported_matching t ht U f r) s)

theorem gluedCoefficient_twisted (U : Opens C) (f : Sections C V (F.transition t) U) :
    TwistedFamily C (onOpen C W U) (transitionOn C W t U)
      (F.gluedCoefficient t ht U f) := by
  intro r k p hr hk
  obtain ⟨s, hs⟩ := F.covers p
  change unitAt (t r k) ⟨p, hr.2, hk.2⟩ *
      (F.gluedCoefficient t ht U f r).val ⟨p, hr⟩ =
    (F.gluedCoefficient t ht U f k).val ⟨p, hk⟩
  rw [F.gluedCoefficient_at t ht U f r s p hr.1 hr.2 hs,
    F.gluedCoefficient_at t ht U f k s p hk.1 hk.2 hs, ← mul_assoc,
    mul_comm (unitAt (t r k)  _),
    ht (F.source s) r k p (F.subordinate s hs) hr.2 hk.2]

def lift (U : Opens C) (f : Sections C V (F.transition t) U) : Sections C W t U :=
 ⟨F.gluedCoefficient t ht U f, F.gluedCoefficient_twisted t ht U f⟩

theorem linear_lift (U : Opens C) (f : Sections C V (F.transition t) U) :
    F.linear t U (F.lift t ht U f) = f := by
  apply Subtype.ext
  funext s
  apply Subtype.ext
  funext p
  change (F.gluedCoefficient t ht U f (F.source s)).val
   ⟨p.val, p.property.1, F.subordinate s p.property.2⟩ = (f.val s).val p
  rw [F.gluedCoefficient_at t ht U f (F.source s) s p.val p.property.1
    (F.subordinate s p.property.2) p.property.2,
    cocycle_diagonal C W t ht (F.source s) ⟨p.val, F.subordinate s p.property.2⟩, one_mul]

include ht in
theorem linear_bijective (U : Opens C) : Function.Bijective (F.linear t U) :=
 ⟨F.linear_injective t U, fun f => ⟨F.lift t ht U f, F.linear_lift t ht U f⟩⟩

end Refinement
end
end Ueda.OrdinaryGluing.Descent

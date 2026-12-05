module

public import UedaTypeLinearization.FormalCartierNormalAssembly

/-! A covering refinement preserves actual twisted formal sections. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Formal.Descent
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

structure Refinement {X R S : Type} [TopologicalSpace X]
    (C : Set X) (W : R → Opens C) (V : S → Opens C) where
  source : S → R
  subordinate : ∀ s, V s ≤ W (source s)
  covers : ∀ p : C, ∃ s, p ∈ V s

variable {E X R S : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {C : Set X} {W : R → Opens C} {V : S → Opens C}

namespace Refinement
variable (F : Refinement C W V)
  (t : ∀ r s, (SectionRing (E := E) C (W r ⊓ W s))ˣ)

def transition (s k : S) : (SectionRing (E := E) C (V s ⊓ V k))ˣ :=
  Units.map (sectionRingRestriction (E := E) C
    (homOfLE (show V s ⊓ V k ≤ W (F.source s) ⊓ W (F.source k) from
      fun _ h => ⟨F.subordinate s h.1, F.subordinate k h.2⟩))).toMonoidHom
    (t (F.source s) (F.source k))

def linear (U : Opens C) : Sections C W t U →ₗ[SectionRing (E := E) C U]
    Sections C V (F.transition t) U := by
  letI := familyModule (E := E) C U (onOpen C W U) (fun _ => inf_le_left)
  letI := familyModule (E := E) C U (onOpen C V U) (fun _ => inf_le_left)
  exact {
    toFun f := ⟨fun s => sectionRingRestriction (E := E) C
      (homOfLE (show U ⊓ V s ≤ U ⊓ W (F.source s) from
        fun _ h => ⟨h.1, F.subordinate s h.2⟩)) (f.val (F.source s)), by
      intro s k p hs hk n
      exact f.property (F.source s) (F.source k) p
        ⟨hs.1, F.subordinate s hs.2⟩ ⟨hk.1, F.subordinate k hk.2⟩ n⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

theorem linear_injective (U : Opens C) : Function.Injective (F.linear t U) := by
  intro f g he
  apply Subtype.ext
  funext r
  apply Subtype.ext
  funext n
  apply Subtype.ext
  funext p
  obtain ⟨s, hs⟩ := F.covers p.val
  have hp := congrArg (fun h : Sections C V (F.transition t) U =>
    ((h.val s).val n).val ⟨p.val, p.property.1, hs⟩) he
  have hf := f.property (F.source s) r p.val
    ⟨p.property.1, F.subordinate s hs⟩ p.property n
  have hg := g.property (F.source s) r p.val
    ⟨p.property.1, F.subordinate s hs⟩ p.property n
  exact hf.symm.trans ((congrArg
    (unitJetAt (E := E) (t (F.source s) r) n
      ⟨p.val, F.subordinate s hs, p.property.2⟩ * ·) hp).trans hg)

abbrev patch (F : Refinement C W V) (U : Opens C) (r : R) (s : S) : Opens C :=
  (U ⊓ W r) ⊓ V s

def patchCover (U : Opens C) (r : R) (p : (U ⊓ W r : Opens C)) :
    ∃ s, p.val ∈ F.patch U r s := by
  obtain ⟨s, hs⟩ := F.covers p.val
  exact ⟨s, p.property, hs⟩

def transported (U : Opens C) (f : Sections C V (F.transition t) U) (r : R) (s : S) :
    SectionRing (E := E) C (F.patch U r s) :=
  sectionRingRestriction (E := E) C
    (homOfLE (show F.patch U r s ≤ W (F.source s) ⊓ W r from
      fun _ h => ⟨F.subordinate s h.2, h.1.2⟩)) (t (F.source s) r).val *
  sectionRingRestriction (E := E) C
    (homOfLE (show F.patch U r s ≤ U ⊓ V s from
      fun _ h => ⟨h.1.1, h.2⟩)) (f.val s)

variable (ht : CocycleLaw C W t)

include ht in
theorem transported_matching (U : Opens C) (f : Sections C V (F.transition t) U) (r : R) :
    MatchingSections (E := E) C (F.patch U r) (F.transported t U f r) := by
  intro s k p hs hk n
  have hcycle := ht (F.source s) (F.source k) r p
    (F.subordinate s hs.2) (F.subordinate k hk.2) hs.1.2 n
  have hf := f.property s k p ⟨hs.1.1, hs.2⟩ ⟨hk.1.1, hk.2⟩ n
  change unitJetAt (E := E) (t (F.source s) r) n
      ⟨p, F.subordinate s hs.2, hs.1.2⟩ *
      ((f.val s).val n).val ⟨p, hs.1.1, hs.2⟩ =
    unitJetAt (E := E) (t (F.source k) r) n
      ⟨p, F.subordinate k hk.2, hk.1.2⟩ *
      ((f.val k).val n).val ⟨p, hk.1.1, hk.2⟩
  rw [← hcycle, mul_comm (unitJetAt (E := E) (t (F.source s) (F.source k)) n _), mul_assoc]
  exact congrArg (unitJetAt (E := E) (t (F.source k) r) n _ * ·) hf

def gluedCoefficient (U : Opens C) (f : Sections C V (F.transition t) U) (r : R) :
    SectionRing (E := E) C (U ⊓ W r) :=
  glueSectionRing (E := E) C (U ⊓ W r) (F.patch U r) (fun _ => inf_le_left)
    (F.patchCover U r) (F.transported t U f r) (F.transported_matching t ht U f r)

theorem gluedCoefficient_at (U : Opens C) (f : Sections C V (F.transition t) U)
    (r : R) (s : S) (p : C) (hU : p ∈ U) (hr : p ∈ W r) (hs : p ∈ V s) (n : ℕ) :
    ((F.gluedCoefficient t ht U f r).val n).val ⟨p, hU, hr⟩ =
      unitJetAt (E := E) (t (F.source s) r) n ⟨p, F.subordinate s hs, hr⟩ *
        ((f.val s).val n).val ⟨p, hU, hs⟩ := by
  exact congrArg (fun a : SectionRing (E := E) C (F.patch U r s) =>
    (a.val n).val ⟨p, ⟨hU, hr⟩, hs⟩)
    (glueSectionRing_restrict (E := E) C (U ⊓ W r) (F.patch U r)
      (fun _ => inf_le_left) (F.patchCover U r) (F.transported t U f r)
      (F.transported_matching t ht U f r) s)

theorem gluedCoefficient_twisted (U : Opens C) (f : Sections C V (F.transition t) U) :
    TwistedFamily (E := E) C (onOpen C W U) (transitionOn C W t U)
      (F.gluedCoefficient t ht U f) := by
  intro r k p hr hk n
  obtain ⟨s, hs⟩ := F.covers p
  change unitJetAt (E := E) (t r k) n ⟨p, hr.2, hk.2⟩ *
      ((F.gluedCoefficient t ht U f r).val n).val ⟨p, hr⟩ =
    ((F.gluedCoefficient t ht U f k).val n).val ⟨p, hk⟩
  rw [F.gluedCoefficient_at t ht U f r s p hr.1 hr.2 hs n,
    F.gluedCoefficient_at t ht U f k s p hk.1 hk.2 hs n, ← mul_assoc,
    mul_comm (unitJetAt (E := E) (t r k) n _),
    ht (F.source s) r k p (F.subordinate s hs) hr.2 hk.2 n]

def lift (U : Opens C) (f : Sections C V (F.transition t) U) : Sections C W t U :=
  ⟨F.gluedCoefficient t ht U f, F.gluedCoefficient_twisted t ht U f⟩

theorem linear_lift (U : Opens C) (f : Sections C V (F.transition t) U) :
    F.linear t U (F.lift t ht U f) = f := by
  apply Subtype.ext
  funext s
  apply Subtype.ext
  funext n
  apply Subtype.ext
  funext p
  change ((F.gluedCoefficient t ht U f (F.source s)).val n).val
    ⟨p.val, p.property.1, F.subordinate s p.property.2⟩ = ((f.val s).val n).val p
  rw [F.gluedCoefficient_at t ht U f (F.source s) s p.val p.property.1
    (F.subordinate s p.property.2) p.property.2 n,
    cocycle_diagonal C W t ht (F.source s) ⟨p.val, F.subordinate s p.property.2⟩ n, one_mul]

include ht in
theorem linear_bijective (U : Opens C) : Function.Bijective (F.linear t U) :=
  ⟨F.linear_injective t U, fun f => ⟨F.lift t ht U f, F.linear_lift t ht U f⟩⟩

end Refinement
end
end Ueda.Formal.Descent

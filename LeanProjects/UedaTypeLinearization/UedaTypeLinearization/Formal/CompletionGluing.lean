module

public import UedaTypeLinearization.FormalModuleAssembly

/-! Explicit unique gluing for the genuine formal completion sheaf.
Local representatives are required separately at each finite order;
no convergent representative for the whole tower is assumed. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {E X R : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  (C : Set X) (U : Opens C) (V : R → Opens C)
  (hsub : ∀ r, V r ≤ U) (hcover : ∀ p : U, ∃ r, p.val ∈ V r)

def MatchingSections (s : ∀ r, Completion (E := E) C (V r)) : Prop :=
  ∀ r t (p : C) (hr : p ∈ V r) (ht : p ∈ V t) n,
    ((s r).val n).val ⟨p, hr⟩ = ((s t).val n).val ⟨p, ht⟩

include hcover in
theorem completion_ext_of_cover (a b : Completion (E := E) C U)
    (he : ∀ r, completionRestriction (E := E) C (homOfLE (hsub r)) a =
      completionRestriction (E := E) C (homOfLE (hsub r)) b) : a = b := by
  apply Subtype.ext
  funext n
  apply Subtype.ext
  funext p
  obtain ⟨r, hr⟩ := hcover p
  exact congrArg (fun v : Completion (E := E) C (V r) => (v.val n).val ⟨p.val, hr⟩) (he r)

include hcover in
theorem existsUnique_completion_glue
    (s : ∀ r, Completion (E := E) C (V r)) (hs : MatchingSections C V s) :
    ∃! a : Completion (E := E) C U,
      ∀ r, completionRestriction (E := E) C (homOfLE (hsub r)) a = s r := by
  classical
  let pick (p : U) : R := Classical.choose (hcover p)
  have hpick (p : U) : p.val ∈ V (pick p) := Classical.choose_spec (hcover p)
  let f (p : U) (n : ℕ) : PointRing (E := E) C n p.val :=
    ((s (pick p)).val n).val ⟨p.val, hpick p⟩
  have hf : (towerLocal (E := E) C).pred f := by
    apply (towerLocal (E := E) C).locality
    intro p
    let r := pick p
    refine ⟨V r, hpick p, homOfLE (hsub r), ?_⟩
    have he : (fun q : V r => f ⟨q.val, hsub r q.property⟩) =
        (completionSectionEquiv C (V r) (s r)).val := by
      funext q n
      exact hs _ r q.val (hpick ⟨q.val, hsub r q.property⟩) q.property n
    change (towerLocal (E := E) C).pred (fun q : V r => f ⟨q.val, hsub r q.property⟩)
    rw [he]
    exact (completionSectionEquiv C (V r) (s r)).property
  let a : Completion (E := E) C U := (completionSectionEquiv C U).symm ⟨f, hf⟩
  have ha : ∀ r, completionRestriction (E := E) C (homOfLE (hsub r)) a = s r := by
    intro r
    apply Subtype.ext
    funext n
    apply Subtype.ext
    funext p
    exact hs _ r p.val (hpick ⟨p.val, hsub r p.property⟩) p.property n
  refine ⟨a, ha, ?_⟩
  intro b hb
  exact completion_ext_of_cover C U V hsub hcover b a (fun r => (hb r).trans (ha r).symm)

def glueCompletion (s : ∀ r, Completion (E := E) C (V r))
    (hs : MatchingSections C V s) : Completion (E := E) C U :=
  Classical.choose (existsUnique_completion_glue C U V hsub hcover s hs)

theorem glueCompletion_restrict (s : ∀ r, Completion (E := E) C (V r))
    (hs : MatchingSections C V s) (r : R) :
    completionRestriction (E := E) C (homOfLE (hsub r))
      (glueCompletion C U V hsub hcover s hs) = s r :=
  (Classical.choose_spec (existsUnique_completion_glue C U V hsub hcover s hs)).1 r

theorem restrictions_match (a : Completion (E := E) C U) :
    MatchingSections C V (fun r => completionRestriction (E := E) C (homOfLE (hsub r)) a) :=
  fun _ _ _ _ _ _ => rfl

end
end Ueda.Formal

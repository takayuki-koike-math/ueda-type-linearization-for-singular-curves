module

public import UedaTypeLinearization.Formal.Completion

/-! The inverse limit is a genuine sheaf of rings. Its local predicate
requires local representability separately at every finite order and
pointwise compatibility of the truncations. This does not require a
common analytic representative for the whole formal series. -/

@[expose] public section
open Set Filter TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

def towerLocal (C : Set X) :
    TopCat.LocalPredicate (X := TopCat.of C) (fun p => ∀ n, PointRing (E := E) C n p) where
  pred {U} s := (∀ n, (localPredicate (E := E) C n).pred (fun p : U => s p n)) ∧
    ∀ (p : U) (m n : ℕ) (h : m ≤ n), pointTruncate C h p.val (s p n) = s p m
  res i s hs := ⟨fun n => (localPredicate (E := E) C n).res i _ (hs.1 n),
    fun p m n h => hs.2 ⟨p.val, i.le p.property⟩ m n h⟩
  locality s hs := by
    constructor
    · intro n
      apply (localPredicate (E := E) C n).locality
      intro p
      obtain ⟨V, hp, i, h⟩ := hs p
      exact ⟨V, hp, i, h.1 n⟩
    · intro p m n h
      obtain ⟨V, hp, i, ht⟩ := hs p
      exact ht.2 ⟨p.val, hp⟩ m n h

def towerTypeSheaf (C : Set X) : TopCat.Sheaf (Type _) (TopCat.of C) :=
  TopCat.subsheafToTypes (towerLocal (E := E) C)

def towerSections (C : Set X) (U : Opens C) :
    Subring (∀ p : U, ∀ n, PointRing (E := E) C n p.val) where
  carrier := {s | (towerLocal (E := E) C).pred (U := U) s}
  zero_mem' := ⟨fun n => (sections (E := E) C n U).zero_mem, fun _ _ _ _ => map_zero _⟩
  one_mem' := ⟨fun n => (sections (E := E) C n U).one_mem, fun _ _ _ _ => map_one _⟩
  add_mem' := by
    intro a b ha hb
    refine ⟨fun n => local_add C n (ha.1 n) (hb.1 n), ?_⟩
    intro p m n h
    exact (map_add (pointTruncate C h p.val) (a p n) (b p n)).trans
      (congrArg₂ (· + ·) (ha.2 p m n h) (hb.2 p m n h))
  mul_mem' := by
    intro a b ha hb
    refine ⟨fun n => local_mul C n (ha.1 n) (hb.1 n), ?_⟩
    intro p m n h
    exact (map_mul (pointTruncate C h p.val) (a p n) (b p n)).trans
      (congrArg₂ (· * ·) (ha.2 p m n h) (hb.2 p m n h))
  neg_mem' := by
    intro a ha
    refine ⟨fun n => local_neg C n (ha.1 n), ?_⟩
    intro p m n h
    exact (map_neg (pointTruncate C h p.val) (a p n)).trans (congrArg Neg.neg (ha.2 p m n h))

abbrev TowerSection (C : Set X) (U : Opens C) := ↥(towerSections (E := E) C U)

def towerRestriction (C : Set X) {U V : Opens C} (i : U ⟶ V) :
    TowerSection (E := E) C V →+* TowerSection (E := E) C U where
  toFun a := ⟨fun p => a.val ⟨p.val, i.le p.property⟩, (towerLocal (E := E) C).res i a.val a.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def towerRingPresheaf (C : Set X) : (Opens C)ᵒᵖ ⥤ RingCat where
  obj U := RingCat.of (TowerSection (E := E) C U.unop)
  map i := RingCat.ofHom (towerRestriction C i.unop)
  map_id _ := by ext a p n; rfl
  map_comp _ _ := by ext a p n; rfl

def completionSheaf (C : Set X) : TopCat.Sheaf RingCat (TopCat.of C) :=
  ⟨towerRingPresheaf (E := E) C, by
    apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget RingCat)
      (X := TopCat.of C) (towerRingPresheaf (E := E) C)).mpr
    exact (towerTypeSheaf (E := E) C).property⟩

/-- The compatible-section ring used for formal frame changes is the
ring of sections of the genuine formal completion sheaf. -/
def completionSectionEquiv (C : Set X) (U : Opens C) :
    Completion (E := E) C U ≃+* TowerSection (E := E) C U where
  toFun s := ⟨fun p n => (s.val n).val p,
    ⟨fun n => (s.val n).property, fun p m n h =>
      congrArg (fun a : Section (E := E) C m U => a.val p) (s.property m n h)⟩⟩
  invFun t := ⟨fun n => ⟨fun p => t.val p n, t.property.1 n⟩, by
    intro m n h
    apply Subtype.ext
    funext p
    exact t.property.2 p m n h⟩
  left_inv s := by
    apply Subtype.ext
    funext n
    apply Subtype.ext
    funext p
    rfl
  right_inv t := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem completionSectionEquiv_restrict (C : Set X) {U V : Opens C} (i : U ⟶ V)
    (s : Completion (E := E) C V) :
    completionSectionEquiv C U (completionRestriction C i s) =
      towerRestriction C i (completionSectionEquiv C V s) := rfl

/-- Universal lifting property of the inverse-limit ring. -/
def completionLift (C : Set X) (U : Opens C) {A : Type*} [CommRing A]
    (f : ∀ n, A →+* Section (E := E) C n U)
    (hf : ∀ m n (h : m ≤ n) a, truncate C h U (f n a) = f m a) :
    A →+* Completion (E := E) C U where
  toFun a := ⟨fun n => f n a, fun m n h => hf m n h a⟩
  map_zero' := by apply Subtype.ext; funext n; exact map_zero _
  map_one' := by apply Subtype.ext; funext n; exact map_one _
  map_add' a b := by apply Subtype.ext; funext n; exact map_add _ _ _
  map_mul' a b := by apply Subtype.ext; funext n; exact map_mul _ _ _

theorem completionLift_unique (C : Set X) (U : Opens C) {A : Type*} [CommRing A]
    (f g : A →+* Completion (E := E) C U)
    (h : ∀ n, (project C U n).comp f = (project C U n).comp g) : f = g := by
  ext a n p
  exact congrArg (fun v : A →+* Section (E := E) C n U => (v a).val p) (h n)

end
end Ueda.Formal

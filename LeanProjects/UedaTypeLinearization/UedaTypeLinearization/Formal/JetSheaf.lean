module

public import UedaTypeLinearization.TorsionProperAssembly
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition

/-! Actual infinitesimal quotient sheaves: locally represented sections
of O_X,p / I_C,p^(n+1). The transition maps are quotient ring maps.
Local representability and sheaf gluing are proved, not assumed. -/

@[expose] public section
open Set Filter TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

abbrev PointRing (C : Set X) (n : ℕ) (p : C) :=
  ↥(HolomorphicAlong 𝓘(ℂ, E) ({(p : X)} : Set X)) ⧸
    centerStalkIdeal 𝓘(ℂ, E) C p ^ (n + 1)

abbrev Representative := Conormal.ScalarRepresentative (E := E) (X := X)

def representativeValue {C : Set X} {U : Opens C}
    (A : Representative (E := E) C U) (n : ℕ) (p : U) : PointRing (E := E) C n p.val :=
  Ideal.Quotient.mk _ (Main.scalarPointGerm A.domain A.isOpen A.func A.holomorphic p.val (A.contains p))

def prelocal (C : Set X) (n : ℕ) :
    TopCat.PrelocalPredicate (X := TopCat.of C) (PointRing (E := E) C n) where
  pred {U} s := ∃ A : Representative (E := E) C U, representativeValue A n = s
  res i s hs := by
    obtain ⟨A, rfl⟩ := hs
    exact ⟨A.restrict i, rfl⟩

def localPredicate (C : Set X) (n : ℕ) := (prelocal (E := E) C n).sheafify

def typeSheaf (C : Set X) (n : ℕ) : TopCat.Sheaf (Type _) (TopCat.of C) :=
  TopCat.subsheafToTypes (localPredicate (E := E) C n)

theorem local_add (C : Set X) (n : ℕ) {U : Opens C}
    {a b : ∀ p : U, PointRing (E := E) C n p.val}
    (ha : (localPredicate C n).pred a) (hb : (localPredicate C n).pred b) :
    (localPredicate C n).pred (a + b) := by
  apply (prelocal (E := E) C n).sheafify_inductionOn₂'
    (prelocal (E := E) C n) (prelocal (E := E) C n) (fun a b => a + b) ?_ ha hb
  intro U V a b ha hb
  obtain ⟨A, rfl⟩ := ha
  obtain ⟨B, rfl⟩ := hb
  refine ⟨A.add B, funext fun p => ?_⟩
  unfold representativeValue
  rw [← map_add]
  congr 1

theorem local_mul (C : Set X) (n : ℕ) {U : Opens C}
    {a b : ∀ p : U, PointRing (E := E) C n p.val}
    (ha : (localPredicate C n).pred a) (hb : (localPredicate C n).pred b) :
    (localPredicate C n).pred (a * b) := by
  apply (prelocal (E := E) C n).sheafify_inductionOn₂'
    (prelocal (E := E) C n) (prelocal (E := E) C n) (fun a b => a * b) ?_ ha hb
  intro U V a b ha hb
  obtain ⟨A, rfl⟩ := ha
  obtain ⟨B, rfl⟩ := hb
  refine ⟨A.mul B, funext fun p => ?_⟩
  unfold representativeValue
  rw [← map_mul]
  congr 1

theorem local_neg (C : Set X) (n : ℕ) {U : Opens C}
    {a : ∀ p : U, PointRing (E := E) C n p.val}
    (ha : (localPredicate C n).pred a) : (localPredicate C n).pred (-a) := by
  apply (prelocal (E := E) C n).sheafify_inductionOn' (fun a => -a) ?_ ha
  intro U a ha
  obtain ⟨A, rfl⟩ := ha
  refine ⟨A.neg, funext fun p => ?_⟩
  unfold representativeValue
  rw [← map_neg]
  congr 1

def sections (C : Set X) (n : ℕ) (U : Opens C) :
    Subring (∀ p : U, PointRing (E := E) C n p.val) where
  carrier := {s | (localPredicate (E := E) C n).pred (U := U) s}
  zero_mem' := by
    apply TopCat.PrelocalPredicate.sheafifyOf (P := prelocal (E := E) C n)
    refine ⟨Conormal.ScalarRepresentative.const C U 0, funext fun p => ?_⟩
    change Ideal.Quotient.mk _ _ = 0
    rw [← map_zero (Ideal.Quotient.mk _)]
    congr 1
  one_mem' := by
    apply TopCat.PrelocalPredicate.sheafifyOf (P := prelocal (E := E) C n)
    refine ⟨Conormal.ScalarRepresentative.const C U 1, funext fun p => ?_⟩
    change Ideal.Quotient.mk _ _ = 1
    rw [← map_one (Ideal.Quotient.mk _)]
    congr 1
  add_mem' := local_add C n
  mul_mem' := local_mul C n
  neg_mem' := local_neg C n

abbrev Section (C : Set X) (n : ℕ) (U : Opens C) := ↥(sections (E := E) C n U)

def representativeSection {C : Set X} {U : Opens C}
    (A : Representative (E := E) C U) (n : ℕ) : Section (E := E) C n U :=
  ⟨representativeValue A n, TopCat.PrelocalPredicate.sheafifyOf (P := prelocal (E := E) C n) ⟨A, rfl⟩⟩

def restriction (C : Set X) (n : ℕ) {U V : Opens C} (i : U ⟶ V) :
    Section (E := E) C n V →+* Section (E := E) C n U where
  toFun a := ⟨fun p => a.val ⟨p.val, i.le p.property⟩,
    (localPredicate (E := E) C n).res i a.val a.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def evaluation (C : Set X) (n : ℕ) (U : Opens C) (p : U) :
    Section (E := E) C n U →+* PointRing (E := E) C n p.val where
  toFun a := a.val p
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def ringPresheaf (C : Set X) (n : ℕ) : (Opens C)ᵒᵖ ⥤ RingCat where
  obj U := RingCat.of (Section (E := E) C n U.unop)
  map i := RingCat.ofHom (restriction C n i.unop)
  map_id _ := by ext a p; rfl
  map_comp _ _ := by ext a p; rfl

def ringSheaf (C : Set X) (n : ℕ) : TopCat.Sheaf RingCat (TopCat.of C) :=
  ⟨ringPresheaf (E := E) C n, by
    apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget RingCat)
      (X := TopCat.of C) (ringPresheaf (E := E) C n)).mpr
    exact (typeSheaf (E := E) C n).property⟩

structure NearRepresentative {C : Set X} {n : ℕ} {U : Opens C}
    (s : Section (E := E) C n U) (p : U) where
  domain : Set X
  isOpen : IsOpen domain
  point_mem : (p.val : X) ∈ domain
  trace_subset : ∀ x (hx : x ∈ C ∩ domain), (⟨x, hx.1⟩ : C) ∈ U
  func : X → ℂ
  holomorphic : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ func domain
  represents : ∀ x (hx : x ∈ C ∩ domain),
    Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, E) C x ^ (n + 1))
      (Main.scalarPointGerm domain isOpen func holomorphic x hx.2) =
        s.val ⟨⟨x, hx.1⟩, trace_subset x hx⟩

theorem Section.exists_nearRepresentative {C : Set X} {n : ℕ} {U : Opens C}
    (s : Section (E := E) C n U) (p : U) : Nonempty (NearRepresentative s p) := by
  obtain ⟨T, hpT, i, A, hA⟩ := s.property p
  obtain ⟨W, hW, hTW⟩ := isOpen_induced_iff.mp T.isOpen
  have hpW : (p.val : X) ∈ W := by
    change p.val ∈ Subtype.val ⁻¹' W
    rw [hTW]
    exact hpT
  have htrace : ∀ x (hx : x ∈ C ∩ (W ∩ A.domain)), (⟨x, hx.1⟩ : C) ∈ T := by
    intro x hx
    change (⟨x, hx.1⟩ : C) ∈ (T : Set C)
    rw [← hTW]
    exact hx.2.1
  exact ⟨{
    domain := W ∩ A.domain
    isOpen := hW.inter A.isOpen
    point_mem := ⟨hpW, A.contains ⟨p.val, hpT⟩⟩
    trace_subset := fun x hx => i.le (htrace x hx)
    func := A.func
    holomorphic := A.holomorphic.mono inter_subset_right
    represents := fun x hx => congrFun hA ⟨⟨x, hx.1⟩, htrace x hx⟩
  }⟩

def pointTruncate (C : Set X) {m n : ℕ} (h : m ≤ n) (p : C) :
    PointRing (E := E) C n p →+* PointRing (E := E) C m p :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.add_le_add_right h 1))

@[simp] theorem pointTruncate_mk (C : Set X) {m n : ℕ} (h : m ≤ n) (p : C)
    (f : HolomorphicAlong 𝓘(ℂ, E) ({(p : X)} : Set X)) :
    pointTruncate C h p (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ f := rfl

def truncate (C : Set X) {m n : ℕ} (h : m ≤ n) (U : Opens C) :
    Section (E := E) C n U →+* Section (E := E) C m U where
  toFun a := ⟨fun p => pointTruncate C h p.val (a.val p), by
    intro p
    obtain ⟨V, hpV, i, A, hA⟩ := a.property p
    refine ⟨V, hpV, i, A, ?_⟩
    funext q
    exact (congrArg (pointTruncate C h q.val) (congrFun hA q)).symm.symm⟩
  map_zero' := by ext p; exact map_zero _
  map_one' := by ext p; exact map_one _
  map_add' a b := by ext p; exact map_add _ _ _
  map_mul' a b := by ext p; exact map_mul _ _ _

@[simp] theorem truncate_representative {C : Set X} {m n : ℕ} (h : m ≤ n)
    {U : Opens C} (A : Representative (E := E) C U) :
    truncate C h U (representativeSection A n) = representativeSection A m := rfl

theorem truncate_refl (C : Set X) (n : ℕ) (U : Opens C)
    (s : Section (E := E) C n U) : truncate C le_rfl U s = s := by
  apply Subtype.ext
  funext p
  change pointTruncate C le_rfl p.val (s.val p) = s.val p
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (s.val p)
  rw [← hf]
  rfl

theorem truncate_comp (C : Set X) {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n)
    (U : Opens C) (s : Section (E := E) C n U) :
    truncate C hlm U (truncate C hmn U s) = truncate C (hlm.trans hmn) U s := by
  apply Subtype.ext
  funext p
  change pointTruncate C hlm p.val (pointTruncate C hmn p.val (s.val p)) =
    pointTruncate C (hlm.trans hmn) p.val (s.val p)
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (s.val p)
  rw [← hf]
  rfl

end
end Ueda.Formal



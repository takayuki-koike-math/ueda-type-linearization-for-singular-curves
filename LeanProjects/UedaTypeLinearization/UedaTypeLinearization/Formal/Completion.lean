module

public import UedaTypeLinearization.Formal.JetSheaf

/-! Compatible sections of all actual infinitesimal quotient sheaves.
The inverse limit is a subring of the product. A formal comparison uses
units in that ring, not unrelated finite-order witnesses. -/

@[expose] public section
open Set Filter TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

def completionRing (C : Set X) (U : Opens C) :
    Subring (∀ n, Section (E := E) C n U) where
  carrier := {s | ∀ m n (h : m ≤ n), truncate C h U (s n) = s m}
  zero_mem' := fun _ _ _ => map_zero _
  one_mem' := fun _ _ _ => map_one _
  add_mem' := by
    intro a b ha hb m n h
    exact (map_add (truncate C h U) (a n) (b n)).trans (congrArg₂ (· + ·) (ha m n h) (hb m n h))
  mul_mem' := by
    intro a b ha hb m n h
    exact (map_mul (truncate C h U) (a n) (b n)).trans (congrArg₂ (· * ·) (ha m n h) (hb m n h))
  neg_mem' := by
    intro a ha m n h
    exact (map_neg (truncate C h U) (a n)).trans (congrArg Neg.neg (ha m n h))

abbrev Completion (C : Set X) (U : Opens C) := ↥(completionRing (E := E) C U)

def project (C : Set X) (U : Opens C) (n : ℕ) :
    Completion (E := E) C U →+* Section (E := E) C n U where
  toFun s := s.val n
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def unitJetAt {C : Set X} {U : Opens C} (u : (Completion (E := E) C U)ˣ)
    (n : ℕ) (p : U) : PointRing (E := E) C n p.val :=
  (project C U n u.val).val p

theorem project_compatible (C : Set X) (U : Opens C) (s : Completion (E := E) C U)
    {m n : ℕ} (h : m ≤ n) : truncate C h U (project C U n s) = project C U m s :=
  s.property m n h

def completionRestriction (C : Set X) {U V : Opens C} (i : U ⟶ V) :
    Completion (E := E) C V →+* Completion (E := E) C U where
  toFun s := ⟨fun n => restriction C n i (s.val n), by
    intro m n h
    apply Subtype.ext
    funext p
    exact congrArg (fun a : Section (E := E) C m V => a.val ⟨p.val, i.le p.property⟩)
      (s.property m n h)⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def representedCompletion {C : Set X} {U : Opens C}
    (A : Representative (E := E) C U) : Completion (E := E) C U :=
  ⟨fun n => representativeSection A n, fun _ _ _ => rfl⟩

def functionRepresentative (C W : Set X) (hW : IsOpen W) (f : X → ℂ)
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f W) :
    Representative (E := E) C (Conormal.centerOpen C W hW) where
  domain := W
  isOpen := hW
  contains p := p.property
  func := f
  holomorphic := hf

def functionJet (C W : Set X) (hW : IsOpen W) (f : X → ℂ)
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f W) (n : ℕ) :
    Section (E := E) C n (Conormal.centerOpen C W hW) :=
  representativeSection (functionRepresentative C W hW f hf) n

def functionCompletion (C W : Set X) (hW : IsOpen W) (f : X → ℂ)
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f W) :
    Completion (E := E) C (Conormal.centerOpen C W hW) :=
  representedCompletion (functionRepresentative C W hW f hf)

theorem functionCompletion_mul (C W : Set X) (hW : IsOpen W) (f g : X → ℂ)
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f W)
    (hg : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ g W) :
    functionCompletion C W hW (fun x => f x * g x) (hf.mul hg) =
      functionCompletion C W hW f hf * functionCompletion C W hW g hg := by
  apply Subtype.ext
  funext n
  apply Subtype.ext
  funext p
  change Ideal.Quotient.mk _ (Main.scalarPointGerm W hW _ _ _ _) =
    Ideal.Quotient.mk _ _ * Ideal.Quotient.mk _ _
  rw [← map_mul]
  congr 1

theorem functionCompletion_one (C W : Set X) (hW : IsOpen W) :
    functionCompletion (E := E) C W hW (fun _ => 1) contMDiffOn_const = 1 := by
  apply Subtype.ext
  funext n
  apply Subtype.ext
  funext p
  exact map_one (Ideal.Quotient.mk _)

theorem functionCompletion_congr (C W : Set X) (hW : IsOpen W) (f g : X → ℂ)
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f W)
    (hg : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ g W) (he : EqOn f g W) :
    functionCompletion C W hW f hf = functionCompletion C W hW g hg := by
  apply Subtype.ext
  funext n
  apply Subtype.ext
  funext p
  apply congrArg (Ideal.Quotient.mk _)
  apply Main.scalarPointGerm_eq_of_eventuallyEq
  filter_upwards [hW.mem_nhds p.property] with x hx
  exact he hx

def functionUnit (C W : Set X) (hW : IsOpen W) (f : X → ℂ)
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f W) (hne : ∀ x ∈ W, f x ≠ 0) :
    (Completion (E := E) C (Conormal.centerOpen C W hW))ˣ where
  val := functionCompletion C W hW f hf
  inv := functionCompletion C W hW (fun x => (f x)⁻¹) (hf.inv₀ hne)
  val_inv := by
    rw [← functionCompletion_mul]
    exact (functionCompletion_congr C W hW _ _ _ contMDiffOn_const
      (fun x hx => mul_inv_cancel₀ (hne x hx))).trans (functionCompletion_one C W hW)
  inv_val := by
    rw [← functionCompletion_mul]
    exact (functionCompletion_congr C W hW _ _ _ contMDiffOn_const
      (fun x hx => inv_mul_cancel₀ (hne x hx))).trans (functionCompletion_one C W hW)

end

end Ueda.Formal


module

public import UedaTypeLinearization.Ordinary.OrdinaryPicardBackground
public import Mathlib.GroupTheory.OrderOfElement

/-! Compact reduced norm rigidity proves the ordinary Picard comparison
injective. Tensor torsion, every annihilating exponent and exact order agree. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Ordinary.PicardTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option Elab.async false
variable {X Λ : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  {C : Set X} (P : PicardTheory C)
  (hmax : Background.CompactReducedNormRigidity X)
  (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
  (V : Λ → Set X) (hV : ∀ a, IsOpen (V a)) (hc : C ⊆ ⋃ a, V a)

include hmax hC hcompact in
theorem flat_eq_one_iff (x : Flat.Class (fun a => (Subtype.val : C → X) ⁻¹' V a)) :
    letI := P.group
    P.flat Λ V hV hc x = 1 ↔ x = 1 := by
  letI := P.group
  constructor
  · refine Quotient.inductionOn x ?_
    intro t ht
    obtain ⟨M, T, rfl⟩ := P.flat_exists Λ V hV hc t
    have he : T.picardClass = classOf C (unitLine C) :=
      (P.flat_represents Λ V hV M T).symm.trans (ht.trans P.unit.symm)
    obtain ⟨e⟩ := (class_eq_iff_iso C T.lineSheaf (unitLine C)).mp he
    exact T.flat_class_eq_one_of_sheaf_iso e hmax hC hcompact
  · rintro rfl
    exact map_one _

include hmax hC hcompact in
theorem flat_injective : Function.Injective (P.flat Λ V hV hc) := by
  letI := P.group
  intro x y he
  apply div_eq_one.mp
  apply (P.flat_eq_one_iff hmax hC hcompact V hV hc (x / y)).mp
  rw [map_div, he]
  exact div_eq_one.mpr rfl

include hmax hC hcompact in
theorem toUnitary_injective : Function.Injective (P.toUnitary V hV hc) := by
  intro x y he
  exact P.flat_injective hmax hC hcompact V hV hc (congrArg Subtype.val he)

include hmax hC hcompact in
theorem flat_pow_eq_one_iff (x : Flat.Class (fun a => (Subtype.val : C → X) ⁻¹' V a)) (m : ℕ) :
    letI := P.group
    (P.flat Λ V hV hc x) ^ m = 1 ↔ x ^ m = 1 := by
  letI := P.group
  rw [← map_pow]
  exact P.flat_eq_one_iff hmax hC hcompact V hV hc (x ^ m)

include hmax hC hcompact in
theorem flat_order (x : Flat.Class (fun a => (Subtype.val : C → X) ⁻¹' V a)) :
    letI := P.group
    orderOf (P.flat Λ V hV hc x) = orderOf x := by
  letI := P.group
  exact orderOf_injective _ (P.flat_injective hmax hC hcompact V hV hc) x

include hmax hC hcompact in
theorem flat_torsion_iff (x : Flat.Class (fun a => (Subtype.val : C → X) ⁻¹' V a)) :
    letI := P.group
    IsOfFinOrder (P.flat Λ V hV hc x) ↔ IsOfFinOrder x := by
  letI := P.group
  exact (P.flat_injective hmax hC hcompact V hV hc).isOfFinOrder_iff

variable {V hV hc} {M : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C)}
  (T : Conormal.UnitarySheafPresentation C V hV M)

include hmax hC hcompact in
theorem presentation_pow_iff (m : ℕ) :
    letI := P.group
    T.picardClass ^ m = 1 ↔ (Flat.classOf _ T.transition) ^ m = 1 := by
  letI := P.group
  rw [← P.flat_represents Λ V hV M T]
  exact P.flat_pow_eq_one_iff hmax hC hcompact V hV T.covers _ m

include hmax hC hcompact in
theorem presentation_order :
    letI := P.group
    orderOf T.picardClass = orderOf (Flat.classOf _ T.transition) := by
  letI := P.group
  rw [← P.flat_represents Λ V hV M T]
  exact P.flat_order hmax hC hcompact V hV T.covers _

end
end Ueda.Ordinary.PicardTheory

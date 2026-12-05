module

public import UedaTypeLinearization.Background.FlatNeighborhoodExtension

/-! Extend the prescribed flat conormal framing from C, transport its
actual frames by restriction, and preserve the original class hypotheses.
Only the ordinary topological cocycle-extension step is a background
premise. All frame, class, torsion and metric comparisons are proofs. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace Flat.NeighborhoodCocycleExtension
variable {X Λ R : Type} [TopologicalSpace X]
  {C : Set X} {V : Λ → Set X}
  {t : Flat.Cocycle (fun a => (Subtype.val : C → X) ⁻¹' V a)}
  (H : Flat.NeighborhoodCocycleExtension C V t R)

def centerRefinement : Flat.Refinement (fun a => (Subtype.val : C → X) ⁻¹' V a)
    (fun r => (Subtype.val : C → X) ⁻¹' H.domain r) where
  map := id
  continuous := continuous_id
  index := H.source
  subordinate r _ hx := H.subordinate r hx

theorem pull_cocycle : H.centerRefinement.pull _ _ t = H.transition.onCenter H.domain C := by
  apply Subtype.ext
  funext r s
  apply LocallyConstant.ext
  intro x
  apply Circle.ext
  have he := H.agrees r s x.val x.property.1 x.property.2
  rw [H.transition.toComplex_on H.domain r s x.val x.property.1 x.property.2,
    t.toComplex_on _ (H.source r) (H.source s) x.val
      (H.subordinate r x.property.1) (H.subordinate s x.property.2)] at he
  exact he.symm

theorem class_injective : Function.Injective (H.centerRefinement.pullClass _ _) := by
  apply H.centerRefinement.pullClass_injective _ _ (Homeomorph.refl C) (fun _ => rfl)
    (fun r => (H.isOpen r).preimage continuous_subtypeVal)
  intro x
  obtain ⟨r, hr⟩ := mem_iUnion.mp (H.covers x.property)
  exact ⟨r, hr⟩

theorem pull_normal_class :
    H.centerRefinement.pullClass _ _ (Flat.classOf _ t⁻¹) =
      Flat.classOf _ ((H.transition.onCenter H.domain C)⁻¹) := by
  change Flat.classOf _ (H.centerRefinement.pull _ _ t⁻¹) = _
  rw [map_inv, H.pull_cocycle]

theorem torsion_iff (m : ℕ) :
    (Flat.classOf _ t⁻¹) ^ m = 1 ↔
      (Flat.classOf _ ((H.transition.onCenter H.domain C)⁻¹)) ^ m = 1 := by
  constructor
  · intro ht
    have he := congrArg (H.centerRefinement.pullClass _ _) ht
    rwa [map_pow, map_one, H.pull_normal_class] at he
  · intro ht
    apply H.class_injective
    rwa [map_pow, map_one, H.pull_normal_class]

theorem class_distance_comparison
    (Q : Flat.EuclideanClassMetric (fun a => (Subtype.val : C → X) ⁻¹' V a))
    (S : Flat.EuclideanClassMetric (fun r => (Subtype.val : C → X) ⁻¹' H.domain r))
    (hLie : Background.FlatHomExponential) :
    letI := Q.metric
    letI := S.metric
    ∃ b : ℝ, 0 < b ∧ ∀ q, b * dist 1 q ≤ dist 1 (H.centerRefinement.pullClass _ _ q) := by
  letI := Q.metric
  letI := S.metric
  letI := Q.compact
  have hf : Continuous (H.centerRefinement.pullClass _ _) := by
    change @Continuous _ _ Q.metric.toUniformSpace.toTopologicalSpace
      S.metric.toUniformSpace.toTopologicalSpace _
    have hQ : Q.metric.toUniformSpace.toTopologicalSpace = Flat.classTopology _ := Q.natural_topology
    have hS : S.metric.toUniformSpace.toTopologicalSpace = Flat.classTopology _ := S.natural_topology
    rw [hQ, hS]
    exact H.centerRefinement.continuous_pullClass _ _
  obtain ⟨L⟩ := hLie C C Λ R _ _ Q S (H.centerRefinement.pullClass _ _) hf
  obtain ⟨b, B, hb, _, hlo, _⟩ := L.distance_comparison hf H.class_injective
  exact ⟨b, hb, hlo⟩

theorem diophantine_transport
    (Q : Flat.EuclideanClassMetric (fun a => (Subtype.val : C → X) ⁻¹' V a))
    (S : Flat.EuclideanClassMetric (fun r => (Subtype.val : C → X) ⁻¹' H.domain r))
    (hLie : Background.FlatHomExponential) (c alpha : ℝ) (hc : 0 < c)
    (hlower : letI := Q.metric
      ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ (-alpha) ≤ Main.powerDistance (Flat.classOf _ t⁻¹) n) :
    letI := S.metric
    ∃ c' : ℝ, 0 < c' ∧ ∀ n : ℕ, 0 < n → c' * (n : ℝ) ^ (-alpha) ≤
      Main.powerDistance (Flat.classOf _ ((H.transition.onCenter H.domain C)⁻¹)) n := by
  letI := Q.metric
  letI := S.metric
  obtain ⟨b, hb, hlo⟩ := H.class_distance_comparison Q S hLie
  refine ⟨b * c, mul_pos hb hc, ?_⟩
  intro n hn
  have he := hlo ((Flat.classOf _ t⁻¹) ^ n)
  rw [map_pow, H.pull_normal_class] at he
  apply le_trans _ he
  simpa only [mul_assoc, Main.powerDistance] using
    mul_le_mul_of_nonneg_left (hlower n hn) hb.le

end Flat.NeighborhoodCocycleExtension

namespace Conormal
variable {X Λ : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

/-- A flat framing on the centre alone. Its transition functions are
defined on C intersect V_a intersect V_b; no ambient extension is supplied. -/
structure CenterFlatFraming (C : Set X) (V : Λ → Set X) (hV : ∀ a, IsOpen (V a))
    (frames : ∀ a, Frame (E := ℂ × ℂ) C (centerOpen C (V a) (hV a))) where
  transition : Flat.Cocycle (fun a => (Subtype.val : C → X) ⁻¹' V a)
  frame : ∀ a b (x : C) (ha : (x : X) ∈ V a) (hb : (x : X) ∈ V b),
    (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C (x : X))
      (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(x : X)} : Set X)
        (transition.toComplex _ a b x))) • (frames b).atPoint ⟨x, hb⟩ 1 =
      (frames a).atPoint ⟨x, ha⟩ 1

namespace CenterFlatFraming
variable {C : Set X} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
  {frames : ∀ a, Frame (E := ℂ × ℂ) C (centerOpen C (V a) (hV a))}
  (F : CenterFlatFraming C V hV frames)

def normalClass : Flat.Class (fun a => (Subtype.val : C → X) ⁻¹' V a) :=
  Flat.classOf _ F.transition⁻¹

variable {R : Type} (H : Flat.NeighborhoodCocycleExtension C V F.transition R)

def extendedFrames (r : R) : Frame (E := ℂ × ℂ) C (centerOpen C (H.domain r) (H.isOpen r)) :=
  (frames (H.source r)).restrict (homOfLE (fun _ hx => H.subordinate r hx))

def extendedFraming : FlatFraming C H.domain H.isOpen (F.extendedFrames H) where
  transition := H.transition
  frame := by
    intro r s x hx
    change (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C x)
      (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({x} : Set X)
        (H.transition.toComplex H.domain r s x))) •
      (frames (H.source s)).atPoint ⟨⟨x, hx.1⟩, H.subordinate s hx.2.2⟩ 1 =
      (frames (H.source r)).atPoint ⟨⟨x, hx.1⟩, H.subordinate r hx.2.1⟩ 1
    rw [H.agrees r s ⟨x, hx.1⟩ hx.2.1 hx.2.2]
    exact F.frame (H.source r) (H.source s) ⟨x, hx.1⟩
      (H.subordinate r hx.2.1) (H.subordinate s hx.2.2)

theorem extended_normal_class : H.centerRefinement.pullClass _ _ F.normalClass =
    (F.extendedFraming H).normalClass := H.pull_normal_class

theorem extended_torsion_iff (m : ℕ) : F.normalClass ^ m = 1 ↔
    (F.extendedFraming H).normalClass ^ m = 1 := H.torsion_iff m

include F in
theorem exists_extension (hExtension : Background.SurfaceFlatNeighborhoodExtension X)
    (hC : Geometry.ReducedAnalyticCurve C) (hcompact : IsCompact C)
    (hcover : C ⊆ ⋃ a, V a) :
    ∃ (R : Type) (_ : Fintype R), Nonempty (Flat.NeighborhoodCocycleExtension C V F.transition R) :=
  hExtension C hC hcompact Λ V hV hcover F.transition

end CenterFlatFraming
end Conormal
end
end Ueda

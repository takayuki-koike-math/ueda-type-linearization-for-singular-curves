module

public import UedaTypeLinearization.CoverConstruction.ConormalFlatClass

/-! Actual restriction of the original ambient unitary cocycle to the
constructed cover. Class hypotheses therefore refer to the original
prescribed bundle, not to a new unrelated parameter chosen after the cover. -/

@[expose] public section
open Set
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Flat
variable {X Λ : Type} [TopologicalSpace X] (V : Λ → Set X)

theorem Cocycle.toComplex_locallyConstant (t : Cocycle V) (j k : Λ) :
    IsLocallyConstant (fun x : ↥(V j ∩ V k) => t.toComplex V j k x) := by
  have he : (fun x : ↥(V j ∩ V k) => t.toComplex V j k x) =
      (fun x : ↥(V j ∩ V k) => (t.val j k x : ℂ)) := by
    funext x
    exact t.toComplex_on V j k x x.property.1 x.property.2
  rw [he]
  exact (t.val j k).isLocallyConstant.comp ((↑) : Circle → ℂ)

theorem Cocycle.toComplex_law (t : Cocycle V) (j k l : Λ) (x : X)
    (hx : x ∈ V j ∩ V k ∩ V l) :
    t.toComplex V j k x * t.toComplex V k l x = t.toComplex V j l x := by
  rw [t.toComplex_on V j k x hx.1.1 hx.1.2,
    t.toComplex_on V k l x hx.1.2 hx.2, t.toComplex_on V j l x hx.1.1 hx.2,
    ← Circle.coe_mul, t.law V j k l x hx.1.1 hx.1.2 hx.2]

def centerRestriction (C : Set X) : Refinement V (fun j => (Subtype.val : C → X) ⁻¹' V j) where
  map := Subtype.val
  continuous := continuous_subtypeVal
  index := id
  subordinate _ _ hx := hx

def Cocycle.onCenter (C : Set X) (t : Cocycle V) :
    Cocycle (fun j => (Subtype.val : C → X) ⁻¹' V j) :=
  (centerRestriction V C).pull _ _ t

end Flat

namespace Geometry.FramedMixedCover
variable {X Λ J K : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  {C : Set X} {p : J → X} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
  {frames : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (V a) (hV a))}
  {A : Conormal.FramedAuxiliaryCover C p V hV frames K}
  (G : FramedMixedCover A)

def originalCenterRefinement :
    Flat.Refinement (fun a => (Subtype.val : C → X) ⁻¹' V a)
      (fun j => (Subtype.val : C → X) ⁻¹' G.domain j) where
  map := id
  continuous := continuous_id
  index := G.source
  subordinate j _ hx := G.subordinate j hx

theorem originalCenterRefinement_injective :
    Function.Injective (G.originalCenterRefinement.pullClass _ _) := by
  apply G.originalCenterRefinement.pullClass_injective _ _ (Homeomorph.refl C) (fun _ => rfl)
    (fun j => (G.isOpen j).preimage continuous_subtypeVal)
  intro x
  obtain ⟨j, hj⟩ := mem_iUnion.mp (G.covers x.property)
  exact ⟨j, hj⟩

theorem lawOfAmbientCocycle (t : Flat.Cocycle V) :
    CenterTransitionLaw G.domain (G.matrixTransition (t.toComplex V)) :=
  G.centerTransitionLaw (t.toComplex V) (t.toComplex_locallyConstant V) (t.toComplex_law V)

theorem pull_original_cocycle (t : Flat.Cocycle V) :
    G.originalCenterRefinement.pull _ _ (t.onCenter V C) =
      G.flatCocycle (t.toComplex V) (fun a b x _ => t.toComplex_unit V a b x)
        (G.lawOfAmbientCocycle t) := by
  apply Subtype.ext
  funext j k
  apply LocallyConstant.ext
  intro x
  apply Circle.ext
  change (t.val (G.source j) (G.source k) _ : ℂ) =
    t.toComplex V (G.source j) (G.source k) x.val.val
  exact (t.toComplex_on V _ _ _ (G.subordinate j x.property.1)
    (G.subordinate k x.property.2)).symm

theorem pull_original_normal_class (t : Flat.Cocycle V) :
    G.originalCenterRefinement.pullClass _ _ (Flat.classOf _ ((t.onCenter V C)⁻¹)) =
      G.normalFlatClass (t.toComplex V) (fun a b x _ => t.toComplex_unit V a b x)
        (G.lawOfAmbientCocycle t) := by
  change Flat.classOf _ (G.originalCenterRefinement.pull _ _ ((t.onCenter V C)⁻¹)) = _
  rw [map_inv, G.pull_original_cocycle]
  rfl

theorem original_class_distance_comparison
    (Q : Flat.EuclideanClassMetric (fun a => (Subtype.val : C → X) ⁻¹' V a))
    (R : Flat.EuclideanClassMetric (fun j => (Subtype.val : C → X) ⁻¹' G.domain j))
    (hLie : Background.FlatHomExponential) :
    letI := Q.metric
    letI := R.metric
    ∃ c : ℝ, 0 < c ∧ ∀ q,
      c * dist 1 q ≤ dist 1 (G.originalCenterRefinement.pullClass _ _ q) := by
  letI := Q.metric
  letI := R.metric
  letI := Q.compact
  have hf : Continuous (G.originalCenterRefinement.pullClass _ _) := by
    change @Continuous _ _ Q.metric.toUniformSpace.toTopologicalSpace
      R.metric.toUniformSpace.toTopologicalSpace _
    have hQ : Q.metric.toUniformSpace.toTopologicalSpace = Flat.classTopology _ := Q.natural_topology
    have hR : R.metric.toUniformSpace.toTopologicalSpace = Flat.classTopology _ := R.natural_topology
    rw [hQ, hR]
    exact G.originalCenterRefinement.continuous_pullClass _ _
  obtain ⟨L⟩ := hLie C C Λ G.Index _ _ Q R (G.originalCenterRefinement.pullClass _ _) hf
  obtain ⟨c, B, hc, _, hlo, _⟩ := L.distance_comparison hf G.originalCenterRefinement_injective
  exact ⟨c, hc, hlo⟩

theorem diophantine_on_constructed_cover (t : Flat.Cocycle V)
    (Q : Flat.EuclideanClassMetric (fun a => (Subtype.val : C → X) ⁻¹' V a))
    (R : Flat.EuclideanClassMetric (fun j => (Subtype.val : C → X) ⁻¹' G.domain j))
    (hLie : Background.FlatHomExponential) (c alpha : ℝ) (hc : 0 < c)
    (hlower : letI := Q.metric
      ∀ n : ℕ, 0 < n → c * (n : ℝ) ^ (-alpha) ≤
        Main.powerDistance (Flat.classOf _ ((t.onCenter V C)⁻¹)) n) :
    letI := R.metric
    ∃ c' : ℝ, 0 < c' ∧ ∀ n : ℕ, 0 < n → c' * (n : ℝ) ^ (-alpha) ≤
      Main.powerDistance
        (G.correctionClass (t.toComplex V) (fun a b x _ => t.toComplex_unit V a b x)
          (G.lawOfAmbientCocycle t)) n := by
  letI := Q.metric
  letI := R.metric
  obtain ⟨b, hb, hlo⟩ := G.original_class_distance_comparison Q R hLie
  refine ⟨b * c, mul_pos hb hc, ?_⟩
  intro n hn
  have h := hlo (Flat.classOf _ ((t.onCenter V C)⁻¹) ^ n)
  rw [map_pow, G.pull_original_normal_class t] at h
  apply le_trans _ h
  simpa only [mul_assoc, Main.powerDistance] using mul_le_mul_of_nonneg_left (hlower n hn) hb.le

end Geometry.FramedMixedCover
end
end Ueda

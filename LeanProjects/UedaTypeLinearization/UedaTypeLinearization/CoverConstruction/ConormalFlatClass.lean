module

public import UedaTypeLinearization.CoverConstruction.HolomorphicFlatComparison

/-! The inverse in the correction class is the actual dual-frame inverse.
The normal covector is the inverse of the prescribed conormal frame, as
a linear functional on the actual cotangent ideal module I/I^2. -/

@[expose] public section
open Set
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem dual_frame_transition {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (F G : R ≃ₗ[R] M) (a b : R) (hab : b * a = 1)
    (h : a • G 1 = F 1) : F.symm.toLinearMap = b • G.symm.toLinearMap := by
  apply LinearMap.ext
  intro v
  apply F.injective
  change F (F.symm v) = F (b • G.symm v)
  rw [F.apply_symm_apply, F.map_smul]
  have hv : F (G.symm v) = a • v := by
    calc
      F (G.symm v) = G.symm v • F 1 := by
        simpa only [smul_eq_mul, mul_one] using F.map_smul (G.symm v) (1 : R)
      _ = G.symm v • (a • G 1) := by rw [h]
      _ = a • (G.symm v • G 1) := smul_comm _ _ _
      _ = a • v := by rw [← G.map_smul]; simp
  rw [hv, smul_smul, hab, one_smul]

namespace Conormal
variable {X Λ : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
  {C : Set X} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
  (frames : ∀ a, Frame (E := ℂ × ℂ) C (centerOpen C (V a) (hV a)))

/-- This is a covector on the actual conormal stalk, hence the local normal
frame, rather than a renamed scalar cocycle. -/
def normalCovector (a : Λ) (x : C) (hx : x.val ∈ V a) :
    Module.Dual (PointRing (E := ℂ × ℂ) C x) (PointModule (E := ℂ × ℂ) C x) :=
  ((frames a).atPoint ⟨x, hx⟩).symm.toLinearMap

theorem normalCovector_transition (T : Λ → Λ → X → ℂ)
    (hunit : ∀ a b x, x ∈ V a ∩ V b → ‖T a b x‖ = 1)
    (hframe : ∀ a b x (hx : x ∈ C ∩ (V a ∩ V b)),
      (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C x)
        (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({x} : Set X) (T a b x))) •
          (frames b).atPoint ⟨⟨x, hx.1⟩, hx.2.2⟩ 1 =
        (frames a).atPoint ⟨⟨x, hx.1⟩, hx.2.1⟩ 1)
    (a b : Λ) (x : C) (ha : x.val ∈ V a) (hb : x.val ∈ V b) :
    normalCovector frames a x ha =
      (Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C x.val)
        (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({x.val} : Set X) ((T a b x.val)⁻¹))) •
      normalCovector frames b x hb := by
  have hn : T a b x.val ≠ 0 := by
    intro hz
    have hh := hunit a b x.val ⟨ha, hb⟩
    rw [hz, norm_zero] at hh
    exact zero_ne_one hh
  apply dual_frame_transition _ _ _ _ _ (hframe a b x.val ⟨x.property, ha, hb⟩)
  rw [← map_mul, ← map_mul, inv_mul_cancel₀ hn, map_one, map_one]

end Conormal

namespace Main
theorem powerDistance_inv_eq {H : Type*} [CommGroup H] [MetricSpace H]
    (hinvariant : ∀ a b c : H, dist (a * c) (b * c) = dist a b) (g : H) (n : ℕ) :
    powerDistance g⁻¹ n = powerDistance g n := by
  unfold powerDistance
  rw [inv_pow]
  have h := hinvariant (1 : H) (g ^ n)⁻¹ (g ^ n)
  simpa only [one_mul, inv_mul_cancel, dist_comm] using h.symm
end Main

namespace Geometry.FramedMixedCover
variable {X Λ J K : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  {C : Set X} {p : J → X} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
  {frames : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (V a) (hV a))}
  {A : Conormal.FramedAuxiliaryCover C p V hV frames K}
  (G : FramedMixedCover A) (T : Λ → Λ → X → ℂ)
  (hunit : ∀ a b x, x ∈ V a ∩ V b → ‖T a b x‖ = 1)
  (hT : CenterTransitionLaw G.domain (G.matrixTransition T))

/-- Frame convention: the conormal frame is e_j=t_jk e_k. -/
def conormalFlatClass : Flat.Class (fun j => (Subtype.val : C → X) ⁻¹' G.domain j) :=
  Flat.classOf _ (G.flatCocycle T hunit hT)

/-- The dual-frame class, whose meaning is certified by normalCovector_transition. -/
def normalFlatClass : Flat.Class (fun j => (Subtype.val : C → X) ⁻¹' G.domain j) :=
  Flat.classOf _ ((G.flatCocycle T hunit hT)⁻¹)

theorem normalFlatClass_eq_inverse :
    G.normalFlatClass T hunit hT = (G.conormalFlatClass T hunit hT)⁻¹ := by
  exact map_inv _ _

theorem correctionClass_eq_normal : G.correctionClass T hunit hT = G.normalFlatClass T hunit hT := rfl

theorem normal_torsion_iff_conormal (m : ℕ) :
    G.normalFlatClass T hunit hT ^ m = 1 ↔ G.conormalFlatClass T hunit hT ^ m = 1 := by
  rw [G.normalFlatClass_eq_inverse T hunit hT, inv_pow, inv_eq_one]

theorem normal_powerDistance_eq_conormal
    (Q : Flat.EuclideanClassMetric (fun j => (Subtype.val : C → X) ⁻¹' G.domain j)) (n : ℕ) :
    letI := Q.metric
    Main.powerDistance (G.normalFlatClass T hunit hT) n =
      Main.powerDistance (G.conormalFlatClass T hunit hT) n := by
  letI := Q.metric
  rw [G.normalFlatClass_eq_inverse T hunit hT]
  exact Main.powerDistance_inv_eq Q.invariant _ n

end Geometry.FramedMixedCover
end
end Ueda

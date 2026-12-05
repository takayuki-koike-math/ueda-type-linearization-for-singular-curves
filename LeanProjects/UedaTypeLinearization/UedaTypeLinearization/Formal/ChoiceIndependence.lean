module

public import UedaTypeLinearization.CenterFlatEntryAssembly

/-! Choice independence among the fully constructed linearization models.
The common condition is existence of a finite unitary defining system on
the curve, with no chosen framing or ambient cocycle as part of it.
The quantitative controls are explicit in these comparison theorems;
the torsion/Diophantine geometric constructions supply those controls. -/

@[expose] public section
open Set
open scoped Topology Manifold ContDiff
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {X J K : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J] [Fintype K]

theorem cartierTrivialization_iff_finiteFlat
    (P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1))
    (hthin : interior P.Z = ∅) (hmax : Background.CompactReducedNormRigidity X)
    (hC : Geometry.ReducedAnalyticCurve P.Z) (hadmissible : ∀ W, P.admissible W)
    (control : Main.SmallDivisorControl P.K P.D) :
    HasFormalCartierTrivialization P hthin ↔ Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X P.Z := by
  constructor
  · intro H
    obtain ⟨L⟩ := (cartierTrivialization_iff_linearized P hthin hmax hC hadmissible control).mp H
    exact L.hasFiniteFlatDefiningSystem
  · intro H
    exact (cartierTrivialization_iff_infiniteType P hthin hmax hC hadmissible control).mpr
      (P.infiniteType_of_finiteFlatDefiningSystem H hmax hC hthin hadmissible)

theorem cartierTrivialization_choice_independent
    (P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1))
    (Q : Main.PreparedCover (ℂ × ℂ) X K (Fin 1)) (hcenter : P.Z = Q.Z)
    (hp : interior P.Z = ∅) (hq : interior Q.Z = ∅)
    (hmax : Background.CompactReducedNormRigidity X)
    (hC : Geometry.ReducedAnalyticCurve P.Z)
    (hpa : ∀ W, P.admissible W) (hqa : ∀ W, Q.admissible W)
    (cp : Main.SmallDivisorControl P.K P.D) (cq : Main.SmallDivisorControl Q.K Q.D) :
    HasFormalCartierTrivialization P hp ↔ HasFormalCartierTrivialization Q hq := by
  have hCQ : Geometry.ReducedAnalyticCurve Q.Z := hcenter ▸ hC
  have hflat : Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X P.Z ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X Q.Z := by rw [hcenter]
  exact (cartierTrivialization_iff_finiteFlat P hp hmax hC hpa cp).trans
    (hflat.trans (cartierTrivialization_iff_finiteFlat Q hq hmax hCQ hqa cq).symm)

theorem infiniteType_choice_independent
    (P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1))
    (Q : Main.PreparedCover (ℂ × ℂ) X K (Fin 1)) (hcenter : P.Z = Q.Z)
    (hp : interior P.Z = ∅) (hq : interior Q.Z = ∅)
    (hmax : Background.CompactReducedNormRigidity X)
    (hC : Geometry.ReducedAnalyticCurve P.Z)
    (hpa : ∀ W, P.admissible W) (hqa : ∀ W, Q.admissible W)
    (cp : Main.SmallDivisorControl P.K P.D) (cq : Main.SmallDivisorControl Q.K Q.D) :
    P.InfiniteType ↔ Q.InfiniteType :=
  (cartierTrivialization_iff_infiniteType P hp hmax hC hpa cp).symm.trans
    ((cartierTrivialization_choice_independent P Q hcenter hp hq hmax hC hpa hqa cp cq).trans
      (cartierTrivialization_iff_infiniteType Q hq hmax (hcenter ▸ hC) hqa cq))

theorem linearized_exists_choice_independent
    (P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1))
    (Q : Main.PreparedCover (ℂ × ℂ) X K (Fin 1)) (hcenter : P.Z = Q.Z)
    (hp : interior P.Z = ∅) (hq : interior Q.Z = ∅)
    (hmax : Background.CompactReducedNormRigidity X)
    (hC : Geometry.ReducedAnalyticCurve P.Z)
    (hpa : ∀ W, P.admissible W) (hqa : ∀ W, Q.admissible W)
    (cp : Main.SmallDivisorControl P.K P.D) (cq : Main.SmallDivisorControl Q.K Q.D) :
    Nonempty (Main.LinearizedSystem P) ↔ Nonempty (Main.LinearizedSystem Q) :=
  (cartierTrivialization_iff_linearized P hp hmax hC hpa cp).symm.trans
    ((cartierTrivialization_choice_independent P Q hcenter hp hq hmax hC hpa hqa cp cq).trans
      (cartierTrivialization_iff_linearized Q hq hmax (hcenter ▸ hC) hqa cq))

end
end Ueda.Formal

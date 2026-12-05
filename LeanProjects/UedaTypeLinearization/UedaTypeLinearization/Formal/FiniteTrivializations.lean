module

public import UedaTypeLinearization.Formal.ChoiceIndependence

/-! Compactness makes a formal line-bundle trivializing cover finite.
The units remain sections of the actual complete sheaf; all jet orders
are retained by the same finite reindexing. -/

@[expose] public section
open Set
open scoped Topology Manifold ContDiff
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {X J R S : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  {P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1)} {hthin : interior P.Z = ∅}

def BundleTrivialization.reindex (H : BundleTrivialization P hthin R)
    (ρ : S → R) (hcover : P.Z ⊆ ⋃ s, H.domain (ρ s)) : BundleTrivialization P hthin S where
  domain s := H.domain (ρ s)
  isOpen s := H.isOpen (ρ s)
  source s := H.source (ρ s)
  subordinate s := H.subordinate (ρ s)
  covers := hcover
  coefficient s := H.coefficient (ρ s)
  equation n r s p := H.equation n (ρ r) (ρ s) p

theorem BundleTrivialization.exists_finite_reindex (H : BundleTrivialization P hthin R) :
    ∃ s : Finset R, Nonempty (BundleTrivialization P hthin ↥s) := by
  classical
  obtain ⟨s, hs⟩ := P.hZ.elim_finite_subcover H.domain H.isOpen H.covers
  refine ⟨s, ⟨H.reindex Subtype.val ?_⟩⟩
  intro x hx
  obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.mp (hs hx)
  exact mem_iUnion.mpr ⟨⟨r, hr⟩, hxr⟩

def HasFiniteFormalCartierTrivialization
    (P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1)) (hthin : interior P.Z = ∅) : Prop :=
  ∃ (R : Type) (_ : Fintype R), Nonempty (BundleTrivialization P hthin R)

theorem finiteCartier_iff_cartier
    (P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1)) (hthin : interior P.Z = ∅) :
    HasFiniteFormalCartierTrivialization P hthin ↔ HasFormalCartierTrivialization P hthin := by
  classical
  constructor
  · rintro ⟨R, _, hR⟩
    exact ⟨R, hR⟩
  · rintro ⟨R, ⟨H⟩⟩
    obtain ⟨s, hs⟩ := H.exists_finite_reindex
    exact ⟨↥s, inferInstance, hs⟩

theorem finiteCartier_iff_finiteFlat
    (P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1))
    (hthin : interior P.Z = ∅) (hmax : Background.CompactReducedNormRigidity X)
    (hC : Geometry.ReducedAnalyticCurve P.Z) (hadmissible : ∀ W, P.admissible W)
    (control : Main.SmallDivisorControl P.K P.D) :
    HasFiniteFormalCartierTrivialization P hthin ↔ Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X P.Z :=
  (finiteCartier_iff_cartier P hthin).trans
    (cartierTrivialization_iff_finiteFlat P hthin hmax hC hadmissible control)

theorem finiteCartier_choice_independent {K : Type} [Fintype K]
    (P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1))
    (Q : Main.PreparedCover (ℂ × ℂ) X K (Fin 1)) (hcenter : P.Z = Q.Z)
    (hp : interior P.Z = ∅) (hq : interior Q.Z = ∅)
    (hmax : Background.CompactReducedNormRigidity X)
    (hC : Geometry.ReducedAnalyticCurve P.Z)
    (hpa : ∀ W, P.admissible W) (hqa : ∀ W, Q.admissible W)
    (cp : Main.SmallDivisorControl P.K P.D) (cq : Main.SmallDivisorControl Q.K Q.D) :
    HasFiniteFormalCartierTrivialization P hp ↔ HasFiniteFormalCartierTrivialization Q hq :=
  (finiteCartier_iff_cartier P hp).trans
    ((cartierTrivialization_choice_independent P Q hcenter hp hq hmax hC hpa hqa cp cq).trans
      (finiteCartier_iff_cartier Q hq).symm)

end
end Ueda.Formal

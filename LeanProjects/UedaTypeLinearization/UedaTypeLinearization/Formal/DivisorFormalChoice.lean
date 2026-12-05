module

public import UedaTypeLinearization.Formal.DivisorFormalAtlas

/-! Independence of an ordinary divisor's formal class from all defining
functions and covers. The proof uses their union atlas and sheaf refinement. -/

@[expose] public section
open Set TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Main.ScalarDefiningCover
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option Elab.async false
open Ueda.Formal
variable {X J K : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] {C Ω Ψ : Set X}
  (D : ScalarDefiningCover (ℂ × ℂ) X J C Ω)
  (F : ScalarDefiningCover (ℂ × ℂ) X K C Ψ)

def unionAtlas : ScalarDefiningCover (ℂ × ℂ) X (J ⊕ K) C Set.univ where
  ambient_isOpen := isOpen_univ
  domain := Sum.elim D.domain F.domain
  isOpen j := by cases j with | inl j => exact D.isOpen j | inr k => exact F.isOpen k
  subordinate _ _ _ := mem_univ _
  covers p hp := by
    obtain ⟨j, hj⟩ := mem_iUnion.mp (D.covers hp)
    exact mem_iUnion.mpr ⟨Sum.inl j, hj⟩
  coord := Sum.elim D.coord F.coord
  holomorphic j := by cases j with | inl j => exact D.holomorphic j | inr k => exact F.holomorphic k
  zero_iff j := by cases j with | inl j => exact D.zero_iff j | inr k => exact F.zero_iff k
  generates j := by cases j with | inl j => exact D.generates j | inr k => exact F.generates k

def unionLeft : Descent.Refinement C (D.unionAtlas F).centerOpens D.centerOpens where
  source := Sum.inl
  subordinate _ := le_rfl
  covers := D.center_covers

def unionRight : Descent.Refinement C (D.unionAtlas F).centerOpens F.centerOpens where
  source := Sum.inr
  subordinate _ := le_rfl
  covers := F.center_covers

theorem unionLeft_cocycle (hthin : interior C = ∅) :
    (D.unionLeft F).pullCocycle ((D.unionAtlas F).cartierCocycle hthin) = D.cartierCocycle hthin := by
  apply Subtype.ext; funext j k
  apply Units.ext; apply Subtype.ext; funext n; apply Subtype.ext; funext p
  rfl

theorem unionRight_cocycle (hthin : interior C = ∅) :
    (D.unionRight F).pullCocycle ((D.unionAtlas F).cartierCocycle hthin) = F.cartierCocycle hthin := by
  apply Subtype.ext; funext j k
  apply Units.ext; apply Subtype.ext; funext n; apply Subtype.ext; funext p
  rfl

theorem cartierClass_independent (hthin : interior C = ∅) : D.cartierClass hthin = F.cartierClass hthin := by
  have hl : (D.unionAtlas F).cartierClass hthin = D.cartierClass hthin := by
    unfold cartierClass
    rw [Cech.toPicardHom_apply, Cech.toPicardHom_apply, ← D.unionLeft_cocycle F hthin]
    exact Quotient.sound ⟨(D.unionLeft F).sheafIso _ ((D.unionAtlas F).cartierCocycle hthin).property⟩
  have hr : (D.unionAtlas F).cartierClass hthin = F.cartierClass hthin := by
    unfold cartierClass
    rw [Cech.toPicardHom_apply, Cech.toPicardHom_apply, ← D.unionRight_cocycle F hthin]
    exact Quotient.sound ⟨(D.unionRight F).sheafIso _ ((D.unionAtlas F).cartierCocycle hthin).property⟩
  exact hl.symm.trans hr

end
end Ueda.Main.ScalarDefiningCover

namespace Ueda.Formal
open Set TopologicalSpace CategoryTheory
open scoped Topology Manifold ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X J : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  (P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1)) (hthin : interior P.Z = ∅)

theorem ordinary_cartierCocycle_prepared :
    P.scalarDefiningCover.cartierCocycle hthin = canonicalCartierCocycle P hthin := by
  apply Subtype.ext; funext j k
  apply Units.ext; apply Subtype.ext; funext n; apply Subtype.ext; funext p
  rfl

theorem ordinary_cartierClass_prepared :
    P.scalarDefiningCover.cartierClass hthin = cartierLineClass P hthin := by
  unfold Main.ScalarDefiningCover.cartierClass
  rw [ordinary_cartierCocycle_prepared, Cech.toPicardHom_apply]
  rfl

end
end Ueda.Formal

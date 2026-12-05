module
public import UedaTypeLinearization.Main.ManuscriptModelComparison

/-! The manuscript Theorem 1.1 with the ordinary normal bundle, its exact
Picard order, and an arbitrary unitary flat neighborhood extension. -/

@[expose] public section
open Set CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda.Manuscript
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option Elab.async false
open Geometry
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem theorem_1_1
    (B : ClassicalCoverFacts X)
    (hExtension : Background.SurfaceFlatNeighborhoodExtension X)
    (hNoeth : Background.SurfacePointNoetherian X)
    (hmax : Background.CompactReducedNormRigidity X)
    (hMontel : Background.SurfaceMontel X)
    (C : Set X) (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C) (hconn : IsConnected C)
    (Pic : Ordinary.PicardTheory C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : ManuscriptNormalPresentation C hC B.cartier B.reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ Pic.unitary)
    (hfinite : letI := Pic.group; IsOfFinOrder (Ordinary.manuscriptNormalClass A0))
    (L : Ordinary.ExtensionOf Pic (Ordinary.manuscriptNormalClass A0)) :
    letI := Pic.group
    let m := orderOf (Ordinary.manuscriptNormalClass A0)
    (InfiniteType C hC B.cartier B.reduced L.val ↔
      Main.HasFiniteRootUnityDefiningSystem (ℂ × ℂ) X C m) ∧
    (InfiniteType C hC B.cartier B.reduced L.val ↔
      Nonempty (Main.DivisorDiscMap (ℂ × ℂ) X C m)) ∧
    (InfiniteType C hC B.cartier B.reduced L.val ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C) := by
  letI := Pic.group
  obtain ⟨hm, Λ, V, hV, T, ht, horder, hmodel⟩ :=
    exists_exact_order_model_from_ordinary_picard B hExtension hNoeth hmax hMontel
      C hC hcompact hconn.nonempty Pic N A0 hflat hfinite
  letI : Fintype ↥(singularSet C) := singularFintype B.singularLocus hC hcompact
  obtain ⟨R, hR, H, s, A, G, hroot, hdisc, hflatOut⟩ := hmodel
  letI := hR
  let m := orderOf (Ordinary.manuscriptNormalClass A0)
  let F := recoveredCenterFraming B hC V hV T
  have hFt : F.normalClass ^ m = 1 :=
    (congrArg (fun x => x ^ m) (T.recovered_normal_class (Iso.refl _)
      (Conormal.classical_biduality C hC B.cartier B.reduced)
      (fun p : C => (B.cartier C hC p).some.toPrincipal))).trans ht
  let P := G.torsionPreparedFromFraming (F.extendedFraming H) hNoeth hmax hC hcompact
    hMontel m hm ((F.extended_torsion_iff H m).mp hFt)
  have hn : Formal.normalLineClass P = H.normalModel.formalClass :=
    Formal.normalLineClass_of_ambient_refinement P H.domain H.isOpen H.covers H.transition
      G.cover.source G.cover.subordinate (by intro j k p; rfl)
  have hL := constructed_extension_matches_arbitrary B hC V hV T Pic N A0 hmax hcompact H L
  have hi := infiniteType_iff_prepared B.cartier B.reduced P hC L.val
    G.cover.center_has_empty_interior (hn.trans hL)
  exact ⟨hi.trans hroot, hi.trans hdisc, hi.trans hflatOut⟩

end
end Ueda.Manuscript

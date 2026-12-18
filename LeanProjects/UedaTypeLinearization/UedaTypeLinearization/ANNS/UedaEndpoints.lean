module
public import UedaTypeLinearization.ANNS.UedaCartan
public import UedaTypeLinearization.ManuscriptNormalizationFoundationsAssembly

@[expose] public section

/-! Cartan B and both variants of Theorem 1.1. See UedaRiemann for Theorem 1.2. -/

open Set CategoryTheory
open scoped Topology Manifold ContDiff

theorem Ueda.Background.cartanTheoremB_from_anns :
    Ueda.Background.CartanTheoremB :=
  Oka.Stein.UedaBridge.cartanB

namespace Ueda.Manuscript
noncomputable section
open Geometry
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem surfaceCartanCore_from_anns (X : Type) [TopologicalSpace X]
    [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] :
    Geometry.SurfaceCartanCore X :=
  ⟨Ueda.Background.cartanTheoremB_from_anns⟩

theorem theorem_1_1_normalization_foundations_from_anns
    (C : Set X) (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C) (hconn : IsConnected C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : ManuscriptNormalPresentation C hC (surfaceCartanCore_from_anns X).cartier (surfaceCartanCore_from_anns X).reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ (OrdinaryGluing.ordinaryPicardTheory C).unitary)
    (hfinite : letI := (OrdinaryGluing.ordinaryPicardTheory C).group; IsOfFinOrder (Ordinary.manuscriptNormalClass A0)) :
    letI := (OrdinaryGluing.ordinaryPicardTheory C).group
    let m := orderOf (Ordinary.manuscriptNormalClass A0)
    (InfiniteTypeOfNormal C hC (surfaceCartanCore_from_anns X).cartier (surfaceCartanCore_from_anns X).reduced (OrdinaryGluing.ordinaryPicardTheory C) A0 ↔
      Main.HasFiniteRootUnityDefiningSystem (ℂ × ℂ) X C m) ∧
    (InfiniteTypeOfNormal C hC (surfaceCartanCore_from_anns X).cartier (surfaceCartanCore_from_anns X).reduced (OrdinaryGluing.ordinaryPicardTheory C) A0 ↔
      Nonempty (Main.DivisorDiscMap (ℂ × ℂ) X C m)) ∧
    (InfiniteTypeOfNormal C hC (surfaceCartanCore_from_anns X).cartier (surfaceCartanCore_from_anns X).reduced (OrdinaryGluing.ordinaryPicardTheory C) A0 ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C) :=
  theorem_1_1_normalization_foundations (surfaceCartanCore_from_anns X)
    C hC hcompact hconn N A0 hflat hfinite

theorem theorem_1_1_normalization_foundations_arbitrary_from_anns
    (C : Set X) (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C) (hconn : IsConnected C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : ManuscriptNormalPresentation C hC (surfaceCartanCore_from_anns X).cartier (surfaceCartanCore_from_anns X).reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ (OrdinaryGluing.ordinaryPicardTheory C).unitary)
    (hfinite : letI := (OrdinaryGluing.ordinaryPicardTheory C).group; IsOfFinOrder (Ordinary.manuscriptNormalClass A0))
    (L : Ordinary.ExtensionOf (OrdinaryGluing.ordinaryPicardTheory C) (Ordinary.manuscriptNormalClass A0)) :
    letI := (OrdinaryGluing.ordinaryPicardTheory C).group
    let m := orderOf (Ordinary.manuscriptNormalClass A0)
    (InfiniteType C hC (surfaceCartanCore_from_anns X).cartier (surfaceCartanCore_from_anns X).reduced L.val ↔
      Main.HasFiniteRootUnityDefiningSystem (ℂ × ℂ) X C m) ∧
    (InfiniteType C hC (surfaceCartanCore_from_anns X).cartier (surfaceCartanCore_from_anns X).reduced L.val ↔
      Nonempty (Main.DivisorDiscMap (ℂ × ℂ) X C m)) ∧
    (InfiniteType C hC (surfaceCartanCore_from_anns X).cartier (surfaceCartanCore_from_anns X).reduced L.val ↔
      Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C) :=
  theorem_1_1_normalization_foundations_arbitrary (surfaceCartanCore_from_anns X)
    C hC hcompact hconn N A0 hflat hfinite L

end
end Ueda.Manuscript

module

public import UedaTypeLinearization.Ordinary.OrdinaryTorsionEntry

/-! Ordinary manuscript normal-bundle hypotheses, with all analytic geometry
constructed as output. No prepared cover, coefficient solver or small-divisor
estimate is an input. LC unitary overlap functions are retained throughout. -/

@[expose] public section
open Set CategoryTheory
open scoped Topology Manifold ContDiff
namespace Ueda.Geometry
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option Elab.async false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem exists_exact_order_model_from_ordinary_picard
    (B : ClassicalCoverFacts X)
    (hExtension : Background.SurfaceFlatNeighborhoodExtension X)
    (hNoeth : Background.SurfacePointNoetherian X)
    (hmax : Background.CompactReducedNormRigidity X)
    (hMontel : Background.SurfaceMontel X)
    (C : Set X) (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C) (hne : C.Nonempty)
    (Pic : Ordinary.PicardTheory C)
    (N : SheafOfModules.{0} (Conormal.scalarRingSheaf (E := ℂ × ℂ) C))
    (A0 : ManuscriptNormalPresentation C hC B.cartier B.reduced N)
    (hflat : Ordinary.manuscriptNormalClass A0 ∈ Pic.unitary)
    (hfinite : letI := Pic.group; IsOfFinOrder (Ordinary.manuscriptNormalClass A0)) :
    letI := Pic.group
    let m := orderOf (Ordinary.manuscriptNormalClass A0)
    ∃ hm : 0 < m,
    ∃ (Λ : Type) (V : Λ → Set X) (hV : ∀ a, IsOpen (V a))
      (T : Conormal.UnitarySheafPresentation C V hV (Conormal.normalModuleSheaf (E := ℂ × ℂ) C))
      (ht : (Flat.classOf _ T.transition) ^ m = 1),
      (letI := Pic.group; orderOf (Flat.classOf _ T.transition) =
        orderOf (Ordinary.manuscriptNormalClass A0)) ∧
    let e := Iso.refl (Conormal.normalModuleSheaf (E := ℂ × ℂ) C)
    let D0 := fun p : C => (B.cartier C hC p).some.toPrincipal
    let hd := Conormal.classical_biduality C hC B.cartier B.reduced
    let Tc := T.recoveredPresentation e hd D0
    let F := Tc.centerFraming (Iso.refl _) D0
    letI : Fintype ↥(singularSet C) := singularFintype B.singularLocus hC hcompact
    ∃ (R : Type) (_ : Fintype R) (H : Flat.NeighborhoodCocycleExtension C V F.transition R)
      (s : Finset (Σ r : R, ↥(C ∩ H.domain r)))
      (A : Conormal.FramedAuxiliaryCover C (fun p : singularSet C => (p : X))
        H.domain H.isOpen (F.extendedFrames H) (↥(singularSet C) ⊕ ↥s))
      (G : ConnectedFramedMixedCover A),
      let P := G.torsionPreparedFromFraming (F.extendedFraming H) hNoeth hmax hC hcompact
        hMontel m hm ((F.extended_torsion_iff H m).mp ((congrArg (fun x => x ^ m) (T.recovered_normal_class e hd D0)).trans ht))
      (Formal.PicardComparisonIsTrivial P G.cover.center_has_empty_interior ↔
        Main.HasFiniteRootUnityDefiningSystem (ℂ × ℂ) X C m) ∧
      (Formal.PicardComparisonIsTrivial P G.cover.center_has_empty_interior ↔
        Nonempty (Main.DivisorDiscMap (ℂ × ℂ) X C m)) ∧
      (Formal.PicardComparisonIsTrivial P G.cover.center_has_empty_interior ↔
        Main.HasFiniteFlatDefiningSystem (ℂ × ℂ) X C) := by
  letI := Pic.group
  let m := orderOf (Ordinary.manuscriptNormalClass A0)
  have hm : 0 < m := orderOf_pos_iff.mpr hfinite
  refine ⟨hm, ?_⟩
  exact exists_torsion_model_from_ordinary_picard B hExtension hNoeth hmax hMontel C hC hcompact hne
    Pic N A0 hflat m hm (pow_orderOf_eq_one _)

end
end Ueda.Geometry

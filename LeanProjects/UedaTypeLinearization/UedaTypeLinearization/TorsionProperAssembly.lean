module

public import UedaTypeLinearization.Main.NormalizedRootWitness

/-! Finite-order linearization, finite root atlases and proper divisor
maps are equivalent in the actual constructed torsion model. Only the
formal-completion interpretation of the independent finite-order property
remains outside these endpoints. No new background premise is used. -/

@[expose] public section
open Set
open scoped Topology Manifold ContDiff
namespace Ueda
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace Main
variable {X J : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  (P : PreparedCover (ℂ × ℂ) X J (Fin 1))

/-- A finite defining atlas with locally constant m-th-root transitions.
The global power is included as data; it is constructed by gluing, not
by assuming a proper map. This condition imposes no prescribed frame
comparison: that comparison is proved before using the atlas. -/
def PreparedCover.HasFiniteRootAtlas (m : ℕ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (Ω : Set X) (f : X → ℂ),
    Nonempty (RootAtlas (ℂ × ℂ) X K P.Z Ω f m)

theorem PreparedCover.finiteRootAtlas_of_divisorFunction {m : ℕ}
    (F : DivisorFunction (ℂ × ℂ) X P.Z m) (hm : 0 < m) (hthin : interior P.Z = ∅) :
    P.HasFiniteRootAtlas m := by
  obtain ⟨s, hB⟩ := P.exists_finite_rootAtlas_of_pointIdeals F.domain F.isOpen F.contains
    hthin F.toFun F.holomorphic m hm F.multiplicity
  exact ⟨↥s, inferInstance, F.domain, F.toFun, hB⟩

theorem PreparedCover.infiniteType_of_finiteRootAtlas {m : ℕ}
    (H : P.HasFiniteRootAtlas m)
    (hmax : Background.CompactReducedNormRigidity X)
    (hC : Geometry.ReducedAnalyticCurve P.Z) (hthin : interior P.Z = ∅)
    (hadmissible : ∀ W, P.admissible W) : P.InfiniteType := by
  obtain ⟨K, _, Ω, f, ⟨B⟩⟩ := H
  exact P.infiniteType_of_rootAtlas B hmax hC hthin hadmissible

end Main

namespace Geometry.ConnectedFramedMixedCover
variable {X Λ J K : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  {C : Set X} {p : J → X} {V : Λ → Set X} {hV : ∀ a, IsOpen (V a)}
  {frames : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (V a) (hV a))}
  {A : Conormal.FramedAuxiliaryCover C p V hV frames K}
  (G : ConnectedFramedMixedCover A) (F : Conormal.FlatFraming C V hV frames)
  (hNoeth : Background.SurfacePointNoetherian X)
  (hmax : Background.CompactReducedNormRigidity X)
  (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C)
  (hMontel : Background.SurfaceMontel X)
  (m : ℕ) (hm : 0 < m) (ht : F.normalClass ^ m = 1)

theorem torsion_linearized_iff_properMap (hne : C.Nonempty) :
    let P := G.torsionPreparedFromFraming F hNoeth hmax hC hcompact hMontel m hm ht
    Nonempty (Main.LinearizedSystem P) ↔ Nonempty (Main.DivisorDiscMap (ℂ × ℂ) X C m) := by
  let P := G.torsionPreparedFromFraming F hNoeth hmax hC hcompact hMontel m hm ht
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (ℂ × ℂ) X
  constructor
  · rintro ⟨L⟩
    obtain ⟨u, hu, htriv⟩ := G.torsion_frame_gauge F.scalar F.unit
      (G.cover.lawOfAmbientCocycle F.transition) m (G.original_torsion_on_cover F m ht)
    apply L.exists_divisorDiscMap_of_center_gauge hne G.cover.center_has_empty_interior m hm u
    · intro j
      apply norm_ne_zero_iff.mp
      rw [hu j]
      exact one_ne_zero
    · intro j k p
      exact htriv j k p ⟨p.property.1, p.property.2.1⟩ ⟨p.property.1, p.property.2.2⟩
  · rintro ⟨Q⟩
    exact P.linearize (P.infiniteType_of_divisorFunction Q.toDivisorFunction hm hmax hC
      G.cover.center_has_empty_interior (fun _ => trivial))
      (G.torsionControlFromFraming F hNoeth hmax hC hcompact hMontel m hm ht)

theorem torsion_infiniteType_iff_properMap (hne : C.Nonempty) :
    let P := G.torsionPreparedFromFraming F hNoeth hmax hC hcompact hMontel m hm ht
    P.InfiniteType ↔ Nonempty (Main.DivisorDiscMap (ℂ × ℂ) X C m) :=
  (G.torsion_original_infiniteType_iff_linearized F hNoeth hmax hC hcompact hMontel m hm ht).trans
    (G.torsion_linearized_iff_properMap F hNoeth hmax hC hcompact hMontel m hm ht hne)

theorem torsion_infiniteType_iff_rootAtlas (hne : C.Nonempty) :
    let P := G.torsionPreparedFromFraming F hNoeth hmax hC hcompact hMontel m hm ht
    P.InfiniteType ↔ P.HasFiniteRootAtlas m := by
  let P := G.torsionPreparedFromFraming F hNoeth hmax hC hcompact hMontel m hm ht
  constructor
  · intro h
    obtain ⟨Q⟩ := (G.torsion_infiniteType_iff_properMap F hNoeth hmax hC hcompact hMontel
      m hm ht hne).mp h
    exact P.finiteRootAtlas_of_divisorFunction Q.toDivisorFunction hm G.cover.center_has_empty_interior
  · intro H
    exact P.infiniteType_of_finiteRootAtlas H hmax hC G.cover.center_has_empty_interior
      (fun _ => trivial)

end Geometry.ConnectedFramedMixedCover

namespace Geometry
variable {X Λ : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]

theorem exists_geometric_torsion_equivalences
    (B : ClassicalCoverFacts X)
    (hNoeth : Background.SurfacePointNoetherian X)
    (hmax : Background.CompactReducedNormRigidity X)
    (hMontel : Background.SurfaceMontel X)
    (C : Set X) (hC : ReducedAnalyticCurve C) (hcompact : IsCompact C) (hne : C.Nonempty)
    (V : Λ → Set X) (hV : ∀ a, IsOpen (V a)) (hcover : C ⊆ ⋃ a, V a)
    (frames : ∀ a, Conormal.Frame (E := ℂ × ℂ) C (Conormal.centerOpen C (V a) (hV a)))
    (F : Conormal.FlatFraming C V hV frames) (m : ℕ) (hm : 0 < m) (ht : F.normalClass ^ m = 1) :
    letI : Fintype ↥(singularSet C) := singularFintype B.singularLocus hC hcompact
    ∃ (s : Finset (Σ a : Λ, ↥(C ∩ V a)))
      (A : Conormal.FramedAuxiliaryCover C (fun p : singularSet C => (p : X))
        V hV frames (↥(singularSet C) ⊕ ↥s))
      (G : ConnectedFramedMixedCover A),
      let P := G.torsionPreparedFromFraming F hNoeth hmax hC hcompact hMontel m hm ht
      (P.InfiniteType ↔ Nonempty (Main.LinearizedSystem P)) ∧
      (P.InfiniteType ↔ P.HasFiniteRootAtlas m) ∧
      (P.InfiniteType ↔ Nonempty (Main.DivisorDiscMap (ℂ × ℂ) X C m)) := by
  classical
  letI : Fintype ↥(singularSet C) := singularFintype B.singularLocus hC hcompact
  obtain ⟨s, A, ⟨G⟩⟩ := exists_geometric_connectedFramedMixedCover B.stein B.preparation
    B.simpleFibres B.analytic B.cartier B.reduced B.singularLocus B.jacobian
    C hC hcompact V hV hcover frames
  exact ⟨s, A, G,
    G.torsion_original_infiniteType_iff_linearized F hNoeth hmax hC hcompact hMontel m hm ht,
    G.torsion_infiniteType_iff_rootAtlas F hNoeth hmax hC hcompact hMontel m hm ht hne,
    G.torsion_infiniteType_iff_properMap F hNoeth hmax hC hcompact hMontel m hm ht hne⟩

end Geometry
end
end Ueda

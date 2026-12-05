module

public import UedaTypeLinearization.Main.RootAtlas
public import UedaTypeLinearization.Main.ProperPowerMap

/-!
# Connecting finite root atlases to the inherited rank-one model

Status: UNCOMPILED proof scripts.

The ordinary defining-cover input of `RootAtlas` is extracted from the
existing `PreparedCover` fields; it is not a further geometric hypothesis
in the prepared-model corollary below. The arbitrary holomorphic function
f is NOT required to be one of our forward-constructed power functions.
Only its actual point-ideal multiplicity is used in the reverse direction.

The proper-map specialization then consumes precisely the point-ideal
conclusion already supplied by `ProperPowerMap`. Neither corollary claims
comparison with the prescribed flat structure or first-order frames.
-/

open scoped Topology Manifold ContDiff
open Set Filter

namespace Ueda.Main

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

section Restriction

variable {E X J : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  {Z Ω : Set X}

/-- Restrict an ordinary defining cover to any open neighbourhood of its
centre. The new open neighbourhood need not contain the old domains. -/
@[expose] public def ScalarDefiningCover.restrictAmbient
    (C : ScalarDefiningCover E X J Z Ω)
    (Ω' : Set X) (hΩ' : IsOpen Ω') (hZΩ' : Z ⊆ Ω') :
    ScalarDefiningCover E X J Z Ω' where
  ambient_isOpen := hΩ'
  domain j := C.domain j ∩ Ω'
  isOpen j := (C.isOpen j).inter hΩ'
  subordinate _ := inter_subset_right
  covers := by
    intro p hp
    obtain ⟨j, hj⟩ := mem_iUnion.mp (C.covers hp)
    exact mem_iUnion.mpr ⟨j, hj, hZΩ' hp⟩
  coord := C.coord
  holomorphic j := (C.holomorphic j).mono inter_subset_left
  zero_iff j x hx := C.zero_iff j x hx.1
  generates := by
    intro j p hp
    rw [scalarPointGerm_restrict (C.domain j) (C.domain j ∩ Ω')
      (C.isOpen j) ((C.isOpen j).inter hΩ') inter_subset_left
      (C.coord j) (C.holomorphic j) p hp.2]
    exact C.generates j p ⟨hp.1, hp.2.1⟩

end Restriction

variable {E X J : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [Fintype J]

/-- The rank-one prepared cover already contains an ordinary defining
cover. None of the infinite-type, estimate, or linearization fields is
used in this extraction. -/
@[expose] public def PreparedCover.scalarDefiningCover
    (P : PreparedCover E X J (Fin 1)) :
    ScalarDefiningCover E X J P.Z (⋃ j, P.V j) where
  ambient_isOpen := isOpen_iUnion P.hV
  domain := P.V
  isOpen := P.hV
  subordinate j := subset_iUnion P.V j
  covers := P.hZcover
  coord j x := P.s j x 0
  holomorphic j :=
    (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).contMDiff.comp_contMDiffOn (P.hs j)
  zero_iff := by
    intro j x hx
    have hscalar : P.s j x 0 = 0 ↔ P.s j x = 0 := by
      constructor
      · intro h
        ext i
        have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
        simpa only [hi, PiLp.zero_apply] using h
      · intro h
        simp [h]
    exact hscalar.trans (P.hszero j x hx)
  generates := by
    intro j p hp
    let s := manifoldPointCoordinates (P.V j) (P.hV j) (P.s j) (P.hs j) p hp.2
    have hrange : Set.range s = {s 0} := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
        simp only [hi, mem_singleton_iff]
      · intro hz
        exact ⟨0, (mem_singleton_iff.mp hz).symm⟩
    have hgerm : scalarPointGerm (P.V j) (P.hV j) (fun x => P.s j x 0)
        ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).contMDiff.comp_contMDiffOn (P.hs j))
        p hp.2 = s 0 := by
      apply Subtype.ext
      rfl
    rw [hgerm, ← hrange]
    exact P.hgen j p hp

/-- Reverse construction for ANY holomorphic f of the specified point
multiplicity in the prepared rank-one model. It does not require f to be
produced by linearization, nor infinite type, nor the uniform estimates.
The dependence on P supplies only the pre-existing ordinary generators
and compactness; eliminating P geometrically remains a separate task. -/
public theorem PreparedCover.exists_finite_rootAtlas_of_pointIdeals
    (P : PreparedCover E X J (Fin 1))
    (Ω : Set X) (hΩ : IsOpen Ω) (hZΩ : P.Z ⊆ Ω)
    (hthin : interior P.Z = ∅)
    (f : X → ℂ) (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f Ω)
    (m : ℕ) (hm : 0 < m)
    (hdiv : ∀ p (hp : p ∈ P.Z),
      Ideal.span {scalarPointGerm Ω hΩ f hf p (hZΩ hp)} =
        centerStalkIdeal 𝓘(ℂ, E) P.Z p ^ m) :
    ∃ t : Finset P.Z, Nonempty (RootAtlas E X (↥t) P.Z Ω f m) := by
  let C := P.scalarDefiningCover.restrictAmbient Ω hΩ hZΩ
  exact C.exists_finite_rootAtlas_of_pointIdeals P.hZ hthin f hf m hm hdiv

/-- The existing proper-map output supplies the reverse construction's
multiplicity hypothesis without a new postulate. This is a round-trip
corollary, NOT the full equivalence with prescribed first-order frames. -/
public theorem ProperPowerMap.exists_finite_rootAtlas
    {P : PreparedCover E X J (Fin 1)} {L : LinearizedSystem P} {m : ℕ}
    (G : ProperPowerMap L m) (hm : 0 < m) (hthin : interior P.Z = ∅) :
    ∃ t : Finset P.Z,
      Nonempty (RootAtlas E X (↥t) P.Z G.restriction.domain G.toFun m) := by
  exact P.exists_finite_rootAtlas_of_pointIdeals G.restriction.domain
    G.restriction.isOpen G.restriction.contains hthin G.toFun G.holomorphic m hm
    G.principalIdeal_eq_center_pow

end

end Ueda.Main

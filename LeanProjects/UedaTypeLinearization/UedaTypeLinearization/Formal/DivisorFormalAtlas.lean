module

public import UedaTypeLinearization.FlatGermComparisonAssembly

/-! Cartier formal classes from ordinary defining covers, with no prepared
cover, flatness, estimates or higher-type conditions in the construction. -/

@[expose] public section
open Set Filter TopologicalSpace CategoryTheory Opposite
open scoped Topology Manifold ContDiff
namespace Ueda.Main.ScalarDefiningCover
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option Elab.async false
open Ueda.Formal
variable {X J : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] {C Ω : Set X}
  (D : ScalarDefiningCover (ℂ × ℂ) X J C Ω)

def germ (j : J) (p : X) (hp : p ∈ D.domain j) :
    HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({p} : Set X) :=
  scalarPointGerm (D.domain j) (D.isOpen j) (D.coord j) (D.holomorphic j) p hp

def overlapOpen (j k : J) : Opens C :=
  Conormal.centerOpen C (D.domain j ∩ D.domain k) ((D.isOpen j).inter (D.isOpen k))

def overlapPoint (j k : J) (p : overlapOpen D j k) : StalkOverlapPoints C D.domain j k :=
  ⟨p.val, p.val.property, p.property⟩

theorem initialScalar_cancel (hthin : interior C = ∅) (j : J) (x : X) (hx : x ∈ D.domain j) :
    Function.Injective (fun a : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({x} : Set X) =>
      a * D.germ j x hx) :=
  Main.scalarPointGerm_mul_injective_of_empty_interior C (D.domain j) hthin (D.isOpen j)
    (D.coord j) (D.holomorphic j)
    (fun y hy hyZ hz => hyZ ((D.zero_iff j y hy).mp hz)) x hx

theorem exists_generatorRatio (j k : J) (p : StalkOverlapPoints C D.domain j k) :
    ∃ u : (HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X))ˣ,
      D.germ j p p.property.2.1 =
        (u : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X)) *
          D.germ k p p.property.2.2 := by
  apply Main.exists_unit_mul_of_span_singleton_eq
  exact (D.generates j p ⟨p.property.1, p.property.2.1⟩).trans
    (D.generates k p ⟨p.property.1, p.property.2.2⟩).symm

def generatorRatio (j k : J) (p : StalkOverlapPoints C D.domain j k) :
    (HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X))ˣ :=
  Classical.choose (exists_generatorRatio D j k p)

theorem generatorRatio_spec (j k : J) (p : StalkOverlapPoints C D.domain j k) :
    D.germ j p p.property.2.1 =
      (generatorRatio D j k p : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X)) *
        D.germ k p p.property.2.2 := Classical.choose_spec (exists_generatorRatio D j k p)

theorem generatorRatio_unique (hthin : interior C = ∅) (j k : J)
    (p : StalkOverlapPoints C D.domain j k)
    (a : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X))
    (ha : D.germ j p p.property.2.1 = a * D.germ k p p.property.2.2) :
    (generatorRatio D j k p : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X)) = a :=
  initialScalar_cancel D hthin k p p.property.2.2 ((generatorRatio_spec D j k p).symm.trans ha)

theorem generatorRatio_diagonal (hthin : interior C = ∅) (j : J)
    (p : StalkOverlapPoints C D.domain j j) : generatorRatio D j j p = 1 := by
  apply Units.ext
  exact generatorRatio_unique D hthin j j p 1 (by simp)

theorem generatorRatio_cocycle (hthin : interior C = ∅) (j k l : J) (p : C)
    (hj : (p : X) ∈ D.domain j) (hk : (p : X) ∈ D.domain k) (hl : (p : X) ∈ D.domain l) :
    generatorRatio D j k ⟨p, p.property, hj, hk⟩ * generatorRatio D k l ⟨p, p.property, hk, hl⟩ =
      generatorRatio D j l ⟨p, p.property, hj, hl⟩ := by
  apply Units.ext
  apply initialScalar_cancel D hthin l p hl
  change ((_ : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X)) * _) * _ = _ * _
  calc
    _ = (generatorRatio D j k ⟨p, p.property, hj, hk⟩ : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X)) *
        ((generatorRatio D k l ⟨p, p.property, hk, hl⟩ : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X)) *
          D.germ l p hl) := mul_assoc _ _ _
    _ = (generatorRatio D j k ⟨p, p.property, hj, hk⟩ : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X)) *
        D.germ k p hk := congrArg (fun z => _ * z)
          (generatorRatio_spec D k l ⟨p, p.property, hk, hl⟩).symm
    _ = D.germ j p hj := (generatorRatio_spec D j k ⟨p, p.property, hj, hk⟩).symm
    _ = _ := generatorRatio_spec D j l ⟨p, p.property, hj, hl⟩

def ratioFamily (hthin : interior C = ∅) (j k : J) :
    GermUnitFamily (E := ℂ × ℂ) C (overlapOpen D j k) where
  value p := generatorRatio D j k (overlapPoint D j k p)
  locally_represented := by
    intro p
    let V := D.domain j ∩ D.domain k
    have hV : IsOpen V := (D.isOpen j).inter (D.isOpen k)
    let f := D.coord j
    let g := D.coord k
    have hf : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ f V :=
      (D.holomorphic j).mono inter_subset_left
    have hg : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ g V :=
      (D.holomorphic k).mono inter_subset_right
    have hid : Ideal.span {(Main.scalarPointGerm V hV f hf p.val p.property)} =
        Ideal.span {(Main.scalarPointGerm V hV g hg p.val p.property)} :=
      (D.generates j p.val ⟨p.val.property, p.property.1⟩).trans
        (D.generates k p.val ⟨p.val.property, p.property.2⟩).symm
    obtain ⟨W, a, hW, hpW, hWV, ha, hne, heq⟩ :=
      Main.exists_local_unit_factor_of_pointIdeal_eq f g V hV hf hg p.val p.property hid
    refine ⟨W, hW, hpW, a, ha, hne, ?_⟩
    intro q hq
    apply generatorRatio_unique D hthin j k (overlapPoint D j k q)
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    change ∀ᶠ y in 𝓝ˢ ({(q.val : X)} : Set X), D.coord j y = a y * D.coord k y
    rw [nhdsSet_singleton]
    filter_upwards [hW.mem_nhds hq] with y hy
    exact heq y hy


abbrev centerOpens (j : J) : Opens C := Conormal.centerOpen C (D.domain j) (D.isOpen j)

theorem center_covers (p : C) : ∃ j, p ∈ D.centerOpens j := by
  obtain ⟨j, hj⟩ := mem_iUnion.mp (D.covers p.property)
  exact ⟨j, hj⟩

def cartierCocycle (hthin : interior C = ∅) : Cech.Cocycle (E := ℂ × ℂ) C D.centerOpens :=
  ⟨fun j k => toSectionUnit (D.ratioFamily hthin j k).inverse.toCompletionUnit, by
    intro j k l p hj hk hl n
    exact units_inverse_cocycle_map (Ideal.Quotient.mk
      (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C (p : X) ^ (n + 1))) _ _ _
      (D.generatorRatio_cocycle hthin j k l p hj hk hl)⟩

def cartierClass (hthin : interior C = ∅) : LineClass.{0} (E := ℂ × ℂ) C :=
  Cech.toPicardHom C D.centerOpens D.center_covers (Cech.classOf C _ (D.cartierCocycle hthin))

end
end Ueda.Main.ScalarDefiningCover

module

public import UedaTypeLinearization.Formal.GermUnits

/-! Actual transition units of the Cartier ideal and of the prescribed
flat conormal frame. The Cartier divisor [C] uses the inverse ideal
transition g^-1, the flat normal uses t^-1, and their comparison uses
t/g. All transitions are units in the actual formal completion sheaf. -/

@[expose] public section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {X J : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  (P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1))

def overlapOpen (j k : J) : Opens P.Z :=
  Conormal.centerOpen P.Z (P.V j ∩ P.V k) ((P.hV j).inter (P.hV k))

def overlapPoint (j k : J) (p : overlapOpen P j k) : StalkOverlapPoints P.Z P.V j k :=
  ⟨p.val, p.val.property, p.property⟩

theorem initialScalar_cancel (hthin : interior P.Z = ∅) (j : J) (x : X) (hx : x ∈ P.V j) :
    Function.Injective (fun a : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({x} : Set X) =>
      a * P.initialScalarGerm j x hx) :=
  Main.scalarPointGerm_mul_injective_of_empty_interior P.Z (P.V j) hthin (P.hV j)
    (P.scalarDefiningCover.coord j) (P.scalarDefiningCover.holomorphic j)
    (fun y hy hyZ hz => hyZ ((P.scalarDefiningCover.zero_iff j y hy).mp hz)) x hx

theorem exists_generatorRatio (j k : J) (p : StalkOverlapPoints P.Z P.V j k) :
    ∃ u : (HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X))ˣ,
      P.initialScalarGerm j p p.property.2.1 =
        (u : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X)) *
          P.initialScalarGerm k p p.property.2.2 := by
  apply Main.exists_unit_mul_of_span_singleton_eq
  exact (P.scalarDefiningCover.generates j p ⟨p.property.1, p.property.2.1⟩).trans
    (P.scalarDefiningCover.generates k p ⟨p.property.1, p.property.2.2⟩).symm

def generatorRatio (j k : J) (p : StalkOverlapPoints P.Z P.V j k) :
    (HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X))ˣ :=
  Classical.choose (exists_generatorRatio P j k p)

theorem generatorRatio_spec (j k : J) (p : StalkOverlapPoints P.Z P.V j k) :
    P.initialScalarGerm j p p.property.2.1 =
      (generatorRatio P j k p : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X)) *
        P.initialScalarGerm k p p.property.2.2 := Classical.choose_spec (exists_generatorRatio P j k p)

theorem generatorRatio_unique (hthin : interior P.Z = ∅) (j k : J)
    (p : StalkOverlapPoints P.Z P.V j k)
    (a : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X))
    (ha : P.initialScalarGerm j p p.property.2.1 = a * P.initialScalarGerm k p p.property.2.2) :
    (generatorRatio P j k p : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X)) = a :=
  initialScalar_cancel P hthin k p p.property.2.2 ((generatorRatio_spec P j k p).symm.trans ha)

theorem generatorRatio_diagonal (hthin : interior P.Z = ∅) (j : J)
    (p : StalkOverlapPoints P.Z P.V j j) : generatorRatio P j j p = 1 := by
  apply Units.ext
  exact generatorRatio_unique P hthin j j p 1 (by simp)

theorem generatorRatio_cocycle (hthin : interior P.Z = ∅) (j k l : J) (p : P.Z)
    (hj : (p : X) ∈ P.V j) (hk : (p : X) ∈ P.V k) (hl : (p : X) ∈ P.V l) :
    generatorRatio P j k ⟨p, p.property, hj, hk⟩ * generatorRatio P k l ⟨p, p.property, hk, hl⟩ =
      generatorRatio P j l ⟨p, p.property, hj, hl⟩ := by
  apply Units.ext
  apply initialScalar_cancel P hthin l p hl
  change ((_ : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X)) * _) * _ = _ * _
  calc
    _ = (generatorRatio P j k ⟨p, p.property, hj, hk⟩ : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X)) *
        ((generatorRatio P k l ⟨p, p.property, hk, hl⟩ : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X)) *
          P.initialScalarGerm l p hl) := mul_assoc _ _ _
    _ = (generatorRatio P j k ⟨p, p.property, hj, hk⟩ : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X)) *
        P.initialScalarGerm k p hk := congrArg (fun z => _ * z)
          (generatorRatio_spec P k l ⟨p, p.property, hk, hl⟩).symm
    _ = P.initialScalarGerm j p hj := (generatorRatio_spec P j k ⟨p, p.property, hj, hk⟩).symm
    _ = _ := generatorRatio_spec P j l ⟨p, p.property, hj, hl⟩

def ratioFamily (hthin : interior P.Z = ∅) (j k : J) :
    GermUnitFamily (E := ℂ × ℂ) P.Z (overlapOpen P j k) where
  value p := generatorRatio P j k (overlapPoint P j k p)
  locally_represented := by
    intro p
    let V := P.V j ∩ P.V k
    have hV : IsOpen V := (P.hV j).inter (P.hV k)
    let f := P.scalarDefiningCover.coord j
    let g := P.scalarDefiningCover.coord k
    have hf : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ f V :=
      (P.scalarDefiningCover.holomorphic j).mono inter_subset_left
    have hg : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ g V :=
      (P.scalarDefiningCover.holomorphic k).mono inter_subset_right
    have hid : Ideal.span {(Main.scalarPointGerm V hV f hf p.val p.property)} =
        Ideal.span {(Main.scalarPointGerm V hV g hg p.val p.property)} :=
      (P.scalarDefiningCover.generates j p.val ⟨p.val.property, p.property.1⟩).trans
        (P.scalarDefiningCover.generates k p.val ⟨p.val.property, p.property.2⟩).symm
    obtain ⟨W, a, hW, hpW, hWV, ha, hne, heq⟩ :=
      Main.exists_local_unit_factor_of_pointIdeal_eq f g V hV hf hg p.val p.property hid
    refine ⟨W, hW, hpW, a, ha, hne, ?_⟩
    intro q hq
    apply generatorRatio_unique P hthin j k (overlapPoint P j k q)
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    change ∀ᶠ y in 𝓝ˢ ({(q.val : X)} : Set X), P.s j y 0 = a y * P.s k y 0
    rw [nhdsSet_singleton]
    filter_upwards [hW.mem_nhds hq] with y hy
    exact heq y hy

theorem flatScalar_nonzero (j k : J) (p : StalkOverlapPoints P.Z P.V j k) : P.T j k p 0 0 ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [← P.hTunit j k p, Main.unitary_scalar_norm_one (P.Tunit j k p)]
  exact one_ne_zero

def flatUnit (j k : J) (p : StalkOverlapPoints P.Z P.V j k) :
    (HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X))ˣ :=
  Units.map (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X)).toMonoidHom
    (Units.mk0 (P.T j k p 0 0) (flatScalar_nonzero P j k p))

theorem flatUnit_val (j k : J) (p : StalkOverlapPoints P.Z P.V j k) :
    (flatUnit P j k p : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X)) =
      holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X) (P.T j k p 0 0) := rfl

theorem flatUnit_diagonal (j : J) (p : StalkOverlapPoints P.Z P.V j j) : flatUnit P j j p = 1 := by
  apply Units.ext
  rw [flatUnit_val, P.hTdiag j p]
  simp

theorem flatUnit_cocycle (j k l : J) (p : P.Z)
    (hj : (p : X) ∈ P.V j) (hk : (p : X) ∈ P.V k) (hl : (p : X) ∈ P.V l) :
    flatUnit P j k ⟨p, p.property, hj, hk⟩ * flatUnit P k l ⟨p, p.property, hk, hl⟩ =
      flatUnit P j l ⟨p, p.property, hj, hl⟩ := by
  apply Units.ext
  change holomorphicConstant _ _ _ * holomorphicConstant _ _ _ = holomorphicConstant _ _ _
  rw [← map_mul]
  apply congrArg (holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X))
  change P.T j k ⟨p, p.property, hj, hk⟩ 0 0 * P.T k l ⟨p, p.property, hk, hl⟩ 0 0 =
    P.T j l ⟨p, p.property, hj, hl⟩ 0 0
  have he := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) (P.hT.cocycle j k l p hj hk hl)
  simpa only [Matrix.mul_apply, Fin.sum_univ_one] using he

def flatFamily (j k : J) : GermUnitFamily (E := ℂ × ℂ) P.Z (overlapOpen P j k) where
  value p := flatUnit P j k (overlapPoint P j k p)
  locally_represented := by
    intro p
    let p' := overlapPoint P j k p
    obtain ⟨B, hB, hpB, hconst⟩ := P.hT.locally_constant j k p'
    refine ⟨B, hB, hpB, fun _ => P.T j k p' 0 0, contMDiffOn_const,
      (fun _ _ => flatScalar_nonzero P j k p'), ?_⟩
    intro q hq
    rw [flatUnit_val]
    have he := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0)
      (hconst (overlapPoint P j k q) hq)
    rw [he]
    rfl

def comparisonGermUnit (j k : J) (p : StalkOverlapPoints P.Z P.V j k) :
    (HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X))ˣ :=
  flatUnit P j k p * (generatorRatio P j k p)⁻¹

theorem comparisonGermUnit_diagonal (hthin : interior P.Z = ∅) (j : J)
    (p : StalkOverlapPoints P.Z P.V j j) : comparisonGermUnit P j j p = 1 := by
  rw [comparisonGermUnit, flatUnit_diagonal, generatorRatio_diagonal P hthin]
  simp

theorem comparisonGermUnit_cocycle (hthin : interior P.Z = ∅) (j k l : J) (p : P.Z)
    (hj : (p : X) ∈ P.V j) (hk : (p : X) ∈ P.V k) (hl : (p : X) ∈ P.V l) :
    comparisonGermUnit P j k ⟨p, p.property, hj, hk⟩ * comparisonGermUnit P k l ⟨p, p.property, hk, hl⟩ =
      comparisonGermUnit P j l ⟨p, p.property, hj, hl⟩ := by
  simp only [comparisonGermUnit]
  rw [mul_mul_mul_comm, ← mul_inv, flatUnit_cocycle P j k l p hj hk hl,
    generatorRatio_cocycle P hthin j k l p hj hk hl]

def cartierTransition (hthin : interior P.Z = ∅) (j k : J) :
    (Completion (E := ℂ × ℂ) P.Z (overlapOpen P j k))ˣ :=
  (ratioFamily P hthin j k).toCompletionUnit⁻¹

def normalTransition (j k : J) :
    (Completion (E := ℂ × ℂ) P.Z (overlapOpen P j k))ˣ := (flatFamily P j k).toCompletionUnit⁻¹

def comparisonTransition (hthin : interior P.Z = ∅) (j k : J) :
    (Completion (E := ℂ × ℂ) P.Z (overlapOpen P j k))ˣ :=
  (flatFamily P j k).toCompletionUnit * (ratioFamily P hthin j k).toCompletionUnit⁻¹

theorem comparison_eq_cartier_mul_normal_inv (hthin : interior P.Z = ∅) (j k : J) :
    comparisonTransition P hthin j k = cartierTransition P hthin j k * (normalTransition P j k)⁻¹ := by
  simp only [comparisonTransition, cartierTransition, normalTransition, inv_inv]
  exact mul_comm _ _

theorem comparisonTransition_jet (hthin : interior P.Z = ∅) (j k : J) (n : ℕ)
    (p : overlapOpen P j k) :
    unitJetAt (comparisonTransition P hthin j k) n p =
      Ideal.Quotient.mk _ (comparisonGermUnit P j k (overlapPoint P j k p)).val := by
  let mk := Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) P.Z (p.val : X) ^ (n + 1))
  let t := flatUnit P j k (overlapPoint P j k p)
  let g := generatorRatio P j k (overlapPoint P j k p)
  change mk t.val * mk g.inv = mk (t.val * g.inv)
  exact (map_mul mk t.val g.inv).symm

theorem comparisonTransition_diagonal (hthin : interior P.Z = ∅) (j : J)
    (n : ℕ) (p : overlapOpen P j j) : unitJetAt (comparisonTransition P hthin j j) n p = 1 := by
  rw [comparisonTransition_jet, comparisonGermUnit_diagonal P hthin]
  exact map_one _

theorem comparisonTransition_cocycle (hthin : interior P.Z = ∅) (j k l : J) (n : ℕ) (p : P.Z)
    (hj : (p : X) ∈ P.V j) (hk : (p : X) ∈ P.V k) (hl : (p : X) ∈ P.V l) :
    unitJetAt (comparisonTransition P hthin j k) n ⟨p, hj, hk⟩ *
      unitJetAt (comparisonTransition P hthin k l) n ⟨p, hk, hl⟩ =
        unitJetAt (comparisonTransition P hthin j l) n ⟨p, hj, hl⟩ := by
  let mk := Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) P.Z (p : X) ^ (n + 1))
  let a := comparisonGermUnit P j k ⟨p, p.property, hj, hk⟩
  let b := comparisonGermUnit P k l ⟨p, p.property, hk, hl⟩
  let c := comparisonGermUnit P j l ⟨p, p.property, hj, hl⟩
  have hab : a * b = c := comparisonGermUnit_cocycle P hthin j k l p hj hk hl
  have h1 := comparisonTransition_jet P hthin j k n ⟨p, hj, hk⟩
  have h2 := comparisonTransition_jet P hthin k l n ⟨p, hk, hl⟩
  have h3 := comparisonTransition_jet P hthin j l n ⟨p, hj, hl⟩
  have he : mk a.val * mk b.val = mk c.val :=
    (map_mul mk a.val b.val).symm.trans (congrArg (fun u => mk u.val) hab)
  exact (congrArg₂ (· * ·) h1 h2).trans (he.trans h3.symm)

end
end Ueda.Formal

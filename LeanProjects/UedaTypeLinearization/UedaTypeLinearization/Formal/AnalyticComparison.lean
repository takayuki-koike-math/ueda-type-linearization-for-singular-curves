module

public import UedaTypeLinearization.Formal.FiniteWitness

/-! Actual analytic linearizations produce coherent formal unit
comparisons by taking all quotient classes of the same local factors.
No compatibility between independently chosen finite systems is assumed. -/

@[expose] public section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff
namespace Ueda.Formal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {X J : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] [Fintype J]
  {P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1)}

theorem linearized_scalar_generates (L : Main.LinearizedSystem P)
    (j : J) (p : X) (hp : p ∈ P.Z ∩ L.domain j) :
    Ideal.span {(Main.scalarPointGerm (L.domain j) (L.isOpen j) (L.scalar j)
      (L.scalar_holomorphic j) p hp.2)} = centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) P.Z p := by
  let u := manifoldPointCoordinates (L.domain j) (L.isOpen j) (L.coord j)
    (L.holomorphic j) p hp.2
  have hrange : Set.range u = {u 0} := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
      simp only [hi, mem_singleton_iff]
    · intro hz
      exact ⟨0, (mem_singleton_iff.mp hz).symm⟩
  have hg : Main.scalarPointGerm (L.domain j) (L.isOpen j) (L.scalar j)
      (L.scalar_holomorphic j) p hp.2 = u 0 := by apply Subtype.ext; rfl
  rw [hg, ← hrange]
  exact (L.frame j p hp).1

theorem linearized_local_factor (L : Main.LinearizedSystem P)
    (j : J) (p : X) (hp : p ∈ P.Z ∩ L.domain j) :
    ∃ (W : Set X) (a : X → ℂ), IsOpen W ∧ p ∈ W ∧ W ⊆ L.domain j ∧
      ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ a W ∧ (∀ x ∈ W, a x ≠ 0) ∧
        (∀ x ∈ W, L.scalar j x = a x * P.scalarDefiningCover.coord j x) := by
  have hs := (P.scalarDefiningCover.holomorphic j).mono (L.subordinate j)
  apply Main.exists_local_unit_factor_of_pointIdeal_eq (L.scalar j) (P.scalarDefiningCover.coord j)
    (L.domain j) (L.isOpen j) (L.scalar_holomorphic j) hs p hp.2
  rw [linearized_scalar_generates L j p hp]
  exact (P.scalarDefiningCover.generates j p ⟨hp.1, L.subordinate j hp.2⟩).symm

theorem linearized_germ_equation (L : Main.LinearizedSystem P)
    (j k : J) (p : StalkOverlapPoints P.Z P.V j k)
    (hp : (p : X) ∈ L.domain j ∩ L.domain k) :
    Main.scalarPointGerm (L.domain j) (L.isOpen j) (L.scalar j) (L.scalar_holomorphic j) p hp.1 =
      holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X) (P.T j k p 0 0) *
      Main.scalarPointGerm (L.domain k) (L.isOpen k) (L.scalar k) (L.scalar_holomorphic k) p hp.2 := by
  have hlc := locallyConstant_on_open_eventually_eq
    (L.domain j ∩ L.domain k) ((L.isOpen j).inter (L.isOpen k))
    (L.scalarTransition j k) (L.scalarTransition_locally_constant j k) (p : X) hp
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  change ∀ᶠ x in 𝓝ˢ ({(p : X)} : Set X), L.scalar j x = P.T j k p 0 0 * L.scalar k x
  rw [nhdsSet_singleton]
  filter_upwards [((L.isOpen j).inter (L.isOpen k)).mem_nhds hp, hlc] with x hx he
  rw [L.scalar_equation j k x hx]
  change L.scalarTransition j k x * _ = _
  rw [he, L.scalar_matches_prescribed j k p hp]

theorem formal_of_linearized (L : Main.LinearizedSystem P) (hthin : interior P.Z = ∅) :
    HasFormalComparison P := by
  classical
  choose rho hrho using (fun p : ↥P.Z => mem_iUnion.mp (L.covers p.property))
  choose W a hW hpW hWL ha hne heq using
    (fun p : ↥P.Z => linearized_local_factor L (rho p) p ⟨p.property, hrho p⟩)
  have hWV (p : ↥P.Z) : W p ⊆ P.V (rho p) := (hWL p).trans (L.subordinate (rho p))
  have factor (p : ↥P.Z) (x : X) (hx : x ∈ W p) :
      Main.scalarPointGerm (L.domain (rho p)) (L.isOpen (rho p)) (L.scalar (rho p))
        (L.scalar_holomorphic (rho p)) x (hWL p hx) =
      Main.scalarPointGerm (W p) (hW p) (a p) (ha p) x hx *
        P.initialScalarGerm (rho p) x (hWV p hx) := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    change ∀ᶠ y in 𝓝ˢ ({x} : Set X), L.scalar (rho p) y = a p y * P.s (rho p) y 0
    rw [nhdsSet_singleton]
    filter_upwards [(hW p).mem_nhds hx] with y hy
    exact heq p y hy
  refine ⟨↥P.Z, ⟨{
    domain := W
    isOpen := hW
    source := rho
    subordinate := hWV
    covers := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hpW ⟨x, hx⟩⟩
    coefficient := fun p => functionUnit P.Z (W p) (hW p) (a p) (ha p) (hne p)
    normalized := ?_
    equation := ?_
  }⟩⟩
  · intro p
    apply Subtype.ext
    funext x
    let sg := P.initialScalarGerm (rho p) (x.val : X) (hWV p x.property)
    let ag := Main.scalarPointGerm (W p) (hW p) (a p) (ha p) (x.val : X) x.property
    have hgen : Ideal.span {sg} = centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) P.Z (x.val : X) :=
      P.scalarDefiningCover.generates (rho p) x.val ⟨x.val.property, hWV p x.property⟩
    have hc : Function.Injective (fun b : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(x.val : X)} : Set X) => b * sg) := by
      apply Main.scalarPointGerm_mul_injective_of_empty_interior P.Z (P.V (rho p)) hthin
        (P.hV (rho p)) (P.scalarDefiningCover.coord (rho p))
        (P.scalarDefiningCover.holomorphic (rho p))
      intro y hy hyZ hz
      exact hyZ ((P.scalarDefiningCover.zero_iff (rho p) y hy).mp hz)
    have hfirst := (L.frame (rho p) x.val ⟨x.val.property, hWL p x.property⟩).2 0
    have hcoord : manifoldPointCoordinates (L.domain (rho p)) (L.isOpen (rho p))
        (L.coord (rho p)) (L.holomorphic (rho p)) x.val (hWL p x.property) 0 =
        Main.scalarPointGerm (L.domain (rho p)) (L.isOpen (rho p)) (L.scalar (rho p))
          (L.scalar_holomorphic (rho p)) x.val (hWL p x.property) := by apply Subtype.ext; rfl
    rw [hcoord, factor p x.val x.property, ← P.initialScalarGerm_eq_coordinate] at hfirst
    have hnorm := (Main.unit_multiple_firstOrder_iff_quotient_eq_one
      (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) P.Z (x.val : X)) sg ag hgen hc).mp hfirst
    change Ideal.Quotient.mk (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) P.Z (x.val : X) ^ (0 + 1)) ag = 1
    apply (Ideal.Quotient.mk_eq_one_iff_sub_mem ag).mpr
    simpa only [Nat.zero_add, pow_one] using (Ideal.Quotient.mk_eq_one_iff_sub_mem ag).mp hnorm
  · intro n r s p
    let q := refinedStalkPoint P.Z P.V W rho hWV r s p
    change Ideal.Quotient.mk _ _ * Ideal.Quotient.mk _ _ =
      Ideal.Quotient.mk _ _ * (Ideal.Quotient.mk _ _ * Ideal.Quotient.mk _ _)
    rw [← map_mul, ← map_mul, ← map_mul]
    apply congrArg (Ideal.Quotient.mk _)
    exact (factor r p p.property.2.1).symm.trans
      ((linearized_germ_equation L (rho r) (rho s) q
        ⟨hWL r p.property.2.1, hWL s p.property.2.2⟩).trans
        (congrArg (fun b : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X) =>
          holomorphicConstant 𝓘(ℂ, ℂ × ℂ) ({(p : X)} : Set X) (P.T (rho r) (rho s) q 0 0) * b)
          (factor s p p.property.2.2)))

theorem formal_iff_linearized (P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1))
    (hthin : interior P.Z = ∅) (hadmissible : ∀ W, P.admissible W)
    (control : Main.SmallDivisorControl P.K P.D) :
    HasFormalComparison P ↔ Nonempty (Main.LinearizedSystem P) := by
  constructor
  · intro H
    exact P.linearize (infiniteType_of_formal P H hadmissible) control
  · rintro ⟨L⟩
    exact formal_of_linearized L hthin

theorem formal_iff_infiniteType (P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1))
    (hthin : interior P.Z = ∅) (hadmissible : ∀ W, P.admissible W)
    (control : Main.SmallDivisorControl P.K P.D) :
    HasFormalComparison P ↔ P.InfiniteType := by
  constructor
  · intro H
    exact infiniteType_of_formal P H hadmissible
  · intro H
    obtain ⟨L⟩ := P.linearize H control
    exact formal_of_linearized L hthin

end
end Ueda.Formal


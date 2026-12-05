module

public import UedaTypeLinearization.Main.PrincipalUnits
public import UedaTypeLinearization.Main.ConormalAlgebra
public import Mathlib.RingTheory.Ideal.Cotangent

/-!
# Lifting a rank-one conormal frame

The conormal module here is mathlib's actual `I / I^2`, with scalars `R / I`.
A frame is a linear equivalence, not an assertion of an already chosen
ambient generator. Nakayama's lemma proves that a lift of its basis vector
generates the finitely generated proper ideal in the local ring.
No new background proposition is used.
-/

@[expose] public section
open Set
namespace Ueda
noncomputable section

variable {R : Type*} [CommRing R]

/-- A genuine rank-one frame of the conormal module over the centre ring. -/
abbrev ConormalFrame (I : Ideal R) := (R ⧸ I) ≃ₗ[R ⧸ I] I.Cotangent

/-- A regular principal generator gives the usual conormal frame.
The cancellation hypothesis concerns the ambient ring, not the centre ring. -/
def conormalFrameOfRegularGenerator (I : Ideal R) (g : I)
    (hgen : Ideal.span ({(g : R)} : Set R) = I)
    (hcancel : Function.Injective (fun a : R => a * (g : R))) : ConormalFrame I := by
  let f : (R ⧸ I) →ₗ[R ⧸ I] I.Cotangent :=
    LinearMap.toSpanSingleton (R ⧸ I) I.Cotangent (I.toCotangent g)
  apply LinearEquiv.ofBijective f
  constructor
  · apply (injective_iff_map_eq_zero f).mpr
    intro q hq
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hz : I.toCotangent (a • g) = 0 := by
      rw [map_smul]
      exact hq
    have ha : a ∈ I :=
      (Main.mul_generator_mem_square_iff I g hgen hcancel a).mp
        ((I.toCotangent_eq_zero (a • g)).mp hz)
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
  · intro q
    obtain ⟨x, rfl⟩ := I.toCotangent_surjective q
    have hx : (x : R) ∈ Ideal.span ({(g : R)} : Set R) := hgen.symm ▸ x.property
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hx
    refine ⟨Ideal.Quotient.mk I a, ?_⟩
    change a • I.toCotangent g = I.toCotangent x
    rw [← map_smul]
    apply congrArg I.toCotangent
    apply Subtype.ext
    change a * (g : R) = (x : R)
    rw [ha, mul_comm]

theorem conormalFrameOfRegularGenerator_one (I : Ideal R) (g : I)
    (hgen : Ideal.span ({(g : R)} : Set R) = I)
    (hcancel : Function.Injective (fun a : R => a * (g : R))) :
    conormalFrameOfRegularGenerator I g hgen hcancel 1 = I.toCotangent g := by
  change (1 : R ⧸ I) • I.toCotangent g = I.toCotangent g
  exact one_smul _ _

/-- A representative of a conormal basis generates the full ideal, not
just its quotient. Finite generation and locality are essential here. -/
theorem conormal_lift_generates [IsLocalRing R]
    (I : Ideal R) (hI : I ≠ ⊤) (hfg : I.FG)
    (F : ConormalFrame I) (s : I) (hs : I.toCotangent s = F 1) :
    Ideal.span ({(s : R)} : Set R) = I := by
  apply le_antisymm
  · exact Ideal.span_le.mpr (singleton_subset_iff.mpr s.property)
  · apply Submodule.le_of_le_smul_of_le_jacobson hfg
      ((IsLocalRing.ringJacobson_eq_maximalIdeal R).symm ▸
        IsLocalRing.le_maximalIdeal hI)
    intro x hx
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (F.symm (I.toCotangent ⟨x, hx⟩))
    have heq : I.toCotangent ⟨x, hx⟩ = I.toCotangent (a • s) := by
      rw [map_smul, hs]
      calc
        I.toCotangent ⟨x, hx⟩ = F (Ideal.Quotient.mk I a) := by
          rw [ha, F.apply_symm_apply]
        _ = (Ideal.Quotient.mk I a) • F 1 := by
          rw [← F.map_smul]
          simp
        _ = a • F 1 := rfl
    have hrem : x - a * (s : R) ∈ I ^ 2 := I.toCotangent_eq.mp heq
    have hmul : a * (s : R) ∈ Ideal.span ({(s : R)} : Set R) :=
      Ideal.mul_mem_left _ a (Ideal.subset_span (mem_singleton (s : R)))
    apply Submodule.mem_sup.mpr
    refine ⟨a * (s : R), hmul, x - a * (s : R), ?_, by ring⟩
    simpa only [Ideal.smul_eq_mul, ← pow_two] using hrem

/-- A prescribed conormal basis differs from any existing local defining
generator by an actual ambient unit. The unit is an output. -/
theorem exists_unit_lifting_conormal_frame [IsLocalRing R]
    (I : Ideal R) (hI : I ≠ ⊤) (g : R)
    (hgen : Ideal.span ({g} : Set R) = I) (F : ConormalFrame I) :
    ∃ u : Rˣ, I.toCotangent
      ⟨(u : R) * g, I.mul_mem_left _ (hgen ▸ Ideal.subset_span (mem_singleton g))⟩ = F 1 := by
  obtain ⟨s, hs⟩ := I.toCotangent_surjective (F 1)
  have hfg : I.FG := hgen ▸ Submodule.fg_span_singleton g
  have hsg := conormal_lift_generates I hI hfg F s hs
  obtain ⟨u, hu⟩ := Main.exists_unit_mul_of_span_singleton_eq (s : R) g (hsg.trans hgen.symm)
  refine ⟨u, ?_⟩
  have heq : (⟨(u : R) * g, I.mul_mem_left _
      (hgen ▸ Ideal.subset_span (mem_singleton g))⟩ : I) = s := Subtype.ext hu.symm
  rw [heq]
  exact hs

/-- Equality of actual conormal classes is exactly first-order equality. -/
theorem conormal_transition_iff (I : Ideal R) (s t : I) (a : R) :
    (Ideal.Quotient.mk I a) • I.toCotangent t = I.toCotangent s ↔
      a * (t : R) - (s : R) ∈ I ^ 2 := by
  change a • I.toCotangent t = I.toCotangent s ↔ _
  rw [← map_smul]
  exact I.toCotangent_eq

end
end Ueda

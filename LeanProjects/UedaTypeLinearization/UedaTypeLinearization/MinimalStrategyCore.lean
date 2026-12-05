module

public import UedaTypeLinearization.Theorem38Batch
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Geometry.Manifold.Sheaf.LocallyRingedSpace
public import Mathlib.RingTheory.Filtration
public import Mathlib.Topology.Germ
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Data.Sym.Card
public import Mathlib.Topology.Sets.Opens
public import Mathlib.RingTheory.Ideal.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Ueda minimal-strategy core — conditional geometric endpoint, 2026-11-29

This file combines separately checked components to allow a single .lean
download. It depends on the previously checked Theorem38Batch.lean.

MAIN RESULT: Ueda.theorem38_relative proves the actual finite-cover
linearization conclusion, relative to explicit universal classical inputs.
Ueda.ueda_coefficient_class_well_defined proves equality modulo an actual
Cech coboundary for arbitrary type-m systems in the prescribed first frame.
The independent refined higher-type witnesses are compared with every
current system; their higher coefficients need not match a chosen prefix.

Explicit classical inputs include the lci graded/coefficient-sheaf model,
Stein section powers, compact unitary-flat global section constancy, the
bounded Cech primitive estimate, the chosen coefficient-extension law,
Noetherianity of actual point local rings, and ordinary original-coordinate
Taylor/Cauchy facts. Actual correction, discrepancy bounds, convergence,
analytic inverse realization, defining ideals and finite-overlap transition
equations are derived. The supporting structures spell out these inputs.

This file does NOT instantiate those classical inputs from a complete Lean
definition of a compact reduced lci complex space and the printed
Conditions I--V alone. It does not prove independence under unrelated
changes of flat structure. No missing conclusion is supplied as an axiom.

Classical facts appear as named theorem parameters/structure fields, not
global axioms. #print axioms alone does not audit these parameters.
The source contains no sorry, admit, or newly declared axiom.

Components are kept in separate sections to preserve the scopes of their
original modules. All public theorem names remain Ueda.*.
-/

/- Component: UedaObstruction.lean -/
section Component_UedaObstruction

/-!
# Ueda obstruction comparison over a ringed covering

This file proves the finite-order algebra in Proposition 3.4.  Chart rings
and overlap rings are genuine commutative rings, restriction maps are ring
homomorphisms, and order means membership in powers of the specified ideals.
No invariance or extension of a prescribed prefix is assumed.

The explicit geometric input `FlatLeadingLifts` is the combination of the
lci identification of the associated graded and Lemma 2.4: a global leading
homogeneous section has locally constant coefficients in flat frames.  It
supplies an equivariant polynomial representative of that leading section,
not a new defining system.  All successive changes of defining systems and
the resulting obstruction comparison are proved below.

The separate module `CechDescent` handles actual section restriction and
gluing when an infinite-type witness is given only on a refinement.
-/

namespace Ueda

open Theorem38

universe u v w

/-- Rings of local sections along the center, with their restrictions to
pairwise overlaps.  For a geometric application these are rings of germs
along the corresponding open parts of the center. -/
public structure RingCover (J : Type u) (ι : Type v) where
  Ring : J → Type w
  ring : ∀ j, CommRing (Ring j)
  Overlap : J → J → Type w
  overlapRing : ∀ j k, CommRing (Overlap j k)
  left : ∀ j k, Ring j →+* Overlap j k
  right : ∀ j k, Ring k →+* Overlap j k
  ideal : ∀ j, Ideal (Ring j)
  overlapIdeal : ∀ j k, Ideal (Overlap j k)
  left_mem : ∀ j k x, x ∈ ideal j → left j k x ∈ overlapIdeal j k
  right_mem : ∀ j k x, x ∈ ideal k → right j k x ∈ overlapIdeal j k
  transition : ∀ j k, Matrix ι ι (Overlap j k)

attribute [instance] RingCover.ring RingCover.overlapRing

variable {J : Type u} {ι : Type v} [Fintype ι]

public abbrev LocalSystem (C : RingCover J ι) := ∀ j, ι → C.Ring j
public abbrev LocalPolynomial (C : RingCover J ι) :=
  ∀ j, ι → List (C.Ring j × List ι)

@[expose] public def InIdeal (C : RingCover J ι) (x : LocalSystem C) : Prop :=
  ∀ j i, x j i ∈ C.ideal j

@[expose] public def Agree (C : RingCover J ι) (d : ℕ)
    (x y : LocalSystem C) : Prop :=
  ∀ j i, x j i - y j i ∈ C.ideal j ^ d

/-- Čech sign: transported target minus source. -/
@[expose] public def Discrepancy (C : RingCover J ι) (x : LocalSystem C)
    (j k : J) : ι → C.Overlap j k :=
  (C.transition j k).mulVec (fun i => C.right j k (x k i)) -
    fun i => C.left j k (x j i)

@[expose] public def HasType (C : RingCover J ι) (m : ℕ)
    (x : LocalSystem C) : Prop :=
  ∀ j k i, Discrepancy C x j k i ∈ C.overlapIdeal j k ^ (m + 1)

@[expose] public def polyMap {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (p : List (R × List ι)) : List (S × List ι) :=
  p.map fun t => (f t.1, t.2)

omit [Fintype ι] in
public theorem wordValue_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : ι → R) (w : List ι) :
    f (wordValue x w) = wordValue (fun i => f (x i)) w := by
  induction w with
  | nil => simp [wordValue]
  | cons i w ih => simp [wordValue, ih]

omit [Fintype ι] in
public theorem polynomialValue_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (p : List (R × List ι)) (x : ι → R) :
    f (polynomialValue p x) =
      polynomialValue (polyMap f p) (fun i => f (x i)) := by
  induction p with
  | nil => simp [polyMap, polynomialValue]
  | cons t p ih => simp [polyMap, polynomialValue, wordValue_map, ih]

public theorem map_mem_ideal_pow {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (I : Ideal R) (K : Ideal S)
    (hf : ∀ x, x ∈ I → f x ∈ K) (d : ℕ) {x : R}
    (hx : x ∈ I ^ d) : f x ∈ K ^ d := by
  have hmap : I.map f ≤ K := (Ideal.map_le_iff_le_comap).mpr hf
  have hm : f x ∈ (I ^ d).map f := Ideal.mem_map_of_mem f hx
  rw [Ideal.map_pow] at hm
  exact Ideal.pow_right_mono hmap d hm

/-- The Čech differential respects every ideal-power filtration. -/
public theorem discrepancy_mem_pow (C : RingCover J ι) (d : ℕ)
    (a : LocalSystem C) (ha : Agree C d a 0) :
    ∀ j k i, Discrepancy C a j k i ∈ C.overlapIdeal j k ^ d := by
  intro j k i
  have hl : C.left j k (a j i) ∈ C.overlapIdeal j k ^ d :=
    map_mem_ideal_pow (C.left j k) (C.ideal j) (C.overlapIdeal j k)
      (C.left_mem j k) d (by simpa using ha j i)
  have hr : ∀ l, C.right j k (a k l) ∈ C.overlapIdeal j k ^ d := by
    intro l
    exact map_mem_ideal_pow (C.right j k) (C.ideal k) (C.overlapIdeal j k)
      (C.right_mem j k) d (by simpa using ha k l)
  apply (C.overlapIdeal j k ^ d).sub_mem _ hl
  rw [Matrix.mulVec_apply_eq_sum]
  exact (C.overlapIdeal j k ^ d).sum_mem fun l _ =>
    (C.overlapIdeal j k ^ d).mul_mem_left _ (hr l)

@[expose] public def DegreeAtLeast (C : RingCover J ι) (d : ℕ)
    (P : LocalPolynomial C) : Prop :=
  ∀ j i t, t ∈ P j i → d ≤ t.2.length

@[expose] public def Eval (C : RingCover J ι) (P : LocalPolynomial C)
    (x : LocalSystem C) : LocalSystem C :=
  fun j i => polynomialValue (P j i) (x j)

omit [Fintype ι] in
public theorem eval_mem_order (C : RingCover J ι) (d : ℕ)
    (P : LocalPolynomial C) (hP : DegreeAtLeast C d P)
    (x : LocalSystem C) (hx : InIdeal C x) : Agree C d (Eval C P x) 0 := by
  intro j i
  simpa only [Eval, Pi.zero_apply, sub_zero] using
    polynomialValue_mem_pow (C.ideal j) (P j i) d (hP j i) (x j) (hx j)

/-- Exact polynomial equivariance in overlap rings. -/
@[expose] public def Equivariant (C : RingCover J ι)
    (P : LocalPolynomial C) : Prop :=
  ∀ j k (z : ι → C.Overlap j k) i,
    polynomialValue (polyMap (C.left j k) (P j i)) ((C.transition j k).mulVec z) =
      (C.transition j k).mulVec
        (fun l => polynomialValue (polyMap (C.right j k) (P k l)) z) i

/-- Precise external analytic/algebraic input.  `h` is an arbitrary
I^d-valued cochain with a global degree-d leading term.  The conclusion is
only a flat homogeneous polynomial representative of that term in the
fixed first-order frame `s`.  In geometry this follows from the lci graded
isomorphism and local constancy of global sections of the unitary flat
bundle N ⊗ Sym^d N*. -/
@[expose] public def FlatLeadingLifts (C : RingCover J ι)
    (s : LocalSystem C) : Prop :=
  ∀ d, 2 ≤ d → ∀ h : LocalSystem C,
    Agree C d h 0 → HasType C d h →
    ∃ P : LocalPolynomial C,
      DegreeAtLeast C d P ∧ Equivariant C P ∧ Agree C (d + 1) h (Eval C P s)

/-- Equality of principal discrepancy representatives, before passing to
the quotient by coboundaries. -/
@[expose] public def SamePrincipal (C : RingCover J ι) (m : ℕ)
    (x y : LocalSystem C) : Prop :=
  ∀ j k i, Discrepancy C x j k i - Discrepancy C y j k i ∈
    C.overlapIdeal j k ^ (m + 2)

/-- Equality modulo a degree-(m+1) Čech coboundary, in the actual quotient
by I^(m+2).  The primitive is required to have order m+1. -/
@[expose] public def SameObstruction (C : RingCover J ι) (m : ℕ)
    (x y : LocalSystem C) : Prop :=
  ∃ a : LocalSystem C, Agree C (m + 1) a 0 ∧
    ∀ j k i, Discrepancy C x j k i - Discrepancy C y j k i -
      Discrepancy C a j k i ∈ C.overlapIdeal j k ^ (m + 2)

@[expose] public def ObstructionVanishes (C : RingCover J ι) (m : ℕ)
    (x : LocalSystem C) : Prop := SameObstruction C m x 0

public theorem discrepancy_sub (C : RingCover J ι) (x y : LocalSystem C)
    (j k : J) (i : ι) :
    Discrepancy C (x - y) j k i =
      Discrepancy C x j k i - Discrepancy C y j k i := by
  simp only [Discrepancy, Pi.sub_apply, map_sub, Matrix.mulVec_apply_eq_sum,
    mul_sub, Finset.sum_sub_distrib]
  ring

public theorem discrepancy_add (C : RingCover J ι) (x y : LocalSystem C)
    (j k : J) (i : ι) :
    Discrepancy C (x + y) j k i =
      Discrepancy C x j k i + Discrepancy C y j k i := by
  simp only [Discrepancy, Pi.add_apply, Pi.sub_apply, map_add,
    Matrix.mulVec_apply_eq_sum, mul_add, Finset.sum_add_distrib]
  ring

@[simp] public theorem discrepancy_zero (C : RingCover J ι) (j k : J) (i : ι) :
    Discrepancy C 0 j k i = 0 := by
  simp [Discrepancy, Matrix.mulVec_apply_eq_sum]

omit [Fintype ι] in
public theorem agree_trans (C : RingCover J ι) {d : ℕ}
    {x y z : LocalSystem C} (hxy : Agree C d x y) (hyz : Agree C d y z) :
    Agree C d x z := by
  intro j i
  simpa only [sub_add_sub_cancel] using (C.ideal j ^ d).add_mem (hxy j i) (hyz j i)

omit [Fintype ι] in
public theorem agree_symm (C : RingCover J ι) {d : ℕ}
    {x y : LocalSystem C} (hxy : Agree C d x y) : Agree C d y x := by
  intro j i
  simpa only [neg_sub] using (C.ideal j ^ d).neg_mem (hxy j i)

public theorem samePrincipal_trans (C : RingCover J ι) {m : ℕ}
    {x y z : LocalSystem C} (hxy : SamePrincipal C m x y)
    (hyz : SamePrincipal C m y z) : SamePrincipal C m x z := by
  intro j k i
  simpa only [sub_add_sub_cancel] using
    (C.overlapIdeal j k ^ (m + 2)).add_mem (hxy j k i) (hyz j k i)

omit [Fintype ι] in
private theorem mapped_degree (C : RingCover J ι) {d : ℕ}
    {P : LocalPolynomial C} (hP : DegreeAtLeast C d P) (j k : J) (i : ι)
    (t : C.Overlap j k × List ι)
    (ht : t ∈ polyMap (C.left j k) (P j i)) : d ≤ t.2.length := by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact hP j i u hu

/-- Restricting a polynomial evaluation commutes with the two chart maps. -/
public theorem discrepancy_eval (C : RingCover J ι) (P : LocalPolynomial C)
    (x : LocalSystem C) (j k : J) (i : ι) :
    Discrepancy C (Eval C P x) j k i =
      (C.transition j k).mulVec
        (fun l => polynomialValue (polyMap (C.right j k) (P k l))
          (fun h => C.right j k (x k h))) i -
        polynomialValue (polyMap (C.left j k) (P j i))
          (fun h => C.left j k (x j h)) := by
  simp only [Discrepancy, Eval, Pi.sub_apply, polynomialValue_map]

/-- A flat degree-d polynomial evaluated at a type-m system has discrepancy
of order m+d.  This is the order estimate which preserves the obstruction
when d ≥ 2; it is derived from polynomial evaluation, not postulated. -/
public theorem equivariant_eval_order (C : RingCover J ι)
    (P : LocalPolynomial C) (d m : ℕ)
    (hP : DegreeAtLeast C d P) (hflat : Equivariant C P)
    (x : LocalSystem C) (hx : InIdeal C x) (ht : HasType C m x) :
    ∀ j k i, Discrepancy C (Eval C P x) j k i ∈
      C.overlapIdeal j k ^ (m + d) := by
  intro j k i
  let xl : ι → C.Overlap j k := fun l => C.left j k (x j l)
  let xr : ι → C.Overlap j k := fun l => C.right j k (x k l)
  have hxl : ∀ l, xl l ∈ C.overlapIdeal j k :=
    fun l => C.left_mem j k _ (hx j l)
  have hxr : ∀ l, xr l ∈ C.overlapIdeal j k :=
    fun l => C.right_mem j k _ (hx k l)
  have hT : ∀ l, (C.transition j k).mulVec xr l ∈ C.overlapIdeal j k := by
    intro l
    rw [Matrix.mulVec_apply_eq_sum]
    exact (C.overlapIdeal j k).sum_mem fun h _ =>
      (C.overlapIdeal j k).mul_mem_left _ (hxr h)
  have hdiff : ∀ l, xl l - (C.transition j k).mulVec xr l ∈
      C.overlapIdeal j k ^ (m + 1) := by
    intro l
    simpa only [Discrepancy, Pi.sub_apply, neg_sub] using
      (C.overlapIdeal j k ^ (m + 1)).neg_mem (ht j k l)
  have h := polynomialValue_sub_mem_order (C.overlapIdeal j k)
    (polyMap (C.left j k) (P j i)) d (mapped_degree C hP j k i)
    xl ((C.transition j k).mulVec xr) hxl hT (m + 1) (by omega) hdiff
  have hn := (C.overlapIdeal j k ^ (m + 1 + d - 1)).neg_mem h
  have hexp : m + 1 + d - 1 = m + d := by omega
  rw [hexp, neg_sub, hflat j k xr i] at hn
  simpa only [discrepancy_eval, xl, xr] using hn

/-- One explicit polynomial correction aligns the next degree while
preserving the entire order-(m+1) principal discrepancy. -/
public theorem align_one_degree (C : RingCover J ι)
    (s : LocalSystem C) (hs : InIdeal C s) (hlift : FlatLeadingLifts C s)
    (m d : ℕ) (hd : 2 ≤ d) (hdm : d ≤ m)
    (x v : LocalSystem C) (hx : InIdeal C x) (hv : InIdeal C v)
    (hxs : Agree C 2 x s) (hvs : Agree C 2 v s)
    (htx : HasType C m x) (htv : HasType C m v)
    (hxv : Agree C d x v) :
    ∃ y : LocalSystem C,
      InIdeal C y ∧ Agree C 2 y s ∧ HasType C m y ∧
      Agree C (d + 1) y v ∧ SamePrincipal C m y x := by
  have horder : Agree C d (x - v) 0 := by
    intro j i
    simpa using hxv j i
  have hglue : HasType C d (x - v) := by
    intro j k i
    rw [discrepancy_sub]
    exact Ideal.pow_le_pow_right (by omega : d + 1 ≤ m + 1)
      ((C.overlapIdeal j k ^ (m + 1)).sub_mem (htx j k i) (htv j k i))
  obtain ⟨P, hP, hflat, hlead⟩ := hlift d hd (x - v) horder hglue
  let y : LocalSystem C := x - Eval C P x
  have hPx : ∀ j i, Eval C P x j i ∈ C.ideal j ^ d :=
    fun j i => polynomialValue_mem_pow (C.ideal j) (P j i) d (hP j i)
      (x j) (hx j)
  have hPa : ∀ j k i, Discrepancy C (Eval C P x) j k i ∈
      C.overlapIdeal j k ^ (m + d) := equivariant_eval_order C P d m hP hflat x hx htx
  refine ⟨y, ?_, ?_, ?_, ?_, ?_⟩
  · intro j i
    exact (C.ideal j).sub_mem (hx j i)
      (Ideal.pow_le_self (by omega : d ≠ 0) (hPx j i))
  · intro j i
    have hp2 : Eval C P x j i ∈ C.ideal j ^ 2 :=
      Ideal.pow_le_pow_right hd (hPx j i)
    have he : y j i - s j i = (x j i - s j i) - Eval C P x j i := by
      dsimp [y]
      ring
    rw [he]
    exact (C.ideal j ^ 2).sub_mem (hxs j i) hp2
  · intro j k i
    rw [show y = x - Eval C P x from rfl, discrepancy_sub]
    exact (C.overlapIdeal j k ^ (m + 1)).sub_mem (htx j k i)
      (Ideal.pow_le_pow_right (by omega : m + 1 ≤ m + d) (hPa j k i))
  · intro j i
    have hleadV : ∀ l, x j l - v j l - polynomialValue (P j l) (v j) ∈
        C.ideal j ^ (d + 1) := by
      intro l
      have hargl := polynomialValue_sub_mem_order (C.ideal j) (P j l) d
        (hP j l) (v j) (s j) (hv j) (hs j) 2 (by omega) (hvs j)
      have he : 2 + d - 1 = d + 1 := by omega
      rw [he] at hargl
      have h := (C.ideal j ^ (d + 1)).sub_mem (hlead j l) hargl
      convert h using 1; dsimp [Eval]; ring
    exact polynomial_correction_aligns_jet (C.ideal j) (P j) d hd (hP j)
      (x j) (v j) (hx j) (hv j) (hxv j) hleadV i
  · intro j k i
    have h := Ideal.pow_le_pow_right (by omega : m + 2 ≤ m + d) (hPa j k i)
    have he : Discrepancy C y j k i - Discrepancy C x j k i =
        -Discrepancy C (Eval C P x) j k i := by
      rw [show y = x - Eval C P x from rfl, discrepancy_sub]
      ring
    rw [he]
    exact (C.overlapIdeal j k ^ (m + 2)).neg_mem h

/-- Finite iteration through all lower degrees.  Both the current
system and the reference keep their original first-order frame. -/
public theorem exists_aligned_system (C : RingCover J ι)
    (s : LocalSystem C) (hs : InIdeal C s) (hlift : FlatLeadingLifts C s)
    (m : ℕ) (hm : 1 ≤ m)
    (x v : LocalSystem C) (hx : InIdeal C x) (hv : InIdeal C v)
    (hxs : Agree C 2 x s) (hvs : Agree C 2 v s)
    (htx : HasType C m x) (htv : HasType C m v) :
    ∃ y : LocalSystem C,
      InIdeal C y ∧ Agree C 2 y s ∧ HasType C m y ∧
      Agree C (m + 1) y v ∧ SamePrincipal C m y x := by
  have hstage : ∀ n, n + 2 ≤ m + 1 →
      ∃ y : LocalSystem C,
        InIdeal C y ∧ Agree C 2 y s ∧ HasType C m y ∧
        Agree C (n + 2) y v ∧ SamePrincipal C m y x := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨x, hx, hxs, htx, agree_trans C hxs (agree_symm C hvs), ?_⟩
      intro j k i
      simp
    | succ n ih =>
      intro hn
      obtain ⟨z, hz, hzs, htz, hzv, hzx⟩ := ih (by omega)
      obtain ⟨y, hy, hys, hty, hyv, hyz⟩ := align_one_degree C s hs hlift
        m (n + 2) (by omega) (by omega) z v hz hv hzs hvs htz htv hzv
      exact ⟨y, hy, hys, hty, by convert hyv using 1,
        samePrincipal_trans C hyz hzx⟩
  have h := hstage (m - 1) (by omega)
  have he : m - 1 + 2 = m + 1 := by omega
  simpa only [he] using h

/-- Proposition 3.4, same first-order frames: arbitrary type-m systems
have equal degree-(m+1) obstruction classes. -/
public theorem ueda_obstruction_well_defined (C : RingCover J ι)
    (s : LocalSystem C) (hs : InIdeal C s) (hlift : FlatLeadingLifts C s)
    (m : ℕ) (hm : 1 ≤ m)
    (x v : LocalSystem C) (hx : InIdeal C x) (hv : InIdeal C v)
    (hxs : Agree C 2 x s) (hvs : Agree C 2 v s)
    (htx : HasType C m x) (htv : HasType C m v) :
    SameObstruction C m x v := by
  obtain ⟨y, _hy, _hys, _hty, hyv, hyx⟩ :=
    exists_aligned_system C s hs hlift m hm x v hx hv hxs hvs htx htv
  refine ⟨y - v, ?_, ?_⟩
  · intro j i
    simpa using hyv j i
  · intro j k i
    rw [discrepancy_sub]
    have he : Discrepancy C x j k i - Discrepancy C v j k i -
        (Discrepancy C y j k i - Discrepancy C v j k i) =
        -(Discrepancy C y j k i - Discrepancy C x j k i) := by ring
    rw [he]
    exact (C.overlapIdeal j k ^ (m + 2)).neg_mem (hyx j k i)

/-- A type-(m+1) witness need not share any previously chosen higher
coefficient with the current type-m system.  Their first-order frames alone
suffice to deduce vanishing of the current obstruction. -/
public theorem ueda_vanishing_of_higher_type_witness (C : RingCover J ι)
    (s : LocalSystem C) (hs : InIdeal C s) (hlift : FlatLeadingLifts C s)
    (m : ℕ) (hm : 1 ≤ m)
    (x w : LocalSystem C) (hx : InIdeal C x) (hw : InIdeal C w)
    (hxs : Agree C 2 x s) (hws : Agree C 2 w s)
    (htx : HasType C m x) (htw : HasType C (m + 1) w) :
    ObstructionVanishes C m x := by
  have htw' : HasType C m w := fun j k i =>
    Ideal.pow_le_pow_right (by omega : m + 1 ≤ m + 1 + 1) (htw j k i)
  obtain ⟨a, ha, hdiff⟩ := ueda_obstruction_well_defined C s hs hlift
    m hm x w hx hw hxs hws htx htw'
  refine ⟨a, ha, ?_⟩
  intro j k i
  have h := (C.overlapIdeal j k ^ (m + 2)).add_mem (hdiff j k i) (htw j k i)
  simp only [discrepancy_zero, sub_zero]
  convert h using 1; ring

/-- Quotient-ring reading of the final primitive identity. -/
public theorem obstruction_vanishes_quotient (C : RingCover J ι)
    (m : ℕ) (x : LocalSystem C) (h : ObstructionVanishes C m x) :
    ∃ a : LocalSystem C, Agree C (m + 1) a 0 ∧ ∀ j k i,
      Ideal.Quotient.mk (C.overlapIdeal j k ^ (m + 2)) (Discrepancy C x j k i) =
      Ideal.Quotient.mk (C.overlapIdeal j k ^ (m + 2)) (Discrepancy C a j k i) := by
  obtain ⟨a, ha, he⟩ := h
  refine ⟨a, ha, ?_⟩
  intro j k i
  apply Ideal.Quotient.eq.mpr
  simpa only [discrepancy_zero, sub_zero] using he j k i

/-- Actual quotient-ring valued principal cochains.  A geometric lci
realization identifies the order-(m+1) part with the coefficient sheaf. -/
public abbrev PrincipalCochain (C : RingCover J ι) (m : ℕ) :=
  ∀ j k, ι → C.Overlap j k ⧸ C.overlapIdeal j k ^ (m + 2)

@[expose] public def principalDiscrepancy (C : RingCover J ι) (m : ℕ)
    (x : LocalSystem C) : PrincipalCochain C m :=
  fun j k i => Ideal.Quotient.mk (C.overlapIdeal j k ^ (m + 2))
    (Discrepancy C x j k i)

/-- Degree-(m+1) local cochains form an additive subgroup. -/
@[expose] public def orderCochains (C : RingCover J ι) (d : ℕ) :
    AddSubgroup (LocalSystem C) where
  carrier := {a | Agree C d a 0}
  zero_mem' := by intro j i; simp
  add_mem' := by
    intro a b ha hb j i
    simpa using (C.ideal j ^ d).add_mem (ha j i) (hb j i)
  neg_mem' := by
    intro a ha j i
    simpa using (C.ideal j ^ d).neg_mem (ha j i)

/-- The principal discrepancy is an actual additive homomorphism. -/
@[expose] public def principalDifferential (C : RingCover J ι) (m : ℕ) :
    LocalSystem C →+ PrincipalCochain C m where
  toFun := principalDiscrepancy C m
  map_zero' := by funext j k i; simp [principalDiscrepancy]
  map_add' := by
    intro x y
    funext j k i
    simp only [principalDiscrepancy, discrepancy_add, map_add, Pi.add_apply]

/-- The actual subgroup of degree-(m+1) principal coboundaries. -/
@[expose] public def principalBoundaries (C : RingCover J ι) (m : ℕ) :
    AddSubgroup (PrincipalCochain C m) :=
  ((principalDifferential C m).comp (orderCochains C (m + 1)).subtype).range

/-- The principal cochain modulo degree-(m+1) boundaries.  This is a
concrete quotient group, rather than a name for an unproved invariant.
For type-m systems the geometric Čech realization lands in cocycles. -/
@[expose] public def uedaClass (C : RingCover J ι) (m : ℕ)
    (x : LocalSystem C) : PrincipalCochain C m ⧸ principalBoundaries C m :=
  QuotientAddGroup.mk (principalDiscrepancy C m x)

public theorem uedaClass_eq_of_sameObstruction (C : RingCover J ι)
    (m : ℕ) (x y : LocalSystem C) (h : SameObstruction C m x y) :
    uedaClass C m x = uedaClass C m y := by
  obtain ⟨a, ha, he⟩ := h
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  refine ⟨⟨a, ha⟩, ?_⟩
  funext j k i
  change Ideal.Quotient.mk (C.overlapIdeal j k ^ (m + 2))
      (Discrepancy C a j k i) =
    Ideal.Quotient.mk (C.overlapIdeal j k ^ (m + 2)) (Discrepancy C x j k i) -
      Ideal.Quotient.mk (C.overlapIdeal j k ^ (m + 2)) (Discrepancy C y j k i)
  rw [← map_sub]
  exact (Ideal.Quotient.eq.mpr (he j k i)).symm

public theorem sameObstruction_of_uedaClass_eq (C : RingCover J ι)
    (m : ℕ) (x y : LocalSystem C) (h : uedaClass C m x = uedaClass C m y) :
    SameObstruction C m x y := by
  have hm := QuotientAddGroup.eq_iff_sub_mem.mp h
  obtain ⟨a, ha⟩ := hm
  refine ⟨a.val, a.property, ?_⟩
  intro j k i
  have he := congrArg (fun b : PrincipalCochain C m => b j k i) ha
  change Ideal.Quotient.mk (C.overlapIdeal j k ^ (m + 2))
      (Discrepancy C a.val j k i) =
    Ideal.Quotient.mk (C.overlapIdeal j k ^ (m + 2)) (Discrepancy C x j k i) -
      Ideal.Quotient.mk (C.overlapIdeal j k ^ (m + 2)) (Discrepancy C y j k i) at he
  rw [← map_sub] at he
  exact Ideal.Quotient.eq.mp he.symm

public theorem uedaClass_eq_iff (C : RingCover J ι) (m : ℕ)
    (x y : LocalSystem C) :
    uedaClass C m x = uedaClass C m y ↔ SameObstruction C m x y :=
  ⟨sameObstruction_of_uedaClass_eq C m x y, uedaClass_eq_of_sameObstruction C m x y⟩

/-- The one-step correction equivalence at the level of ambient germs.
The forward implication constructs the new system by subtraction of the
primitive.  Its order is explicitly m+1, so earlier jets are untouched. -/
public theorem obstruction_vanishes_iff_correction (C : RingCover J ι)
    (m : ℕ) (x : LocalSystem C) :
    ObstructionVanishes C m x ↔
      ∃ y : LocalSystem C, Agree C (m + 1) x y ∧ HasType C (m + 1) y := by
  constructor
  · rintro ⟨a, ha, hp⟩
    refine ⟨x - a, ?_, ?_⟩
    · intro j i
      simpa using ha j i
    · intro j k i
      rw [discrepancy_sub]
      simpa only [discrepancy_zero, sub_zero, Nat.add_assoc] using hp j k i
  · rintro ⟨y, hxy, hty⟩
    refine ⟨x - y, ?_, ?_⟩
    · intro j i
      simpa using hxy j i
    · intro j k i
      simp only [discrepancy_zero, sub_zero, discrepancy_sub, sub_sub_cancel]
      simpa only [Nat.add_assoc] using hty j k i

/-- Equality of the actual quotient classes for arbitrary type-m
systems with the same first-order frame. -/
public theorem ueda_class_well_defined (C : RingCover J ι)
    (s : LocalSystem C) (hs : InIdeal C s) (hlift : FlatLeadingLifts C s)
    (m : ℕ) (hm : 1 ≤ m)
    (x v : LocalSystem C) (hx : InIdeal C x) (hv : InIdeal C v)
    (hxs : Agree C 2 x s) (hvs : Agree C 2 v s)
    (htx : HasType C m x) (htv : HasType C m v) :
    uedaClass C m x = uedaClass C m v :=
  uedaClass_eq_of_sameObstruction C m x v
    (ueda_obstruction_well_defined C s hs hlift m hm x v hx hv hxs hvs htx htv)

@[simp] public theorem uedaClass_zero_system (C : RingCover J ι) (m : ℕ) :
    uedaClass C m 0 = 0 := by
  change QuotientAddGroup.mk ((principalDifferential C m) 0) = 0
  simp

public theorem ueda_class_zero_of_higher_type_witness (C : RingCover J ι)
    (s : LocalSystem C) (hs : InIdeal C s) (hlift : FlatLeadingLifts C s)
    (m : ℕ) (hm : 1 ≤ m)
    (x w : LocalSystem C) (hx : InIdeal C x) (hw : InIdeal C w)
    (hxs : Agree C 2 x s) (hws : Agree C 2 w s)
    (htx : HasType C m x) (htw : HasType C (m + 1) w) :
    uedaClass C m x = 0 := by
  have h := uedaClass_eq_of_sameObstruction C m x 0
    (ueda_vanishing_of_higher_type_witness C s hs hlift m hm x w hx hw hxs hws htx htw)
  simpa only [uedaClass_zero_system] using h

end Ueda

end Component_UedaObstruction

/- Component: AnalyticSeries.lean -/
section Component_AnalyticSeries

/-!
# Analytic sums controlled by the scalar majorant

This module concerns actual continuous multilinear maps over `ℂ`, in arbitrary
Banach spaces.  Its sums are functions, rather than formal indeterminates.
The conversion of the manuscript's parameter-dependent coefficient functions
to a jointly convergent series is a separate, explicitly visible interface.
-/

open scoped NNReal ENNReal Topology
open Filter Set

namespace Ueda

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- A scalar majorant bounds the actual operator-norm series. -/
public theorem summable_multilinear_majorant
    (p : FormalMultilinearSeries ℂ E F) (A : ℕ → ℝ) (R : ℝ≥0)
    (hA : ∀ n, ‖p n‖ ≤ A n)
    (hR : Summable (fun n => A n * (R : ℝ) ^ n)) :
    Summable (fun n => ‖p n‖ * (R : ℝ) ^ n) := by
  exact Summable.of_nonneg_of_le
    (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg R.coe_nonneg _))
    (fun n => mul_le_mul_of_nonneg_right (hA n) (pow_nonneg R.coe_nonneg _)) hR

omit [CompleteSpace F] in
/-- The radius is at least every radius at which the scalar majorant converges. -/
public theorem multilinear_majorant_le_radius
    (p : FormalMultilinearSeries ℂ E F) (A : ℕ → ℝ) (R : ℝ≥0)
    (hA : ∀ n, ‖p n‖ ≤ A n)
    (hR : Summable (fun n => A n * (R : ℝ) ^ n)) :
    (R : ℝ≥0∞) ≤ p.radius :=
  p.le_radius_of_summable (summable_multilinear_majorant p A R hA hR)

/-- A positive scalar radius gives an actual analytic function on its ball. -/
public theorem analyticOnNhd_multilinear_majorant
    (p : FormalMultilinearSeries ℂ E F) (A : ℕ → ℝ) (R : ℝ≥0)
    (hA : ∀ n, ‖p n‖ ≤ A n)
    (hR : Summable (fun n => A n * (R : ℝ) ^ n)) :
    AnalyticOnNhd ℂ p.sum (Metric.eball 0 (R : ℝ≥0∞)) := by
  intro x hx
  exact p.analyticOnNhd x
    (lt_of_lt_of_le hx (multilinear_majorant_le_radius p A R hA hR))

/-- This is an actual convergent series, with the stated sum. -/
public theorem hasSum_multilinear_majorant
    (p : FormalMultilinearSeries ℂ E F) (A : ℕ → ℝ) (R : ℝ≥0)
    (hA : ∀ n, ‖p n‖ ≤ A n)
    (hR : Summable (fun n => A n * (R : ℝ) ^ n))
    (x : E) (hx : x ∈ Metric.eball 0 (R : ℝ≥0∞)) :
    HasSum (fun n => p n (fun _ => x)) (p.sum x) := by
  exact p.hasSum (lt_of_lt_of_le hx
    (multilinear_majorant_le_radius p A R hA hR))

/-- Positive-radius summation at the origin has the given multilinear expansion. -/
public theorem hasFPowerSeriesAt_multilinear_majorant
    (p : FormalMultilinearSeries ℂ E F) (A : ℕ → ℝ) (R : ℝ≥0)
    (hRpos : 0 < R) (hA : ∀ n, ‖p n‖ ≤ A n)
    (hR : Summable (fun n => A n * (R : ℝ) ^ n)) :
    HasFPowerSeriesAt p.sum p 0 := by
  exact (p.hasFPowerSeriesOnBall
    (lt_of_lt_of_le (by exact_mod_cast hRpos)
      (multilinear_majorant_le_radius p A R hA hR))).hasFPowerSeriesAt

/-- If the constant and linear terms vanish, the realized analytic sum
vanishes to first order at the center. -/
public theorem multilinear_majorant_zero_first_jet
    (p : FormalMultilinearSeries ℂ E F) (A : ℕ → ℝ) (R : ℝ≥0)
    (hRpos : 0 < R) (hA : ∀ n, ‖p n‖ ≤ A n)
    (hR : Summable (fun n => A n * (R : ℝ) ^ n))
    (hzero : p 0 = 0) (hone : p 1 = 0) :
    p.sum 0 = 0 ∧ HasFDerivAt p.sum (0 : E →L[ℂ] F) 0 := by
  have hp := hasFPowerSeriesAt_multilinear_majorant p A R hRpos hA hR
  constructor
  · simpa [hzero] using (hp.coeff_zero (fun _ => 0)).symm
  · simpa [hone] using hp.hasFDerivAt

omit [CompleteSpace F] in
/-- Pointwise domination, including points on the majorant's boundary. -/
public theorem multilinear_term_norm_le
    (p : FormalMultilinearSeries ℂ E F) (A : ℕ → ℝ) (R : ℝ≥0)
    (hA : ∀ n, ‖p n‖ ≤ A n) (x : E) (hx : ‖x‖ ≤ R) (n : ℕ) :
    ‖p n (fun _ => x)‖ ≤ A n * (R : ℝ) ^ n := by
  calc
    ‖p n (fun _ => x)‖ ≤ ‖p n‖ * ‖x‖ ^ n := by
      simpa using (p n).le_opNorm (fun _ => x)
    _ ≤ A n * (R : ℝ) ^ n :=
      mul_le_mul (hA n) (pow_le_pow_left₀ (norm_nonneg _) hx n)
        (pow_nonneg (norm_nonneg _) _) ((norm_nonneg _).trans (hA n))

/-- The analytic function has the quantitative scalar bound used by the
implicit-function argument. -/
public theorem norm_multilinear_sum_le_majorant
    (p : FormalMultilinearSeries ℂ E F) (A : ℕ → ℝ) (R : ℝ≥0)
    (hA : ∀ n, ‖p n‖ ≤ A n)
    (hR : Summable (fun n => A n * (R : ℝ) ^ n))
    (x : E) (hx : ‖x‖ ≤ R) :
    ‖p.sum x‖ ≤ ∑' n, A n * (R : ℝ) ^ n := by
  have hbound := multilinear_term_norm_le p A R hA x hx
  have hsum : Summable (fun n => ‖p n (fun _ => x)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hR
  exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hbound hR)

end Ueda

end Component_AnalyticSeries

/- Component: AnalyticRealization.lean -/
section Component_AnalyticRealization

/-!
# Actual analytic implicit solutions and separated holomorphic germs

The implicit solutions below are functions between complex Banach spaces.
The sole hypotheses used to construct them are analyticity, a base value,
and the normal derivative.  No realization or linearization conclusion is
assumed.  Algebraic separation is then instantiated on the actual structure
sheaf of the smooth ambient manifold; Noetherianity is an explicit input.
-/

open scoped Topology ContDiff NNReal ENNReal
open Filter Set

namespace Ueda

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- The complex smooth implicit function, with its actual derivative and
local uniqueness.  The choice `n = ∞` agrees with the structure sheaf used
below; the choice `n = ω` is explicitly analytic. -/
public theorem exists_contDiff_implicit_normal
    (f : E × F → F) (a : E) (b : F) (n : ℕ∞ω) (hn : n ≠ 0)
    (hf : ContDiffAt ℂ n f (a, b))
    (hnormal : fderiv ℂ f (a, b) ∘L ContinuousLinearMap.inr ℂ E F =
      ContinuousLinearMap.id ℂ F) :
    ∃ u : E → F,
      ContDiffAt ℂ n u a ∧ u a = b ∧
      (∀ᶠ x in 𝓝 a, f (x, u x) = f (a, b)) ∧
      HasStrictFDerivAt u
        (-(fderiv ℂ f (a, b) ∘L ContinuousLinearMap.inl ℂ E F)) a ∧
      (∀ᶠ p in 𝓝 (a, b), f p = f (a, b) ↔ u p.1 = p.2) := by
  have hi : (fderiv ℂ f (a, b) ∘L ContinuousLinearMap.inr ℂ E F).IsInvertible := by
    rw [hnormal]
    exact ⟨ContinuousLinearEquiv.refl ℂ F, rfl⟩
  refine ⟨hf.implicitFunction hn hi,
    hf.contDiffAt_implicitFunction hn hi,
    hf.implicitFunction_apply_self hn hi,
    hf.eventually_apply_implicitFunction hn hi,
    ?_, hf.eventually_apply_eq_iff_implicitFunction hn hi⟩
  simpa [hnormal] using hf.hasStrictFDerivAt_implicitFunction hn hi

/-- The actual analytic implicit function at a point whose derivative in
the second variable is the identity.  Both the equation and uniqueness
hold on genuine open neighborhoods, expressed here by neighborhood filters. -/
public theorem exists_analytic_implicit_normal
    (f : E × F → F) (a : E) (b : F)
    (hf : AnalyticAt ℂ f (a, b))
    (hnormal : fderiv ℂ f (a, b) ∘L ContinuousLinearMap.inr ℂ E F =
      ContinuousLinearMap.id ℂ F) :
    ∃ u : E → F,
      AnalyticAt ℂ u a ∧ u a = b ∧
      (∀ᶠ x in 𝓝 a, f (x, u x) = f (a, b)) ∧
      HasStrictFDerivAt u
        (-(fderiv ℂ f (a, b) ∘L ContinuousLinearMap.inl ℂ E F)) a ∧
      (∀ᶠ p in 𝓝 (a, b), f p = f (a, b) ↔ u p.1 = p.2) := by
  have hc : ContDiffAt ℂ ω f (a, b) := hf.contDiffAt
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  have hi : (fderiv ℂ f (a, b) ∘L ContinuousLinearMap.inr ℂ E F).IsInvertible := by
    rw [hnormal]
    exact ⟨ContinuousLinearEquiv.refl ℂ F, rfl⟩
  refine ⟨hc.implicitFunction hn hi,
    (hc.contDiffAt_implicitFunction hn hi).analyticAt,
    hc.implicitFunction_apply_self hn hi,
    hc.eventually_apply_implicitFunction hn hi,
    ?_, hc.eventually_apply_eq_iff_implicitFunction hn hi⟩
  simpa [hnormal] using hc.hasStrictFDerivAt_implicitFunction hn hi

/-- An actual holomorphic near-identity equation has a normalized actual
holomorphic solution.  The last conclusion is local uniqueness, including
the parameter variable.  Equality of first derivatives is proved here;
membership of `u-s` in the square of a chosen ideal is a further algebraic
claim, and is not silently identified with this pointwise first-jet result. -/
public theorem exists_analytic_normalized_solution
    (s : E → F) (q : E × F → F) (a : E)
    (hs : AnalyticAt ℂ s a) (hs0 : s a = 0)
    (hq : AnalyticAt ℂ q (a, 0)) (hq0 : q (a, 0) = 0)
    (hq1 : HasFDerivAt q (0 : E × F →L[ℂ] F) (a, 0)) :
    ∃ u : E → F,
      AnalyticAt ℂ u a ∧ u a = 0 ∧
      (∀ᶠ x in 𝓝 a, u x + q (x, u x) = s x) ∧
      HasFDerivAt u (fderiv ℂ s a) a ∧
      (∀ᶠ p in 𝓝 (a, (0 : F)),
        p.2 + q p = s p.1 ↔ u p.1 = p.2) := by
  let f : E × F → F := fun p => p.2 + q p - s p.1
  have hf : AnalyticAt ℂ f (a, 0) :=
    (analyticAt_snd.add hq).sub (hs.comp analyticAt_fst)
  have hdf : fderiv ℂ f (a, 0) =
      ContinuousLinearMap.snd ℂ E F -
        fderiv ℂ s a ∘L ContinuousLinearMap.fst ℂ E F := by
    have h := (hasFDerivAt_snd.add hq1).sub
      (hs.differentiableAt.hasFDerivAt.comp (a, (0 : F)) hasFDerivAt_fst)
    rw [show Prod.snd + q - s ∘ Prod.fst = f by rfl] at h
    simpa using h.fderiv
  have hn : fderiv ℂ f (a, 0) ∘L ContinuousLinearMap.inr ℂ E F =
      ContinuousLinearMap.id ℂ F := by
    rw [hdf]
    ext v
    simp
  obtain ⟨u, hu, hu0, heq, hdu, huniq⟩ :=
    exists_analytic_implicit_normal f a 0 hf hn
  refine ⟨u, hu, hu0, ?_, ?_, ?_⟩
  · filter_upwards [heq] with x hx
    simpa [f, hs0, hq0, sub_eq_zero] using hx
  · convert hdu.hasFDerivAt using 1
    rw [hdf]
    ext v
    simp
  · filter_upwards [huniq] with p hp
    simpa [f, hs0, hq0, sub_eq_zero] using hp

/-- Integrated realization when the actual joint nonlinear series has the
scalar majorant.  The result has arbitrary parameter and normal Banach
spaces, so in particular arbitrary finite complex dimensions. -/
public theorem exists_analytic_solution_of_majorant
    (s : E → F) (hs : AnalyticAt ℂ s 0) (hs0 : s 0 = 0)
    (p : FormalMultilinearSeries ℂ (E × F) F)
    (A : ℕ → ℝ) (R : ℝ≥0) (hRpos : 0 < R)
    (hA : ∀ n, ‖p n‖ ≤ A n)
    (hR : Summable (fun n => A n * (R : ℝ) ^ n))
    (hp0 : p 0 = 0) (hp1 : p 1 = 0) :
    ∃ u : E → F,
      AnalyticAt ℂ u 0 ∧ u 0 = 0 ∧
      (∀ᶠ x in 𝓝 (0 : E), u x + p.sum (x, u x) = s x) ∧
      HasFDerivAt u (fderiv ℂ s 0) 0 ∧
      (∀ᶠ z in 𝓝 (0 : E × F),
        z.2 + p.sum z = s z.1 ↔ u z.1 = z.2) := by
  have hp := hasFPowerSeriesAt_multilinear_majorant p A R hRpos hA hR
  obtain ⟨hz, hd⟩ := multilinear_majorant_zero_first_jet p A R hRpos hA hR hp0 hp1
  exact exists_analytic_normalized_solution s p.sum 0 hs hs0 hp.analyticAt hz hd

/-- The normalized implicit construction for actual complex-smooth
functions, matching the holomorphic structure sheaf. -/
public theorem exists_holomorphic_normalized_solution
    (s : E → F) (q : E × F → F) (a : E)
    (hs : ContDiffAt ℂ ∞ s a) (hs0 : s a = 0)
    (hq : ContDiffAt ℂ ∞ q (a, 0)) (hq0 : q (a, 0) = 0)
    (hq1 : HasFDerivAt q (0 : E × F →L[ℂ] F) (a, 0)) :
    ∃ u : E → F,
      ContDiffAt ℂ ∞ u a ∧ u a = 0 ∧
      (∀ᶠ x in 𝓝 a, u x + q (x, u x) = s x) ∧
      HasFDerivAt u (fderiv ℂ s a) a ∧
      (∀ᶠ p in 𝓝 (a, (0 : F)),
        p.2 + q p = s p.1 ↔ u p.1 = p.2) := by
  let f : E × F → F := fun p => p.2 + q p - s p.1
  have hf : ContDiffAt ℂ ∞ f (a, 0) :=
    (contDiffAt_snd.add hq).sub (hs.comp (a, (0 : F)) contDiffAt_fst)
  have hdf : fderiv ℂ f (a, 0) =
      ContinuousLinearMap.snd ℂ E F -
        fderiv ℂ s a ∘L ContinuousLinearMap.fst ℂ E F := by
    have h := (hasFDerivAt_snd.add hq1).sub
      ((hs.differentiableAt (by simp)).hasFDerivAt.comp (a, (0 : F)) hasFDerivAt_fst)
    rw [show Prod.snd + q - s ∘ Prod.fst = f by rfl] at h
    simpa using h.fderiv
  have hn : fderiv ℂ f (a, 0) ∘L ContinuousLinearMap.inr ℂ E F =
      ContinuousLinearMap.id ℂ F := by
    rw [hdf]
    ext v
    simp
  obtain ⟨u, hu, hu0, heq, hdu, huniq⟩ :=
    exists_contDiff_implicit_normal f a 0 ∞ (by simp) hf hn
  refine ⟨u, hu, hu0, ?_, ?_, ?_⟩
  · filter_upwards [heq] with x hx
    simpa [f, hs0, hq0, sub_eq_zero] using hx
  · convert hdu.hasFDerivAt using 1
    rw [hdf]
    ext v
    simp
  · filter_upwards [huniq] with p hp
    simpa [f, hs0, hq0, sub_eq_zero] using hp

/-- If the equation is holomorphic on a neighborhood, the actual implicit
solution is holomorphic on a common neighborhood as well. The proof
recenters the implicit theorem and uses uniqueness to identify the new
local solution with the original one. It does not infer eventual infinite
smoothness from infinite smoothness at a single point. -/
public theorem eventually_contDiff_implicit_solution
    (f : E × F → F) (a : E) (b : F) (u : E → F)
    (hf : ∀ᶠ z in 𝓝 (a, b), ContDiffAt ℂ ∞ f z)
    (hu : ContinuousAt u a) (hu0 : u a = b)
    (hnormal : (fderiv ℂ f (a, b) ∘L ContinuousLinearMap.inr ℂ E F).IsInvertible)
    (heq : ∀ᶠ x in 𝓝 a, f (x, u x) = f (a, b))
    (huniq : ∀ᶠ z in 𝓝 (a, b), f z = f (a, b) ↔ u z.1 = z.2) :
    ∀ᶠ x in 𝓝 a, ContDiffAt ℂ ∞ u x := by
  have hbase := hf.self_of_nhds
  have hncont : ContinuousAt
      (fun z => fderiv ℂ f z ∘L ContinuousLinearMap.inr ℂ E F) (a, b) :=
    (hbase.continuousAt_fderiv (by simp)).clm_comp continuousAt_const
  have hnnear := hncont.tendsto.eventually hnormal.eventually_nhds
  have hmap : Tendsto (fun x => (x, u x)) (𝓝 a) (𝓝 (a, b)) := by
    simpa only [hu0, id_eq] using (continuousAt_id.prodMk hu).tendsto
  have huniqnear : ∀ᶠ z in 𝓝 (a, b),
      ∀ᶠ w in 𝓝 z, f w = f (a, b) ↔ u w.1 = w.2 :=
    eventually_eventually_nhds.mpr huniq
  filter_upwards [hmap.eventually hf, hmap.eventually hnnear,
    hmap.eventually huniqnear, heq] with x hfx hnx hux hex
  let v : E → F := hfx.implicitFunction (by simp) hnx
  have hv0 : v x = u x := hfx.implicitFunction_apply_self (by simp) hnx
  have hv : ContDiffAt ℂ ∞ v x := hfx.contDiffAt_implicitFunction (by simp) hnx
  have hveq : ∀ᶠ y in 𝓝 x, f (y, v y) = f (x, u x) :=
    hfx.eventually_apply_implicitFunction (by simp) hnx
  have hvmap : Tendsto (fun y => (y, v y)) (𝓝 x) (𝓝 (x, u x)) := by
    simpa only [hv0, id_eq] using (continuousAt_id.prodMk hv.continuousAt).tendsto
  apply hv.congr_of_eventuallyEq
  filter_upwards [hveq, hvmap.eventually hux] with y hy huy
  exact huy.mp (hy.trans hex)

section HolomorphicGerms

open scoped Manifold
open TopologicalSpace Opposite

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [TopologicalSpace H] (I : ModelWithCorners ℂ V H)
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- The actual stalk of complex smooth functions on the ambient manifold.
The field of scalars is `ℂ`, so these are holomorphic functions, not merely
real smooth functions. -/
public abbrev HolomorphicStalk (x : M) : Type :=
  (smoothSheafCommRing I 𝓘(ℂ) M ℂ).presheaf.stalk x

/-- All finite-order congruences imply equality in the actual holomorphic
stalk. Noetherianity of that stalk is the named classical background input;
Krull intersection itself is proved in mathlib. -/
public theorem holomorphic_stalk_eq_of_all_orders (x : M)
    [IsNoetherianRing (HolomorphicStalk I x)]
    (J : Ideal (HolomorphicStalk I x)) (hJ : J ≠ ⊤)
    (f g : HolomorphicStalk I x) (hfg : ∀ n : ℕ, f - g ∈ J ^ n) : f = g := by
  have h : f - g ∈ ⨅ n : ℕ, J ^ n := by
    simpa only [Submodule.mem_iInf] using hfg
  rw [J.iInf_pow_eq_bot_of_isLocalRing hJ] at h
  exact sub_eq_zero.mp h

/-- Vanishing to every order along a proper local ideal yields equality on
a genuine open neighborhood, not only in a formal completion. -/
public theorem holomorphic_sections_eq_near_of_all_orders
    (x : M) [IsNoetherianRing (HolomorphicStalk I x)]
    (U V : Opens (TopCat.of M)) (hxU : x ∈ U) (hxV : x ∈ V)
    (f : (smoothSheafCommRing I 𝓘(ℂ) M ℂ).presheaf.obj (op U))
    (g : (smoothSheafCommRing I 𝓘(ℂ) M ℂ).presheaf.obj (op V))
    (J : Ideal (HolomorphicStalk I x)) (hJ : J ≠ ⊤)
    (hall : ∀ n : ℕ,
      (smoothSheafCommRing I 𝓘(ℂ) M ℂ).presheaf.germ U x hxU f -
        (smoothSheafCommRing I 𝓘(ℂ) M ℂ).presheaf.germ V x hxV g ∈ J ^ n) :
    ∃ (W : Opens (TopCat.of M)) (_hxW : x ∈ W)
      (iU : W ⟶ U) (iV : W ⟶ V),
      (smoothSheafCommRing I 𝓘(ℂ) M ℂ).presheaf.map iU.op f =
        (smoothSheafCommRing I 𝓘(ℂ) M ℂ).presheaf.map iV.op g := by
  apply (smoothSheafCommRing I 𝓘(ℂ) M ℂ).presheaf.germ_eq x hxU hxV f g
  exact holomorphic_stalk_eq_of_all_orders I x J hJ _ _ hall

end HolomorphicGerms

end Ueda

end Component_AnalyticRealization

/- Component: HolomorphicGermCover.lean -/
section Component_HolomorphicGermCover

/-!
# Actual holomorphic germs along a subset of a complex manifold

This module instantiates the ring-cover algebra with genuine holomorphic
functions.  A germ along `S` is a function modulo equality on a neighborhood
of `S`, with a representative holomorphic on such a neighborhood.  The
ambient manifold has an arbitrary complex model; no global Euclidean chart,
smoothness of the center, or holomorphic retraction is imposed.

The vanishing ideal is the ideal of germs whose values on `S` are zero.
For a reduced analytic center this is its defining ideal.  The further lci
identification and unitary-flat leading-section assertion remain explicit
inputs to the obstruction comparison theorem, not fields hidden in this
construction of the rings.
-/

open scoped Topology Manifold ContDiff
open Filter Set

namespace Ueda

universe u v

variable {X : Type u} [TopologicalSpace X]

/-- Restriction of actual function germs to a finer filter. -/
@[expose] public def restrictFunctionGerm {l k : Filter X} (h : k ≤ l) :
    Germ l ℂ →+* Germ k ℂ where
  toFun := Germ.map' id (fun _ _ hf => hf.filter_mono h)
  map_one' := rfl
  map_zero' := rfl
  map_add' f g := Germ.inductionOn₂ f g (fun _ _ => rfl)
  map_mul' f g := Germ.inductionOn₂ f g (fun _ _ => rfl)

@[simp] public theorem restrictFunctionGerm_ofFun {l k : Filter X}
    (h : k ≤ l) (f : X → ℂ) :
    restrictFunctionGerm h (f : Germ l ℂ) = (f : Germ k ℂ) := rfl

@[simp] public theorem restrictFunctionGerm_trans {l k m : Filter X}
    (hkl : k ≤ l) (hmk : m ≤ k) (f : Germ l ℂ) :
    restrictFunctionGerm hmk (restrictFunctionGerm hkl f) =
      restrictFunctionGerm (hmk.trans hkl) f := by
  exact Germ.inductionOn f (fun _ => rfl)

variable {E H : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace H] (I : ModelWithCorners ℂ E H) [ChartedSpace H X]

/-- Subring consisting of germs with a holomorphic representative near `S`.
Smoothness here is over `ℂ`, not real smoothness. -/
@[expose] public def holomorphicAlongSubring (S : Set X) :
    Subring (Germ (𝓝ˢ S) ℂ) where
  carrier := {g | ∃ f : X → ℂ,
    (f : Germ (𝓝ˢ S) ℂ) = g ∧
      ∀ᶠ x in 𝓝ˢ S, ContMDiffAt I 𝓘(ℂ) ∞ f x}
  zero_mem' := ⟨fun _ => 0, rfl, .of_forall (fun _ => contMDiffAt_const)⟩
  one_mem' := ⟨fun _ => 1, rfl, .of_forall (fun _ => contMDiffAt_const)⟩
  add_mem' := by
    rintro a b ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
    refine ⟨f + g, rfl, ?_⟩
    exact (hf.and hg).mono (fun _ hx => hx.1.add hx.2)
  neg_mem' := by
    rintro a ⟨f, rfl, hf⟩
    exact ⟨-f, rfl, hf.mono (fun _ hx => hx.neg)⟩
  mul_mem' := by
    rintro a b ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
    refine ⟨f * g, rfl, ?_⟩
    exact (hf.and hg).mono (fun _ hx => hx.1.mul hx.2)

/-- Actual holomorphic germs along an arbitrary subset of the manifold. -/
public abbrev HolomorphicAlong (S : Set X) := holomorphicAlongSubring I S

/-- Form a holomorphic germ from a function holomorphic near the set. -/
@[expose] public def HolomorphicAlong.ofFun {S : Set X} (f : X → ℂ)
    (hf : ∀ᶠ x in 𝓝ˢ S, ContMDiffAt I 𝓘(ℂ) ∞ f x) :
    HolomorphicAlong I S := ⟨f, f, rfl, hf⟩

/-- Restriction is a genuine ring homomorphism between holomorphic germs. -/
@[expose] public def holomorphicRestriction {S T : Set X} (h : T ⊆ S) :
    HolomorphicAlong I S →+* HolomorphicAlong I T where
  toFun g := ⟨restrictFunctionGerm (nhdsSet_mono h) g.val, by
    obtain ⟨f, hf, hh⟩ := g.property
    refine ⟨f, ?_, hh.filter_mono (nhdsSet_mono h)⟩
    rw [← hf]
    rfl⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' f g := Subtype.ext (map_add (restrictFunctionGerm (nhdsSet_mono h)) f.val g.val)
  map_mul' f g := Subtype.ext (map_mul (restrictFunctionGerm (nhdsSet_mono h)) f.val g.val)

@[simp] public theorem holomorphicRestriction_trans {S T W : Set X}
    (hTS : T ⊆ S) (hWT : W ⊆ T) (f : HolomorphicAlong I S) :
    holomorphicRestriction I hWT (holomorphicRestriction I hTS f) =
      holomorphicRestriction I (hWT.trans hTS) f := by
  apply Subtype.ext
  exact restrictFunctionGerm_trans _ _ _

/-- Point evaluation is well-defined on actual holomorphic germs along `S`. -/
@[expose] public def holomorphicValue {S : Set X} (x : X) (hx : x ∈ S) :
    HolomorphicAlong I S →+* ℂ :=
  Germ.valueRingHom.comp
    ((restrictFunctionGerm (nhds_le_nhdsSet hx)).comp
      (holomorphicAlongSubring I S).subtype)

@[simp] public theorem holomorphicValue_restrict {S T : Set X}
    (h : T ⊆ S) (x : X) (hx : x ∈ T) (f : HolomorphicAlong I S) :
    holomorphicValue I x hx (holomorphicRestriction I h f) =
      holomorphicValue I x (h hx) f := by
  change Germ.value (restrictFunctionGerm (nhds_le_nhdsSet hx)
      (restrictFunctionGerm (nhdsSet_mono h) f.val)) =
    Germ.value (restrictFunctionGerm (nhds_le_nhdsSet (h hx)) f.val)
  rw [restrictFunctionGerm_trans]

/-- Vanishing ideal of the actual center; reducedness in the application
identifies this with the geometric defining ideal. -/
@[expose] public def holomorphicVanishingIdeal (S : Set X) :
    Ideal (HolomorphicAlong I S) :=
  ⨅ x : S, RingHom.ker (holomorphicValue I (x : X) x.property)

public theorem mem_holomorphicVanishingIdeal {S : Set X}
    (f : HolomorphicAlong I S) :
    f ∈ holomorphicVanishingIdeal I S ↔
      ∀ (x : X) (hx : x ∈ S), holomorphicValue I x hx f = 0 := by
  simp only [holomorphicVanishingIdeal, Submodule.mem_iInf, RingHom.mem_ker,
    Subtype.forall]

public theorem holomorphicRestriction_mem_ideal {S T : Set X}
    (h : T ⊆ S) (f : HolomorphicAlong I S)
    (hf : f ∈ holomorphicVanishingIdeal I S) :
    holomorphicRestriction I h f ∈ holomorphicVanishingIdeal I T := by
  rw [mem_holomorphicVanishingIdeal] at hf ⊢
  intro x hx
  rw [holomorphicValue_restrict]
  exact hf x (h hx)

/-- A holomorphic germ at a point with nonzero value is a unit.  Its inverse
is represented by the actual reciprocal holomorphic function. -/
public theorem isUnit_holomorphicAlong_of_value_ne_zero (x : X)
    (f : HolomorphicAlong I {x})
    (hf0 : holomorphicValue I x (mem_singleton x) f ≠ 0) : IsUnit f := by
  obtain ⟨g, hg, hh⟩ := f.property
  have hgp : g x ≠ 0 := by
    change Germ.value (restrictFunctionGerm (nhds_le_nhdsSet (mem_singleton x))
      f.val) ≠ 0 at hf0
    rw [← hg, restrictFunctionGerm_ofFun] at hf0
    exact hf0
  have hh' : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℂ) ∞ g y := by
    simpa only [nhdsSet_singleton] using hh
  have hne : ∀ᶠ y in 𝓝 x, g y ≠ 0 :=
    hh'.self_of_nhds.continuousAt.eventually_ne hgp
  have hinv : ∀ᶠ y in 𝓝ˢ ({x} : Set X),
      ContMDiffAt I 𝓘(ℂ) ∞ (fun z => (g z)⁻¹) y := by
    simpa only [nhdsSet_singleton] using
      (hh'.and hne).mono (fun _ hy => hy.1.inv₀ hy.2)
  refine isUnit_iff_exists_inv.mpr ⟨HolomorphicAlong.ofFun I _ hinv, ?_⟩
  apply Subtype.ext
  change f.val * ((fun y => (g y)⁻¹) : Germ (𝓝ˢ ({x} : Set X)) ℂ) = 1
  rw [← hg]
  apply Germ.coe_eq.mpr
  change ∀ᶠ y in 𝓝ˢ ({x} : Set X), g y * (g y)⁻¹ = 1
  rw [nhdsSet_singleton]
  filter_upwards [hne] with y hy
  exact mul_inv_cancel₀ hy

public instance holomorphicAlong_point_nontrivial (x : X) :
    Nontrivial (HolomorphicAlong I {x}) :=
  (holomorphicValue I x (mem_singleton x)).domain_nontrivial

/-- Locality of the actual holomorphic germ ring is proved here; only its
Noetherianity will be taken as a classical input in the Krull argument. -/
public instance holomorphicAlong_point_isLocalRing (x : X) :
    IsLocalRing (HolomorphicAlong I {x}) := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro f
  by_cases hf : holomorphicValue I x (mem_singleton x) f = 0
  · right
    apply isUnit_holomorphicAlong_of_value_ne_zero
    simp only [map_sub, map_one, hf, sub_zero, ne_eq, one_ne_zero, not_false_eq_true]
  · exact Or.inl (isUnit_holomorphicAlong_of_value_ne_zero I x f hf)

public theorem holomorphicVanishingIdeal_point_ne_top (x : X) :
    holomorphicVanishingIdeal I ({x} : Set X) ≠ ⊤ := by
  intro h
  have hm : (1 : HolomorphicAlong I {x}) ∈ holomorphicVanishingIdeal I {x} := by
    rw [h]
    trivial
  have hz := (mem_holomorphicVanishingIdeal I _).mp hm x (mem_singleton x)
  simpa only [map_one, one_ne_zero] using hz

/-- Krull separation on the actual holomorphic germs at one point. -/
public theorem holomorphicAlong_point_eq_of_all_orders (x : X)
    [IsNoetherianRing (HolomorphicAlong I {x})]
    (f g : HolomorphicAlong I {x})
    (hall : ∀ n : ℕ, f - g ∈ holomorphicVanishingIdeal I {x} ^ n) : f = g := by
  have hm : f - g ∈ ⨅ n : ℕ, holomorphicVanishingIdeal I {x} ^ n := by
    simpa only [Submodule.mem_iInf] using hall
  rw [(holomorphicVanishingIdeal I {x}).iInf_pow_eq_bot_of_isLocalRing
    (holomorphicVanishingIdeal_point_ne_top I x)] at hm
  exact sub_eq_zero.mp hm

/-- All-orders equality along a possibly singular center implies equality
of actual holomorphic germs along that center.  Noetherianity is required
only for the ambient holomorphic local rings at points of the center. -/
public theorem holomorphicAlong_eq_of_all_orders {S : Set X}
    (hnoeth : ∀ x ∈ S, IsNoetherianRing (HolomorphicAlong I {x}))
    (f g : HolomorphicAlong I S)
    (hall : ∀ n : ℕ, f - g ∈ holomorphicVanishingIdeal I S ^ n) : f = g := by
  obtain ⟨f₀, hf, _⟩ := f.property
  obtain ⟨g₀, hg, _⟩ := g.property
  apply Subtype.ext
  rw [← hf, ← hg]
  apply Germ.coe_eq.mpr
  change ∀ᶠ x in 𝓝ˢ S, f₀ x = g₀ x
  rw [eventually_nhdsSet_iff_forall]
  intro x hx
  letI := hnoeth x hx
  have hs : ({x} : Set X) ⊆ S := singleton_subset_iff.mpr hx
  let res := holomorphicRestriction I hs
  have hp : res f = res g := by
    apply holomorphicAlong_point_eq_of_all_orders I x
    intro n
    rw [← map_sub]
    exact map_mem_ideal_pow res (holomorphicVanishingIdeal I S)
      (holomorphicVanishingIdeal I {x})
      (holomorphicRestriction_mem_ideal I hs) n (hall n)
  have hv := congrArg Subtype.val hp
  change restrictFunctionGerm (nhdsSet_mono hs) f.val =
    restrictFunctionGerm (nhdsSet_mono hs) g.val at hv
  rw [← hf, ← hg, restrictFunctionGerm_ofFun, restrictFunctionGerm_ofFun] at hv
  change f₀ =ᶠ[𝓝 x] g₀
  simpa only [nhdsSet_singleton] using Germ.coe_eq.mp hv

variable {J ι : Type u} [Fintype ι]

/-- The actual holomorphic ring cover used by finite-order Ueda comparisons.
The entries of `T` are holomorphic germs on overlaps; the subsequent
geometric inputs specify that they extend the locally constant unitary
transition matrices. -/
@[expose] public def holomorphicRingCover (U : J → Set X)
    (T : ∀ j k, Matrix ι ι (HolomorphicAlong I (U j ∩ U k))) :
    RingCover J ι where
  Ring j := HolomorphicAlong I (U j)
  ring _ := inferInstance
  Overlap j k := HolomorphicAlong I (U j ∩ U k)
  overlapRing _ _ := inferInstance
  left _ _ := holomorphicRestriction I inter_subset_left
  right _ _ := holomorphicRestriction I inter_subset_right
  ideal j := holomorphicVanishingIdeal I (U j)
  overlapIdeal j k := holomorphicVanishingIdeal I (U j ∩ U k)
  left_mem _ _ _ h := holomorphicRestriction_mem_ideal I _ _ h
  right_mem _ _ _ h := holomorphicRestriction_mem_ideal I _ _ h
  transition := T

/-- Equality in this ring means equality on an actual neighborhood of the
whole set, rather than a purely formal equality. -/
public theorem HolomorphicAlong.eq_iff_eventuallyEq {S : Set X}
    (f g : X → ℂ)
    (hf : ∀ᶠ x in 𝓝ˢ S, ContMDiffAt I 𝓘(ℂ) ∞ f x)
    (hg : ∀ᶠ x in 𝓝ˢ S, ContMDiffAt I 𝓘(ℂ) ∞ g x) :
    HolomorphicAlong.ofFun I f hf = HolomorphicAlong.ofFun I g hg ↔
      f =ᶠ[𝓝ˢ S] g := by
  exact Subtype.ext_iff.trans Germ.coe_eq

/-- Extract a genuine open neighborhood from equality of holomorphic germs. -/
public theorem HolomorphicAlong.eq_on_open_neighborhood {S : Set X}
    (f g : X → ℂ)
    (hf : ∀ᶠ x in 𝓝ˢ S, ContMDiffAt I 𝓘(ℂ) ∞ f x)
    (hg : ∀ᶠ x in 𝓝ˢ S, ContMDiffAt I 𝓘(ℂ) ∞ g x)
    (heq : HolomorphicAlong.ofFun I f hf = HolomorphicAlong.ofFun I g hg) :
    ∃ W : Set X, IsOpen W ∧ S ⊆ W ∧ EqOn f g W := by
  exact eventually_nhdsSet_iff_exists.mp
    ((HolomorphicAlong.eq_iff_eventuallyEq I f g hf hg).mp heq)

/-- An actual near-identity holomorphic factorization preserves any proper
local defining ideal and its first-order framing.  In the geometric
application `J` is the stalk `I_{Z,x}`, not the ambient maximal ideal at `x`.
The factor entries and the new functions lie in this same defining ideal;
pointwise vanishing at `x` alone is not substituted for that hypothesis. -/
public theorem holomorphic_normalization_preserves_defining_ideal
    [DecidableEq ι] (x : X)
    (J : Ideal (HolomorphicAlong I {x})) (hJ : J ≠ ⊤)
    (s u : ι → HolomorphicAlong I {x})
    (B : Matrix ι ι (HolomorphicAlong I {x}))
    (hs : s = (1 + B).mulVec u)
    (hgen : Ideal.span (Set.range s) = J)
    (hu : ∀ i, u i ∈ J)
    (hB : ∀ i j, B i j ∈ J) :
    Ideal.span (Set.range u) = J ∧
      ∀ i, u i - s i ∈ J ^ 2 := by
  have hunit : IsUnit (1 + B) :=
    Theorem38.isUnit_one_add_matrix_of_mem_maximalIdeal B fun i j =>
      IsLocalRing.le_maximalIdeal hJ (hB i j)
  have heq := Theorem38.span_mulVec_eq_of_isUnit (1 + B) hunit u
  rw [← hs] at heq
  refine ⟨heq.symm.trans hgen, ?_⟩
  intro i
  rw [hs]
  have h := Theorem38.near_identity_sub_mem_square J B u hB hu i
  simpa only [neg_sub] using (J ^ 2).neg_mem h

end Ueda

end Component_HolomorphicGermCover

/- Component: FischerPolynomial.lean -/
section Component_FischerPolynomial

/-!
# Homogeneous polynomials and the modified Fischer norm

This module uses actual multivariate polynomials.  Ordered coefficient tensors
are mapped to polynomials by summing their monomials, and the multiplicity of a
multi-index is computed exactly.  The weighting is the modified Fischer
weight `α! / q!`, with no dimension-dependent change of norm.
-/

namespace Ueda

open scoped BigOperators

noncomputable section

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

/-- The exponent of the monomial indexed by an ordered word. -/
@[expose] public def wordExponent {q : ℕ} (v : Fin q → ι) : ι →₀ ℕ :=
  ∑ k, Finsupp.single (v k) 1

@[simp] public theorem wordExponent_degree {q : ℕ} (v : Fin q → ι) :
    (wordExponent v).degree = q := by
  simp [wordExponent]

/-- The finite set of all degree-`q` multi-indices. -/
@[expose] public def homogeneousIndices (ι : Type*) [Fintype ι] [DecidableEq ι]
    (q : ℕ) : Finset (ι →₀ ℕ) :=
  Finset.univ.image (wordExponent (ι := ι) (q := q))

/-- The monomial corresponding to a word is its product of variables. -/
public theorem monomial_wordExponent {q : ℕ} (v : Fin q → ι) :
    (MvPolynomial.monomial (wordExponent v) (1 : ℂ)) =
      ∏ k, MvPolynomial.X (v k) := by
  simp only [wordExponent, MvPolynomial.monomial_sum_one, MvPolynomial.X]

/-- The word expansion of a power of the sum of all variables. -/
public theorem sum_word_monomials (q : ℕ) :
    (∑ v : Fin q → ι, MvPolynomial.monomial (wordExponent v) (1 : ℕ)) =
      (∑ i : ι, MvPolynomial.X i) ^ q := by
  have h (v : Fin q → ι) :
      (MvPolynomial.monomial (wordExponent v) (1 : ℕ)) =
        ∏ k, MvPolynomial.X (v k) := by
    simp only [wordExponent, MvPolynomial.monomial_sum_one, MvPolynomial.X]
  simp_rw [h]
  rw [← Fintype.prod_sum]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- Exactly `α.multinomial` ordered words represent a degree-`q` multi-index. -/
public theorem wordExponent_fiber_card (q : ℕ) (d : ι →₀ ℕ) :
    (Finset.univ.filter (fun v : Fin q → ι => wordExponent v = d)).card =
      if d.degree = q then d.multinomial else 0 := by
  have h := congrArg (fun p : MvPolynomial ι ℕ => p.coeff d)
    (sum_word_monomials (ι := ι) q)
  simpa only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    MvPolynomial.coeff_sum_X_pow_of_fintype, Finsupp.degree_apply,
    Finsupp.sum, Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_id] using h

public theorem mem_homogeneousIndices (q : ℕ) (d : ι →₀ ℕ) :
    d ∈ homogeneousIndices ι q ↔ d.degree = q := by
  constructor
  · intro hd
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hd
    exact wordExponent_degree v
  · intro hd
    have hc : 0 < (Finset.univ.filter
        (fun v : Fin q → ι => wordExponent v = d)).card := by
      rw [wordExponent_fiber_card, if_pos hd]
      exact Nat.multinomial_pos _ _
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hc
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩

/-- The explicit modified Fischer weight `α! / q!`. -/
@[expose] public def fischerWeight (q : ℕ) (d : ι →₀ ℕ) : ℝ :=
  ((d.prod (fun _ n => n.factorial) : ℕ) : ℝ) / (q.factorial : ℝ)

public theorem fischerWeight_nonneg (q : ℕ) (d : ι →₀ ℕ) :
    0 ≤ fischerWeight q d := by
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- A multi-index of the right degree has weight the reciprocal of its word count. -/
public theorem fischerWeight_eq_inv_multinomial (q : ℕ) (d : ι →₀ ℕ)
    (hd : d.degree = q) :
    fischerWeight q d = (d.multinomial : ℝ)⁻¹ := by
  have hm : 0 < d.multinomial := Nat.multinomial_pos _ _
  have hs : ((d.prod (fun _ n => n.factorial) : ℕ) : ℝ) * (d.multinomial : ℝ) =
      (q.factorial : ℝ) := by
    have h := Nat.multinomial_spec d.support d
    change (d.prod (fun _ n => n.factorial)) * d.multinomial = d.degree.factorial at h
    rw [hd] at h
    exact_mod_cast h
  have hm' : (d.multinomial : ℝ) ≠ 0 := by positivity
  have hq : (q.factorial : ℝ) ≠ 0 := by positivity
  dsimp [fischerWeight]
  apply (div_eq_iff hq).2
  rw [← hs]
  field_simp

/-- Sum the monomials of an ordered coefficient tensor. -/
@[expose] public def tensorPolynomial (q : ℕ) (a : (Fin q → ι) → ℂ) :
    MvPolynomial ι ℂ :=
  ∑ v, MvPolynomial.monomial (wordExponent v) (a v)

public theorem coeff_tensorPolynomial (q : ℕ) (a : (Fin q → ι) → ℂ)
    (d : ι →₀ ℕ) :
    (tensorPolynomial q a).coeff d =
      ∑ v ∈ Finset.univ.filter (fun v : Fin q → ι => wordExponent v = d), a v := by
  simp [tensorPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    Finset.sum_filter]

/-- The squared Fischer norm of the degree-`q` components of a vector polynomial. -/
@[expose] public def fischerEnergy [Fintype α] (q : ℕ)
    (P : α → MvPolynomial ι ℂ) : ℝ :=
  ∑ o, ∑ d ∈ homogeneousIndices ι q, fischerWeight q d * ‖(P o).coeff d‖ ^ 2

@[expose] public def fischerNorm [Fintype α] (q : ℕ)
    (P : α → MvPolynomial ι ℂ) : ℝ :=
  Real.sqrt (fischerEnergy q P)

public theorem fischerEnergy_nonneg [Fintype α] (q : ℕ)
    (P : α → MvPolynomial ι ℂ) : 0 ≤ fischerEnergy q P := by
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (fischerWeight_nonneg _ _) (sq_nonneg _)

/-- Canonical symmetric tensor: each word receives its coefficient divided by
the number of words with the same exponent. -/
@[expose] public def polynomialTensor (q : ℕ) (P : α → MvPolynomial ι ℂ)
    (o : α) (v : Fin q → ι) : ℂ :=
  (P o).coeff (wordExponent v) / ((wordExponent v).multinomial : ℂ)

/-- Group any word-indexed finite sum by its exponent. -/
public theorem sum_word_fibers {M : Type*} [AddCommMonoid M]
    (q : ℕ) (a : (Fin q → ι) → M) :
    (∑ d ∈ homogeneousIndices ι q,
      ∑ v ∈ Finset.univ.filter (fun v : Fin q → ι => wordExponent v = d), a v) =
      ∑ v, a v := by
  apply Finset.sum_fiberwise_of_maps_to
  intro v hv
  exact Finset.mem_image_of_mem wordExponent hv

/-- The canonical tensor has exactly the weighted Fischer energy. -/
public theorem polynomialTensor_energy [Fintype α] (q : ℕ)
    (P : α → MvPolynomial ι ℂ) :
    (∑ o, ∑ v : Fin q → ι, ‖polynomialTensor q P o v‖ ^ 2) =
      fischerEnergy q P := by
  unfold fischerEnergy
  apply Finset.sum_congr rfl
  intro o ho
  rw [← sum_word_fibers q]
  apply Finset.sum_congr rfl
  intro d hd
  have hdegree := (mem_homogeneousIndices q d).1 hd
  have hm : 0 < d.multinomial := Nat.multinomial_pos _ _
  have hm' : (d.multinomial : ℝ) ≠ 0 := by positivity
  have heq :
      (∑ v ∈ Finset.univ.filter (fun v : Fin q → ι => wordExponent v = d),
        ‖polynomialTensor q P o v‖ ^ 2) =
      (d.multinomial : ℝ) * (‖(P o).coeff d‖ / (d.multinomial : ℝ)) ^ 2 := by
    calc
      _ = ∑ v ∈ Finset.univ.filter (fun v : Fin q → ι => wordExponent v = d),
          (‖(P o).coeff d‖ / (d.multinomial : ℝ)) ^ 2 := by
        apply Finset.sum_congr rfl
        intro v hv
        have hvd := (Finset.mem_filter.mp hv).2
        simp [polynomialTensor, hvd, norm_div]
      _ = _ := by simp [wordExponent_fiber_card, hdegree]
  rw [heq, fischerWeight_eq_inv_multinomial q d hdegree]
  field_simp

/-- Recovering coefficients from the canonical tensor extracts precisely degree `q`. -/
public theorem coeff_tensorPolynomial_polynomialTensor (q : ℕ)
    (P : α → MvPolynomial ι ℂ) (o : α) (d : ι →₀ ℕ) :
    (tensorPolynomial q (polynomialTensor q P o)).coeff d =
      if d.degree = q then (P o).coeff d else 0 := by
  rw [coeff_tensorPolynomial]
  have heq :
      (∑ v ∈ Finset.univ.filter (fun v : Fin q → ι => wordExponent v = d),
        polynomialTensor q P o v) =
      ((Finset.univ.filter (fun v : Fin q → ι => wordExponent v = d)).card : ℂ) *
        ((P o).coeff d / (d.multinomial : ℂ)) := by
    calc
      _ = ∑ v ∈ Finset.univ.filter (fun v : Fin q → ι => wordExponent v = d),
          ((P o).coeff d / (d.multinomial : ℂ)) := by
        apply Finset.sum_congr rfl
        intro v hv
        simp [polynomialTensor, (Finset.mem_filter.mp hv).2]
      _ = _ := by simp
  rw [heq, wordExponent_fiber_card]
  split_ifs with hd
  · have hm : (d.multinomial : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (Nat.multinomial_pos d.support d))
    field_simp
  · simp

/-- A coefficient-based statement of exact homogeneity, allowing the zero polynomial. -/
@[expose] public def VectorHomogeneous (q : ℕ) (P : α → MvPolynomial ι ℂ) : Prop :=
  ∀ o d, (P o).coeff d ≠ 0 → d.degree = q

/-- Canonical tensors reconstruct actual homogeneous vector polynomials. -/
public theorem tensorPolynomial_polynomialTensor (q : ℕ)
    (P : α → MvPolynomial ι ℂ) (hP : VectorHomogeneous q P) (o : α) :
    tensorPolynomial q (polynomialTensor q P o) = P o := by
  ext d
  rw [coeff_tensorPolynomial_polynomialTensor]
  split_ifs with hd
  · rfl
  · symm
    by_contra hne
    exact hd (hP o d hne)

private theorem norm_sum_sq_le_card {β : Type*} (s : Finset β) (a : β → ℂ) :
    ‖∑ i ∈ s, a i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖a i‖ ^ 2 := by
  have ht := norm_sum_le s a
  have hc := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖a i‖)
  calc
    ‖∑ i ∈ s, a i‖ ^ 2 ≤ (∑ i ∈ s, ‖a i‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)).2 ht
    _ ≤ (s.card : ℝ) * ∑ i ∈ s, ‖a i‖ ^ 2 := by simpa using hc

/-- Passing from any ordered tensor to its polynomial cannot increase the
Fischer energy.  This is the concrete coefficient version of symmetrization. -/
public theorem tensorPolynomial_energy_le [Fintype α] (q : ℕ)
    (a : α → (Fin q → ι) → ℂ) :
    fischerEnergy q (fun o => tensorPolynomial q (a o)) ≤
      ∑ o, ∑ v : Fin q → ι, ‖a o v‖ ^ 2 := by
  unfold fischerEnergy
  apply Finset.sum_le_sum
  intro o ho
  rw [← sum_word_fibers q]
  apply Finset.sum_le_sum
  intro d hd
  have hdegree := (mem_homogeneousIndices q d).1 hd
  have hm : 0 < d.multinomial := Nat.multinomial_pos _ _
  have hm' : (d.multinomial : ℝ) ≠ 0 := by positivity
  rw [coeff_tensorPolynomial, fischerWeight_eq_inv_multinomial q d hdegree]
  calc
    _ ≤ (d.multinomial : ℝ)⁻¹ *
        (((Finset.univ.filter (fun v : Fin q → ι => wordExponent v = d)).card : ℝ) *
          ∑ v ∈ Finset.univ.filter (fun v : Fin q → ι => wordExponent v = d),
            ‖a o v‖ ^ 2) := by
      exact mul_le_mul_of_nonneg_left (norm_sum_sq_le_card _ (a o)) (by positivity)
    _ = _ := by rw [wordExponent_fiber_card, ite_eq_left hdegree]; field_simp

/-- The norm estimate for the polynomial represented by an arbitrary ordered tensor. -/
public theorem tensorPolynomial_norm_le [Fintype α] (q : ℕ)
    (a : α → (Fin q → ι) → ℂ) :
    fischerNorm q (fun o => tensorPolynomial q (a o)) ≤
      Real.sqrt (∑ o, ∑ v : Fin q → ι, ‖a o v‖ ^ 2) := by
  exact Real.sqrt_le_sqrt (tensorPolynomial_energy_le q a)

public theorem eval_tensorPolynomial (q : ℕ) (a : (Fin q → ι) → ℂ)
    (x : ι → ℂ) :
    MvPolynomial.eval x (tensorPolynomial q a) =
      ∑ v : Fin q → ι, a v * ∏ k, x (v k) := by
  simp [tensorPolynomial, wordExponent, MvPolynomial.monomial_sum_index,
    MvPolynomial.eval_monomial]

/-- Point evaluation of an actual homogeneous polynomial, with the exact
Euclidean input/output norms and the modified Fischer norm. -/
public theorem polynomial_evaluation_energy_le [Fintype α] (q : ℕ)
    (P : α → MvPolynomial ι ℂ) (hP : VectorHomogeneous q P) (x : ι → ℂ) :
    (∑ o, ‖MvPolynomial.eval x (P o)‖ ^ 2) ≤
      fischerEnergy q P * (∑ i, ‖x i‖ ^ 2) ^ q := by
  have h := Theorem38.tensor_evaluation_energy_le q (polynomialTensor q P) x
  rw [polynomialTensor_energy] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro o ho
  rw [← eval_tensorPolynomial, tensorPolynomial_polynomialTensor q P hP]

/-- The corresponding Euclidean evaluation bound. -/
public theorem polynomial_evaluation_norm_le [Fintype α] (q : ℕ)
    (P : α → MvPolynomial ι ℂ) (hP : VectorHomogeneous q P) (x : ι → ℂ) :
    Real.sqrt (∑ o, ‖MvPolynomial.eval x (P o)‖ ^ 2) ≤
      fischerNorm q P * (Real.sqrt (∑ i, ‖x i‖ ^ 2)) ^ q := by
  calc
    _ ≤ Real.sqrt (fischerEnergy q P * (∑ i, ‖x i‖ ^ 2) ^ q) :=
      Real.sqrt_le_sqrt (polynomial_evaluation_energy_le q P hP x)
    _ = _ := by
      rw [Real.sqrt_mul (fischerEnergy_nonneg q P)]
      have hp (m : ℕ) : Real.sqrt ((∑ i, ‖x i‖ ^ 2) ^ m) =
          (Real.sqrt (∑ i, ‖x i‖ ^ 2)) ^ m := by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, Real.sqrt_mul (pow_nonneg
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) m), ih, pow_succ]
      rw [hp]
      rfl

/-- The continuous multilinear map of an ordered coefficient tensor on
Euclidean spaces.  The input and output use their Euclidean, not supremum, norms. -/
@[expose] public def tensorContinuousMultilinear [Fintype α] (q : ℕ)
    (a : α → (Fin q → ι) → ℂ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin q => EuclideanSpace ℂ ι)
      (EuclideanSpace ℂ α) :=
  ∑ v : Fin q → ι,
    ContinuousMultilinearMap.compContinuousLinearMap
      (ContinuousMultilinearMap.mkPiRing ℂ (Fin q) (WithLp.toLp 2 (fun o => a o v)))
      (fun k => EuclideanSpace.proj (v k))

public theorem tensorContinuousMultilinear_apply [Fintype α] (q : ℕ)
    (a : α → (Fin q → ι) → ℂ) (x : Fin q → EuclideanSpace ℂ ι) (o : α) :
    tensorContinuousMultilinear q a x o =
      ∑ v : Fin q → ι, a o v * ∏ k, x k (v k) := by
  simp [tensorContinuousMultilinear, ContinuousMultilinearMap.mkPiRing_apply, mul_comm]

/-- The operator norm is bounded by the Hilbert--Schmidt norm of the tensor. -/
public theorem tensorContinuousMultilinear_norm_le [Fintype α] (q : ℕ)
    (a : α → (Fin q → ι) → ℂ) :
    ‖tensorContinuousMultilinear q a‖ ≤
      Real.sqrt (∑ o, ∑ v : Fin q → ι, ‖a o v‖ ^ 2) := by
  apply ContinuousMultilinearMap.opNorm_le_bound (Real.sqrt_nonneg _)
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _))).mp
  rw [EuclideanSpace.norm_sq_eq, mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _), ← Finset.prod_pow]
  simp_rw [tensorContinuousMultilinear_apply, EuclideanSpace.norm_sq_eq]
  exact Theorem38.tensor_multilinear_evaluation_energy_le a (fun k i => x k i)

/-- Canonical multilinear representation of the degree-`q` part of a vector polynomial. -/
@[expose] public def polynomialContinuousMultilinear [Fintype α] (q : ℕ)
    (P : α → MvPolynomial ι ℂ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin q => EuclideanSpace ℂ ι)
      (EuclideanSpace ℂ α) :=
  tensorContinuousMultilinear q (polynomialTensor q P)

/-- The exact modified Fischer norm controls the canonical operator norm. -/
public theorem polynomialContinuousMultilinear_norm_le [Fintype α] (q : ℕ)
    (P : α → MvPolynomial ι ℂ) :
    ‖polynomialContinuousMultilinear q P‖ ≤ fischerNorm q P := by
  have h := tensorContinuousMultilinear_norm_le q (polynomialTensor q P)
  rw [polynomialTensor_energy] at h
  exact h

/-- On the diagonal the canonical map evaluates the actual homogeneous polynomial. -/
public theorem polynomialContinuousMultilinear_diagonal [Fintype α] (q : ℕ)
    (P : α → MvPolynomial ι ℂ) (hP : VectorHomogeneous q P)
    (x : EuclideanSpace ℂ ι) (o : α) :
    polynomialContinuousMultilinear q P (fun _ => x) o =
      MvPolynomial.eval (fun i => x i) (P o) := by
  rw [polynomialContinuousMultilinear, tensorContinuousMultilinear_apply,
    ← eval_tensorPolynomial, tensorPolynomial_polynomialTensor q P hP]

/-- The canonical coefficient tensor as an actual Euclidean vector. -/
@[expose] public def polynomialTensorL2 [Fintype α] (q : ℕ)
    (P : α → MvPolynomial ι ℂ) : EuclideanSpace ℂ (α × (Fin q → ι)) :=
  WithLp.toLp 2 (fun ov => polynomialTensor q P ov.1 ov.2)

public theorem norm_polynomialTensorL2 [Fintype α] (q : ℕ)
    (P : α → MvPolynomial ι ℂ) :
    ‖polynomialTensorL2 q P‖ = fischerNorm q P := by
  rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
  change Real.sqrt (∑ o, ∑ v, ‖polynomialTensor q P o v‖ ^ 2) = _
  rw [polynomialTensor_energy]
  rfl

public theorem polynomialTensorL2_add [Fintype α] (q : ℕ)
    (P Q : α → MvPolynomial ι ℂ) :
    polynomialTensorL2 q (fun o => P o + Q o) =
      polynomialTensorL2 q P + polynomialTensorL2 q Q := by
  ext ov
  simp [polynomialTensorL2, polynomialTensor, add_div]

public theorem fischerNorm_add_le [Fintype α] (q : ℕ)
    (P Q : α → MvPolynomial ι ℂ) :
    fischerNorm q (fun o => P o + Q o) ≤ fischerNorm q P + fischerNorm q Q := by
  simpa only [← norm_polynomialTensorL2, polynomialTensorL2_add] using
    norm_add_le (polynomialTensorL2 q P) (polynomialTensorL2 q Q)

@[simp] public theorem fischerNorm_zero [Fintype α] (q : ℕ) :
    fischerNorm q (fun _ : α => (0 : MvPolynomial ι ℂ)) = 0 := by
  simp [fischerNorm, fischerEnergy]

/-- The triangle inequality for any finite sum of actual vector polynomials. -/
public theorem fischerNorm_sum_le {β : Type*} [Fintype α] (q : ℕ)
    (s : Finset β) (P : β → α → MvPolynomial ι ℂ) :
    fischerNorm q (fun o => ∑ b ∈ s, P b o) ≤
      ∑ b ∈ s, fischerNorm q (P b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (fischerNorm_add_le q (P b) (fun o => ∑ j ∈ s, P j o)).trans
      (add_le_add le_rfl ih)

/-- The tensor realization is linear in its finite coefficient vector. -/
@[expose] public def tensorMultilinearLinear [Fintype α] (q : ℕ) :
    EuclideanSpace ℂ (α × (Fin q → ι)) →ₗ[ℂ]
      ContinuousMultilinearMap ℂ (fun _ : Fin q => EuclideanSpace ℂ ι)
        (EuclideanSpace ℂ α) where
  toFun a := tensorContinuousMultilinear q (fun o v => a (o, v))
  map_add' a b := by
    ext x o
    simp [tensorContinuousMultilinear_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    ext x o
    simp [tensorContinuousMultilinear_apply, mul_assoc, Finset.mul_sum]

public theorem tensorMultilinearLinear_bound [Fintype α] (q : ℕ)
    (a : EuclideanSpace ℂ (α × (Fin q → ι))) :
    ‖tensorMultilinearLinear (ι := ι) (α := α) q a‖ ≤ 1 * ‖a‖ := by
  change ‖tensorContinuousMultilinear q (fun o v => a (o, v))‖ ≤ 1 * ‖a‖
  rw [one_mul, EuclideanSpace.norm_eq, Fintype.sum_prod_type]
  exact tensorContinuousMultilinear_norm_le q (fun o v => a (o, v))

/-- The coefficient-to-multilinear-map conversion as a bounded linear map. -/
@[expose] public def tensorMultilinearCLM [Fintype α] (q : ℕ) :
    EuclideanSpace ℂ (α × (Fin q → ι)) →L[ℂ]
      ContinuousMultilinearMap ℂ (fun _ : Fin q => EuclideanSpace ℂ ι)
        (EuclideanSpace ℂ α) :=
  (tensorMultilinearLinear (ι := ι) (α := α) q).mkContinuous 1
    (tensorMultilinearLinear_bound q)

public theorem tensorMultilinearCLM_polynomialTensorL2 [Fintype α] (q : ℕ)
    (P : α → MvPolynomial ι ℂ) :
    tensorMultilinearCLM (ι := ι) (α := α) q (polynomialTensorL2 q P) =
      polynomialContinuousMultilinear q P := rfl

/-- Holomorphic/smooth dependence of finitely many polynomial coefficients
gives the same dependence of the continuous multilinear representation.
The assertion is on the actual parameter domain, with no analyticity field. -/
public theorem contDiffOn_polynomialContinuousMultilinear
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype α]
    (q : ℕ) {m : WithTop ℕ∞} (P : E → α → MvPolynomial ι ℂ) (s : Set E)
    (hP : ∀ o d, ContDiffOn ℂ m (fun p => (P p o).coeff d) s) :
    ContDiffOn ℂ m (fun p => polynomialContinuousMultilinear q (P p)) s := by
  have hT : ContDiffOn ℂ m (fun p => polynomialTensorL2 q (P p)) s := by
    apply (contDiffOn_piLp 2).2
    intro ov
    change ContDiffOn ℂ m (fun p => (P p ov.1).coeff (wordExponent ov.2) /
      ((wordExponent ov.2).multinomial : ℂ)) s
    exact (hP ov.1 (wordExponent ov.2)).div_const _
  simpa only [Function.comp_def, tensorMultilinearCLM_polynomialTensorL2] using
    (tensorMultilinearCLM (ι := ι) (α := α) q).contDiff.comp_contDiffOn hT

end

end Ueda

end Component_FischerPolynomial

/- Component: FiniteHilbertExtension.lean -/
section Component_FiniteHilbertExtension

/-!
# Scalar bounded extension implies finite Hilbert-valued bounded extension

All functions are actual functions on a complex manifold.  The center may
be an arbitrary subset, with local holomorphic restrictions understood by
ambient representatives.  Scalar extensions are chosen separately in an
orthonormal coordinate basis.  No linear extension operator is assumed.
-/

open scoped BigOperators Manifold ContDiff
open Set

namespace Ueda

noncomputable section

variable {X E H : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
  (I : ModelWithCorners ℂ E H) [ChartedSpace H X]

/-- A function on a possibly singular center is locally the restriction of
an ambient holomorphic function.  Values away from the center are irrelevant. -/
@[expose] public def LocallyHolomorphicOnSubset (S : Set X) (a : X → ℂ) : Prop :=
  ∀ x ∈ S, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∃ f : X → ℂ,
    ContMDiffOn I 𝓘(ℂ) ∞ f W ∧ EqOn f a (S ∩ W)

/-- The scalar bounded extension condition.  The bound holds for every
nonnegative input bound with the same constant `D`; no linearity is required. -/
public structure ScalarBoundedHolomorphicExtension (S V : Set X) (D : ℝ) : Prop where
  ambient_open : IsOpen V
  center_subset : S ⊆ V
  factor_nonneg : 0 ≤ D
  extend : ∀ (a : X → ℂ), LocallyHolomorphicOnSubset I S a →
    ∀ A : ℝ, 0 ≤ A → (∀ x ∈ S, ‖a x‖ ≤ A) →
    ∃ F : X → ℂ, ContMDiffOn I 𝓘(ℂ) ∞ F V ∧ EqOn F a S ∧
      ∀ x ∈ V, ‖F x‖ ≤ D * A

/-- A scalar extension constant `D` gives a Euclidean-vector extension
constant `D * sqrt(card ι)` in any finite dimension, including dimension zero. -/
public theorem exists_finite_hilbert_extension
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S V : Set X} {D : ℝ} (hExt : ScalarBoundedHolomorphicExtension I S V D)
    (a : X → EuclideanSpace ℂ ι)
    (ha : ∀ i, LocallyHolomorphicOnSubset I S (fun x => a x i))
    (A : ℝ) (hA : 0 ≤ A) (hbound : ∀ x ∈ S, ‖a x‖ ≤ A) :
    ∃ F : X → EuclideanSpace ℂ ι,
      ContMDiffOn I 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ F V ∧ EqOn F a S ∧
      (∀ i, ContMDiffOn I 𝓘(ℂ) ∞ (fun x => F x i) V) ∧
      ∀ x ∈ V, ‖F x‖ ≤ D * Real.sqrt (Fintype.card ι : ℝ) * A := by
  have hex (i : ι) := hExt.extend (fun x => a x i) (ha i) A hA
    (fun x hx => (PiLp.norm_apply_le (a x) i).trans (hbound x hx))
  choose g hg hgEq hgBound using hex
  let F : X → EuclideanSpace ℂ ι := fun x => WithLp.toLp 2 (fun i => g i x)
  have hFcoord (x : X) (i : ι) : F x i = g i x := rfl
  have hFhol : ContMDiffOn I 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ F V := by
    have hpi : ContMDiffOn I 𝓘(ℂ, ι → ℂ) ∞ (fun x i => g i x) V :=
      contMDiffOn_pi_module_iff.mpr hg
    let L : (ι → ℂ) →L[ℂ] EuclideanSpace ℂ ι :=
      (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    exact L.contMDiff.comp_contMDiffOn hpi
  refine ⟨F, hFhol, ?_, ?_, ?_⟩
  · intro x hx
    ext i
    exact hgEq i hx
  · intro i
    exact hg i
  · intro x hx
    have hD := hExt.factor_nonneg
    have hDA : 0 ≤ D * A := mul_nonneg hExt.factor_nonneg hA
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity :
      0 ≤ D * Real.sqrt (Fintype.card ι : ℝ) * A)).1
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ i : ι, (D * A) ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        exact (sq_le_sq₀ (norm_nonneg _) hDA).2 (hgBound i x hx)
      _ = (Fintype.card ι : ℝ) * (D * A) ^ 2 := by simp
      _ = _ := by
        simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg (Fintype.card ι))]
        ring

end

end Ueda

end Component_FiniteHilbertExtension

/- Component: FischerExtension.lean -/
section Component_FischerExtension

/-!
# Bounded holomorphic extension in the exact Fischer coefficient dimension

The orthonormal coordinates are the scalar coefficients multiplied by
`sqrt(alpha! / q!)`.  This uses one coordinate per monomial and output
component, rather than the redundant ordered tensor coordinates.  Therefore
the extension factor is exactly `D * sqrt(r * choose(r+q-1,q))` when both
input and output dimension are `r`.
-/

open scoped BigOperators Manifold ContDiff
open Set

namespace Ueda

noncomputable section

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

@[expose] public def homogeneousIndexEquivSym (q : ℕ) :
    ↥(homogeneousIndices ι q) ≃ Sym ι q where
  toFun d := ⟨d.val.toMultiset, by
    rw [Finsupp.card_toMultiset]
    exact (mem_homogeneousIndices q d.val).1 d.property⟩
  invFun s := ⟨s.val.toFinsupp, (mem_homogeneousIndices q _).2 (by
    change s.val.toFinsupp.sum (fun _ => id) = q
    rw [Multiset.toFinsupp_sum_eq]
    exact s.property)⟩
  left_inv d := by
    apply Subtype.ext
    exact Finsupp.toMultiset_toFinsupp d.val
  right_inv s := by
    apply Subtype.ext
    exact Multiset.toFinsupp_toMultiset s.val

public theorem card_homogeneousIndices (q : ℕ) :
    Fintype.card ↥(homogeneousIndices ι q) =
      (Fintype.card ι + q - 1).choose q := by
  rw [Fintype.card_congr (homogeneousIndexEquivSym (ι := ι) q), Sym.card_sym_eq_choose]

public abbrev FischerIndex (α : Type*) (ι : Type*) [Fintype ι] [DecidableEq ι] (q : ℕ) :=
  α × ↥(homogeneousIndices ι q)

/-- Coordinates in the normalized monomial basis of the modified Fischer norm. -/
@[expose] public def weightedCoefficientL2 [Fintype α] (q : ℕ)
    (P : α → MvPolynomial ι ℂ) : EuclideanSpace ℂ (FischerIndex α ι q) :=
  WithLp.toLp 2 (fun od => (Real.sqrt (fischerWeight q od.2.val) : ℂ) *
    (P od.1).coeff od.2.val)

public theorem norm_weightedCoefficientL2 [Fintype α] (q : ℕ)
    (P : α → MvPolynomial ι ℂ) :
    ‖weightedCoefficientL2 q P‖ = fischerNorm q P := by
  have he : ‖weightedCoefficientL2 q P‖ ^ 2 = fischerEnergy q P := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fintype.sum_prod_type, weightedCoefficientL2, WithLp.ofLp_toLp]
    unfold fischerEnergy
    apply Finset.sum_congr rfl
    intro o ho
    conv_rhs => rw [← Finset.sum_attach]
    rw [Finset.univ_eq_attach]
    apply Finset.sum_congr rfl
    intro d hd
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (fischerWeight_nonneg _ _)]
  rw [fischerNorm, ← he, Real.sqrt_sq (norm_nonneg _)]

public theorem sqrt_fischerWeight_ne_zero (q : ℕ) (d : ↥(homogeneousIndices ι q)) :
    (Real.sqrt (fischerWeight q d.val) : ℂ) ≠ 0 := by
  have hpos : 0 < fischerWeight q d.val := by
    rw [fischerWeight_eq_inv_multinomial q d.val
      ((mem_homogeneousIndices q d.val).1 d.property)]
    exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.multinomial_pos _ _))
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hpos))

/-- Recover the actual homogeneous vector polynomial from normalized
monomial coefficients. -/
@[expose] public def weightedPolynomial [Fintype α] (q : ℕ)
    (a : EuclideanSpace ℂ (FischerIndex α ι q)) (o : α) : MvPolynomial ι ℂ :=
  ∑ d : ↥(homogeneousIndices ι q), MvPolynomial.monomial d.val
    (a (o, d) / (Real.sqrt (fischerWeight q d.val) : ℂ))

public theorem coeff_weightedPolynomial [Fintype α] (q : ℕ)
    (a : EuclideanSpace ℂ (FischerIndex α ι q)) (o : α) (d : ι →₀ ℕ) :
    (weightedPolynomial q a o).coeff d =
      if hd : d ∈ homogeneousIndices ι q then
        a (o, ⟨d, hd⟩) / (Real.sqrt (fischerWeight q d) : ℂ) else 0 := by
  simp only [weightedPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hd : d ∈ homogeneousIndices ι q
  · rw [dite_eq_left hd]
    rw [Finset.sum_eq_single (⟨d, hd⟩ : ↥(homogeneousIndices ι q))]
    · simp
    · intro e he hne
      have heq : e.val ≠ d := by
        intro h
        exact hne (Subtype.ext h)
      simp [heq]
    · simp
  · rw [dite_eq_right hd]
    apply Finset.sum_eq_zero
    intro e he
    have heq : e.val ≠ d := by
      intro h
      exact hd (h ▸ e.property)
    simp [heq]

public theorem weightedPolynomial_homogeneous [Fintype α] (q : ℕ)
    (a : EuclideanSpace ℂ (FischerIndex α ι q)) :
    VectorHomogeneous q (weightedPolynomial q a) := by
  intro o d hne
  rw [coeff_weightedPolynomial] at hne
  by_cases hd : d ∈ homogeneousIndices ι q
  · exact (mem_homogeneousIndices q d).1 hd
  · simp [hd] at hne

public theorem weightedCoefficientL2_weightedPolynomial [Fintype α] (q : ℕ)
    (a : EuclideanSpace ℂ (FischerIndex α ι q)) :
    weightedCoefficientL2 q (weightedPolynomial q a) = a := by
  ext od
  change (Real.sqrt (fischerWeight q od.2.val) : ℂ) *
    (weightedPolynomial q a od.1).coeff od.2.val = a od
  rw [coeff_weightedPolynomial, dite_eq_left od.2.property]
  field_simp [sqrt_fischerWeight_ne_zero q od.2]

public theorem weightedPolynomial_weightedCoefficientL2 [Fintype α] (q : ℕ)
    (P : α → MvPolynomial ι ℂ) (hP : VectorHomogeneous q P) :
    weightedPolynomial q (weightedCoefficientL2 q P) = P := by
  funext o
  ext d
  rw [coeff_weightedPolynomial]
  by_cases hd : d ∈ homogeneousIndices ι q
  · rw [dite_eq_left hd]
    change ((Real.sqrt (fischerWeight q d) : ℂ) * (P o).coeff d) /
      (Real.sqrt (fischerWeight q d) : ℂ) = (P o).coeff d
    field_simp [sqrt_fischerWeight_ne_zero q ⟨d, hd⟩]
  · rw [dite_eq_right hd]
    by_contra hne
    exact hd ((mem_homogeneousIndices q d).2 (hP o d (Ne.symm hne)))

public theorem fischerNorm_weightedPolynomial [Fintype α] (q : ℕ)
    (a : EuclideanSpace ℂ (FischerIndex α ι q)) :
    fischerNorm q (weightedPolynomial q a) = ‖a‖ := by
  rw [← norm_weightedCoefficientL2, weightedCoefficientL2_weightedPolynomial]


variable {X E H : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
  (I : ModelWithCorners ℂ E H) [ChartedSpace H X]

public theorem LocallyHolomorphicOnSubset.const_mul {S : Set X} {a : X → ℂ}
    (ha : LocallyHolomorphicOnSubset I S a) (c : ℂ) :
    LocallyHolomorphicOnSubset I S (fun x => c * a x) := by
  intro x hx
  obtain ⟨W, hW, hxW, f, hf, he⟩ := ha x hx
  refine ⟨W, hW, hxW, fun y => c * f y, contMDiffOn_const.mul hf, ?_⟩
  intro y hy
  change c * f y = c * a y
  rw [he hy]

set_option backward.isDefEq.respectTransparency false in
/-- Scalar Condition III gives bounded extension of actual homogeneous
polynomial coefficient functions, with the exact dimension of the Fischer
space.  The result remains valid for an arbitrary, possibly singular center. -/
public theorem exists_fischer_polynomial_extension [Fintype α] [DecidableEq α]
    {S V : Set X} {D : ℝ} (hExt : ScalarBoundedHolomorphicExtension I S V D)
    (q : ℕ) (P : X → α → MvPolynomial ι ℂ)
    (hP : ∀ x ∈ S, VectorHomogeneous q (P x))
    (ha : ∀ o d, LocallyHolomorphicOnSubset I S (fun x => (P x o).coeff d))
    (A : ℝ) (hA : 0 ≤ A) (hbound : ∀ x ∈ S, fischerNorm q (P x) ≤ A) :
    ∃ F : X → α → MvPolynomial ι ℂ,
      (∀ x, VectorHomogeneous q (F x)) ∧
      (∀ o d, ContMDiffOn I 𝓘(ℂ) ∞ (fun x => (F x o).coeff d) V) ∧
      EqOn F P S ∧
      ∀ x ∈ V, fischerNorm q (F x) ≤
        D * Real.sqrt ((Fintype.card α * (Fintype.card ι + q - 1).choose q : ℕ) : ℝ) * A := by
  have hlocal (od : FischerIndex α ι q) : LocallyHolomorphicOnSubset I S
      (fun x => weightedCoefficientL2 q (P x) od) :=
    (ha od.1 od.2.val).const_mul I (Real.sqrt (fischerWeight q od.2.val) : ℂ)
  have hnorm (x : X) (hx : x ∈ S) : ‖weightedCoefficientL2 q (P x)‖ ≤ A := by
    rw [norm_weightedCoefficientL2]
    exact hbound x hx
  obtain ⟨G, hG, hGEq, hGcoord, hGbound⟩ :=
    exists_finite_hilbert_extension I hExt (fun x => weightedCoefficientL2 q (P x))
      hlocal A hA hnorm
  refine ⟨fun x => weightedPolynomial q (G x),
    fun x => weightedPolynomial_homogeneous q (G x), ?_, ?_, ?_⟩
  · intro o d
    by_cases hd : d ∈ homogeneousIndices ι q
    · have he : (fun x => (weightedPolynomial q (G x) o).coeff d) =
          fun x => G x (o, ⟨d, hd⟩) / (Real.sqrt (fischerWeight q d) : ℂ) := by
        funext x
        rw [coeff_weightedPolynomial, dite_eq_left hd]
      rw [he]
      have hc : ContDiff ℂ ∞ (fun z : ℂ => z / (Real.sqrt (fischerWeight q d) : ℂ)) :=
        contDiff_id.div_const _
      exact hc.contMDiff.comp_contMDiffOn (hGcoord (o, ⟨d, hd⟩))
    · have he : (fun x => (weightedPolynomial q (G x) o).coeff d) = fun _ => 0 := by
        funext x
        rw [coeff_weightedPolynomial, dite_eq_right hd]
      rw [he]
      exact contMDiffOn_const
  · intro x hx
    change weightedPolynomial q (G x) = P x
    rw [hGEq hx]
    exact weightedPolynomial_weightedCoefficientL2 q (P x) (hP x hx)
  · intro x hx
    rw [fischerNorm_weightedPolynomial]
    simpa only [FischerIndex, Fintype.card_prod, card_homogeneousIndices] using hGbound x hx





end

end Ueda

end Component_FischerExtension

/- Component: PolynomialGermBridge.lean -/
section Component_PolynomialGermBridge

/-!
# Holomorphic coefficient polynomials as actual germ polynomials

The coefficient family here consists of actual multivariate polynomials
whose scalar coefficient functions are holomorphic near the center patch.
Its image in the holomorphic germ ring is formed coefficient by coefficient.
Evaluation commutes with this passage to germs.  Thus the analytic
polynomials carrying Fischer bounds and the polynomials used in the finite
ideal calculations can be compared without identifying their types by fiat.
-/

open scoped Topology Manifold ContDiff BigOperators
open Filter Set

namespace Ueda

universe u v

variable {X : Type u} [TopologicalSpace X]
  {E H : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace H] (I : ModelWithCorners ℂ E H) [ChartedSpace H X]
  {ι : Type u} [Fintype ι] [DecidableEq ι]

noncomputable section

public theorem homogeneous_as_sum (q : ℕ) (P : MvPolynomial ι ℂ)
    (hP : ∀ d, d.degree ≠ q → P.coeff d = 0) :
    P = ∑ d ∈ homogeneousIndices ι q, MvPolynomial.monomial d (P.coeff d) := by
  ext d
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    Finset.sum_ite_eq']
  by_cases hd : d ∈ homogeneousIndices ι q
  · simp only [if_pos hd]
  · simp only [if_neg hd]
    exact hP d (mt (mem_homogeneousIndices q d).mpr hd)

/-- The actual ambient coefficient functions, read as a polynomial over
the ring of holomorphic germs along the chosen patch. -/
@[expose] public def homogeneousGermPolynomial {S : Set X} (q : ℕ)
    (P : X → MvPolynomial ι ℂ)
    (hP : ∀ d, ∀ᶠ x in 𝓝ˢ S,
      ContMDiffAt I 𝓘(ℂ) ∞ (fun p => (P p).coeff d) x) :
    MvPolynomial ι (HolomorphicAlong I S) :=
  ∑ d ∈ homogeneousIndices ι q,
    MvPolynomial.monomial d
      (HolomorphicAlong.ofFun I (fun p => (P p).coeff d) (hP d))

/-- No spurious degrees are introduced by passing coefficient functions
to holomorphic germs. -/
public theorem homogeneousGermPolynomial_coeff {S : Set X} (q : ℕ)
    (P : X → MvPolynomial ι ℂ)
    (hP : ∀ d, ∀ᶠ x in 𝓝ˢ S,
      ContMDiffAt I 𝓘(ℂ) ∞ (fun p => (P p).coeff d) x)
    (d : ι →₀ ℕ) :
    (homogeneousGermPolynomial I q P hP).coeff d =
      if d.degree = q then HolomorphicAlong.ofFun I (fun p => (P p).coeff d) (hP d)
      else 0 := by
  simp only [homogeneousGermPolynomial, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial, Finset.sum_ite_eq', mem_homogeneousIndices]

/-- Every nonzero coefficient still has exactly the original total degree. -/
public theorem homogeneousGermPolynomial_degree {S : Set X} (q : ℕ)
    (P : X → MvPolynomial ι ℂ)
    (hP : ∀ d, ∀ᶠ x in 𝓝ˢ S,
      ContMDiffAt I 𝓘(ℂ) ∞ (fun p => (P p).coeff d) x)
    (d : ι →₀ ℕ) (hd : d ∈ (homogeneousGermPolynomial I q P hP).support) :
    d.degree = q := by
  have hn := MvPolynomial.mem_support_iff.mp hd
  by_contra hne
  rw [homogeneousGermPolynomial_coeff, if_neg hne] at hn
  exact hn rfl

/-- The concrete holomorphic coefficient polynomial has the minimum-degree
property required by the finite inverse-correction algebra. -/
public theorem homogeneousGermPolynomial_words_degree {S : Set X} (q : ℕ)
    (P : X → MvPolynomial ι ℂ)
    (hP : ∀ d, ∀ᶠ x in 𝓝ˢ S,
      ContMDiffAt I 𝓘(ℂ) ∞ (fun p => (P p).coeff d) x) :
    ∀ t ∈ Theorem38.polynomialWords (homogeneousGermPolynomial I q P hP),
      q ≤ t.2.length := by
  apply Theorem38.polynomialWords_min_degree
  intro d hd
  change q ≤ d.degree
  exact (homogeneousGermPolynomial_degree I q P hP d hd).ge

/-- Evaluation of a degree-q coefficient family at functions vanishing on
the center lies in the q-th power of the actual vanishing ideal. -/
public theorem homogeneousGermPolynomial_eval_mem_pow {S : Set X} (q : ℕ)
    (P : X → MvPolynomial ι ℂ)
    (hP : ∀ d, ∀ᶠ x in 𝓝ˢ S,
      ContMDiffAt I 𝓘(ℂ) ∞ (fun p => (P p).coeff d) x)
    (u : ι → HolomorphicAlong I S)
    (hu : ∀ i, u i ∈ holomorphicVanishingIdeal I S) :
    MvPolynomial.eval u (homogeneousGermPolynomial I q P hP) ∈
      holomorphicVanishingIdeal I S ^ q := by
  apply Theorem38.mvPolynomial_eval_mem_pow _ _ q _ u hu
  intro d hd
  change q ≤ d.degree
  exact (homogeneousGermPolynomial_degree I q P hP d hd).ge

/-- Evaluating the coefficient germ polynomial at holomorphic input germs
gives exactly the germ of the pointwise evaluated actual polynomial. -/
public theorem homogeneousGermPolynomial_eval_val {S : Set X} (q : ℕ)
    (P : X → MvPolynomial ι ℂ)
    (hhom : ∀ p d, d.degree ≠ q → (P p).coeff d = 0)
    (hP : ∀ d, ∀ᶠ x in 𝓝ˢ S,
      ContMDiffAt I 𝓘(ℂ) ∞ (fun p => (P p).coeff d) x)
    (u : ι → X → ℂ)
    (hu : ∀ i, ∀ᶠ x in 𝓝ˢ S, ContMDiffAt I 𝓘(ℂ) ∞ (u i) x) :
    ((MvPolynomial.eval (fun i => HolomorphicAlong.ofFun I (u i) (hu i))
      (homogeneousGermPolynomial I q P hP) : HolomorphicAlong I S).val) =
        ((fun p => MvPolynomial.eval (fun i => u i p) (P p)) : Germ (𝓝ˢ S) ℂ) := by
  have hfun : (fun p => MvPolynomial.eval (fun i => u i p) (P p)) =
      ∑ d ∈ homogeneousIndices ι q,
        (fun p => (P p).coeff d) * ∏ i ∈ d.support, (u i) ^ d i := by
    funext p
    rw [homogeneous_as_sum q (P p) (hhom p)]
    simp only [MvPolynomial.eval_sum, MvPolynomial.eval_monomial,
      Finset.sum_apply, Finset.prod_apply, Pi.mul_apply, Pi.pow_apply, Finsupp.prod]
  rw [hfun]
  change (holomorphicAlongSubring I S).subtype
    (MvPolynomial.eval (fun i => HolomorphicAlong.ofFun I (u i) (hu i))
      (homogeneousGermPolynomial I q P hP)) = _
  simp only [homogeneousGermPolynomial, MvPolynomial.eval_sum,
    MvPolynomial.eval_monomial, Finsupp.prod, map_sum,
    map_mul, map_prod, map_pow]
  change (∑ d ∈ homogeneousIndices ι q,
      (Germ.coeRingHom (R := ℂ) (𝓝ˢ S)) (fun p => (P p).coeff d) *
        ∏ i ∈ d.support, (Germ.coeRingHom (R := ℂ) (𝓝ˢ S)) (u i) ^ d i) =
    (Germ.coeRingHom (R := ℂ) (𝓝ˢ S))
      (∑ d ∈ homogeneousIndices ι q,
        (fun p => (P p).coeff d) * ∏ i ∈ d.support, (u i) ^ d i)
  simp only [map_sum, map_mul, map_prod, map_pow]

end

end Ueda

end Component_PolynomialGermBridge

/- Component: CechDescent.lean -/
section Component_CechDescent

/-!
# Descent of degree-one Čech coboundaries

We use actual sections over open sets, additive restriction homomorphisms,
and the existence and uniqueness clauses of the sheaf axiom.  The theorem
`cech_coboundary_descends` proves that a cocycle which is a coboundary on a
refinement is already a coboundary on the original covering.  No Leray or
Cartan theorem is required for this degree-one assertion.

The sheaf axioms below are a small explicit interface, not an obstruction
vanishing assumption.  In the application the sheaf is the holomorphic
section sheaf of N ⊗ Sym^d N*.  Bundle transition factors have already been
absorbed by comparing sections in the same fiber, as in the manuscript.
-/

namespace Ueda

universe u v w

open TopologicalSpace

/-- The ordinary additive sheaf axioms, stated directly with restrictions
and covering families to make the descent proof self-contained. -/
public structure SectionSheaf (X : Type u) [TopologicalSpace X] where
  Section : Opens X → Type v
  group : ∀ V, AddCommGroup (Section V)
  restrict : ∀ {V W : Opens X}, W ≤ V → Section V →+ Section W
  restrict_id : ∀ {V : Opens X} (s : Section V), restrict le_rfl s = s
  restrict_comp : ∀ {U V W : Opens X} (hVU : V ≤ U) (hWV : W ≤ V)
    (s : Section U), restrict hWV (restrict hVU s) = restrict (hWV.trans hVU) s
  local_ext : ∀ {A : Type u} {V : Opens X} (W : A → Opens X)
    (hW : ∀ a, W a ≤ V) (_hcover : ∀ x, x ∈ V → ∃ a, x ∈ W a)
    (s t : Section V), (∀ a, restrict (hW a) s = restrict (hW a) t) → s = t
  glue : ∀ {A : Type u} {V : Opens X} (W : A → Opens X)
    (hW : ∀ a, W a ≤ V) (_hcover : ∀ x, x ∈ V → ∃ a, x ∈ W a)
    (s : ∀ a, Section (W a)),
    (∀ a b, restrict inf_le_left (s a) = restrict inf_le_right (s b)) →
    ∃ t : Section V, ∀ a, restrict (hW a) t = s a

attribute [instance] SectionSheaf.group
attribute [simp] SectionSheaf.restrict_id SectionSheaf.restrict_comp

variable {X : Type u} [TopologicalSpace X]
variable (S : SectionSheaf.{u, v} X)
variable {J K : Type u} (U : J → Opens X)

public abbrev CechZero := ∀ i, S.Section (U i)
public abbrev CechOne := ∀ i j, S.Section (U i ⊓ U j)

/-- Cocycle identities after restriction to any common open subset. -/
@[expose] public def IsCechCocycle (g : CechOne S U) : Prop :=
  ∀ i j k (V : Opens X) (hi : V ≤ U i) (hj : V ≤ U j) (hk : V ≤ U k),
    S.restrict (le_inf hi hj) (g i j) + S.restrict (le_inf hj hk) (g j k) =
      S.restrict (le_inf hi hk) (g i k)

/-- A primitive in the convention δa = a_j - a_i, tested on common opens. -/
@[expose] public def IsCechPrimitive (g : CechOne S U) (a : CechZero S U) : Prop :=
  ∀ i j (V : Opens X) (hi : V ≤ U i) (hj : V ≤ U j),
    S.restrict hj (a j) - S.restrict hi (a i) =
      S.restrict (le_inf hi hj) (g i j)

@[expose] public def CechCoboundary (g : CechOne S U) : Prop :=
  ∃ a, IsCechPrimitive S U g a

/-- The same actual primitive has a uniquely determined Čech differential. -/
public theorem cech_cochain_eq_of_same_primitive (g h : CechOne S U)
    (a : CechZero S U) (hg : IsCechPrimitive S U g a)
    (hh : IsCechPrimitive S U h a) : g = h := by
  funext i j
  have hg' := hg i j (U i ⊓ U j) inf_le_left inf_le_right
  have hh' := hh i j (U i ⊓ U j) inf_le_left inf_le_right
  simpa only [S.restrict_id] using hg'.symm.trans hh'

/-- The restriction of a cochain to a subordinate open cover. -/
@[expose] public def refineCechOne (W : K → Opens X) (ρ : K → J)
    (hW : ∀ a, W a ≤ U (ρ a)) (g : CechOne S U) : CechOne S W :=
  fun a b => S.restrict
    (le_inf (inf_le_left.trans (hW a)) (inf_le_right.trans (hW b)))
    (g (ρ a) (ρ b))

public theorem refine_isCocycle (W : K → Opens X) (ρ : K → J)
    (hW : ∀ a, W a ≤ U (ρ a)) (g : CechOne S U)
    (hg : IsCechCocycle S U g) :
    IsCechCocycle S W (refineCechOne S U W ρ hW g) := by
  intro a b c V ha hb hc
  simpa only [refineCechOne, S.restrict_comp] using
    hg (ρ a) (ρ b) (ρ c) V (ha.trans (hW a)) (hb.trans (hW b)) (hc.trans (hW c))

/-- Degree-one coboundaries descend from a refinement.  In particular,
vanishing after refinement cannot require changing the fixed covering used
for norm estimates. -/
public theorem cech_coboundary_descends
    (W : K → Opens X) (ρ : K → J) (hW : ∀ a, W a ≤ U (ρ a))
    (hcover : ∀ i x, x ∈ U i → ∃ a, x ∈ W a)
    (g : CechOne S U) (hg : IsCechCocycle S U g)
    (hb : CechCoboundary S W (refineCechOne S U W ρ hW g)) :
    CechCoboundary S U g := by
  classical
  obtain ⟨b, hb⟩ := hb
  have hbV (a c : K) (V : Opens X) (ha : V ≤ W a) (hc : V ≤ W c) :
      S.restrict hc (b c) - S.restrict ha (b a) =
        S.restrict (le_inf (ha.trans (hW a)) (hc.trans (hW c)))
          (g (ρ a) (ρ c)) := by
    simpa only [refineCechOne, S.restrict_comp] using hb a c V ha hc
  let patchPrimitive (i : J) (a : K) : S.Section (U i ⊓ W a) :=
    S.restrict inf_le_right (b a) -
      S.restrict (le_inf inf_le_left (inf_le_right.trans (hW a))) (g i (ρ a))
  have hlocal (i : J) (a c : K) :
      S.restrict inf_le_left (patchPrimitive i a) = S.restrict inf_le_right (patchPrimitive i c) := by
    let V := (U i ⊓ W a) ⊓ (U i ⊓ W c)
    have hi : V ≤ U i := inf_le_left.trans inf_le_left
    have ha : V ≤ W a := inf_le_left.trans inf_le_right
    have hc : V ≤ W c := inf_le_right.trans inf_le_right
    have hgV := hg i (ρ a) (ρ c) V hi (ha.trans (hW a)) (hc.trans (hW c))
    have hb' := hbV a c V ha hc
    dsimp only [patchPrimitive]
    simp only [map_sub, S.restrict_comp]
    change S.restrict ha (b a) -
        S.restrict (le_inf hi (ha.trans (hW a))) (g i (ρ a)) =
      S.restrict hc (b c) -
        S.restrict (le_inf hi (hc.trans (hW c))) (g i (ρ c))
    rw [← hgV, ← hb']
    abel
  have hex (i : J) : ∃ a : S.Section (U i),
      ∀ k, S.restrict (show U i ⊓ W k ≤ U i from inf_le_left) a = patchPrimitive i k := by
    apply S.glue (fun k => U i ⊓ W k) (fun _ => inf_le_left)
    · intro x hx
      obtain ⟨k, hk⟩ := hcover i x hx
      exact ⟨k, hx, hk⟩
    · exact hlocal i
  choose a ha using hex
  have haV (i : J) (k : K) (V : Opens X) (hi : V ≤ U i) (hk : V ≤ W k) :
      S.restrict hi (a i) = S.restrict hk (b k) -
        S.restrict (le_inf hi (hk.trans (hW k))) (g i (ρ k)) := by
    have h := congrArg (S.restrict (le_inf hi hk)) (ha i k)
    simpa only [patchPrimitive, map_sub, S.restrict_comp] using h
  refine ⟨a, ?_⟩
  intro i j V hi hj
  apply S.local_ext (fun k => V ⊓ W k) (fun _ => inf_le_left)
  · intro x hx
    obtain ⟨k, hk⟩ := hcover i x (hi hx)
    exact ⟨k, hx, hk⟩
  · intro k
    have hik : V ⊓ W k ≤ U i := inf_le_left.trans hi
    have hjk : V ⊓ W k ≤ U j := inf_le_left.trans hj
    have hkk : V ⊓ W k ≤ W k := inf_le_right
    have hgV := hg i j (ρ k) (V ⊓ W k) hik hjk (hkk.trans (hW k))
    simp only [map_sub, S.restrict_comp]
    rw [haV j k (V ⊓ W k) hjk hkk, haV i k (V ⊓ W k) hik hkk]
    rw [← hgV]
    abel

/-- Restriction sends an existing primitive to a primitive on the refined
cover; combined with descent this proves refinement invariance of class zero. -/
public theorem cech_coboundary_refines
    (W : K → Opens X) (ρ : K → J) (hW : ∀ a, W a ≤ U (ρ a))
    (g : CechOne S U) (hg : CechCoboundary S U g) :
    CechCoboundary S W (refineCechOne S U W ρ hW g) := by
  obtain ⟨a, ha⟩ := hg
  refine ⟨fun k => S.restrict (hW k) (a (ρ k)), ?_⟩
  intro k l V hk hl
  simpa only [refineCechOne, S.restrict_comp] using
    ha (ρ k) (ρ l) V (hk.trans (hW k)) (hl.trans (hW l))

public theorem cech_coboundary_refinement_iff
    (W : K → Opens X) (ρ : K → J) (hW : ∀ a, W a ≤ U (ρ a))
    (hcover : ∀ i x, x ∈ U i → ∃ a, x ∈ W a)
    (g : CechOne S U) (hg : IsCechCocycle S U g) :
    CechCoboundary S W (refineCechOne S U W ρ hW g) ↔
      CechCoboundary S U g :=
  ⟨cech_coboundary_descends S U W ρ hW hcover g hg,
    cech_coboundary_refines S U W ρ hW g⟩

section PrincipalParts

variable {ι : Type w} [Fintype ι]

/-- The part of the lci associated-graded identification used by the
comparison argument.  It maps arbitrary order-d local sections to actual
holomorphic coefficient sections.  Injectivity means equality modulo
I^(d+1); gluing is the restriction compatibility of that identification.
Neither field constructs a correction or compares obstruction classes. -/
public structure LciLeadingModel (C : RingCover J ι) (d : ℕ) where
  localPart : ∀ a : LocalSystem C, Agree C d a 0 → CechZero S U
  injective_mod_next : ∀ a b ha hb,
    localPart a ha = localPart b hb → Agree C (d + 1) a b
  gluing : ∀ a ha, HasType C d a → ∀ i j,
    S.restrict inf_le_left (localPart a ha i) =
      S.restrict inf_le_right (localPart a ha j)

/-- The classical flat-section input is applied only to global sections of
the coefficient sheaf.  In a unitary flat polynomial presentation, local
constancy gives the displayed exact equivariant polynomial lift.  A
geometric instance must identify S with O(N ⊗ Sym^d N*); arbitrary local
sections are deliberately not asserted to be constant. -/
@[expose] public def GlobalFlatPolynomialLifts
    (C : RingCover J ι) (d : ℕ) (s : LocalSystem C) (hs : InIdeal C s)
    (M : LciLeadingModel S U C d) : Prop :=
  ∀ σ : S.Section ⊤, ∃ P : LocalPolynomial C,
    ∃ hP : DegreeAtLeast C d P, Equivariant C P ∧
      M.localPart (Eval C P s) (eval_mem_order C d P hP s hs) =
        (fun j => S.restrict (show U j ≤ ⊤ from le_top) σ)

/-- The precise lci and classical parallel-section inputs imply the
leading-polynomial lifting interface used by the proved algebraic
iteration.  Gluing the leading section is performed here. -/
public theorem flat_leading_lifts_of_lci_parallel
    (C : RingCover J ι) (s : LocalSystem C) (hs : InIdeal C s)
    (hcover : ∀ x : X, ∃ j, x ∈ U j)
    (F : ℕ → SectionSheaf.{u, v} X)
    (M : ∀ d, 2 ≤ d → LciLeadingModel (F d) U C d)
    (hparallel : ∀ d hd, GlobalFlatPolynomialLifts (F d) U C d s hs (M d hd)) :
    FlatLeadingLifts C s := by
  intro d hd h hh ht
  obtain ⟨σ, hσ⟩ := (F d).glue U (fun _ => le_top)
    (fun x _ => hcover x) ((M d hd).localPart h hh) ((M d hd).gluing h hh ht)
  obtain ⟨P, hP, heqv, hrep⟩ := hparallel d hd σ
  refine ⟨P, hP, heqv, ?_⟩
  apply (M d hd).injective_mod_next h (Eval C P s) hh
    (eval_mem_order C d P hP s hs)
  funext j
  exact (hσ j).symm.trans (congrFun hrep j).symm

/-- The lci interpretation of principal terms in a fixed degree.  The
overlap operation reads only discrepancies of actual local systems.
In a product of stalks, an arbitrary overlap family need not come from a
holomorphic section; no realization of such arbitrary families is assumed.

Compatibility concerns the next ideal power and the differential of an
order-(m+1) local system.  No obstruction vanishing, system improvement,
splitting of the formal neighborhood, or retraction is a field. -/
public structure PrincipalRealization (C : RingCover J ι) (m : ℕ) where
  localPart : ∀ a : LocalSystem C, Agree C (m + 1) a 0 → CechZero S U
  discrepancyPart : ∀ x : LocalSystem C, HasType C m x → CechOne S U
  discrepancy_congr : ∀ x y hx hy,
    (∀ j k i, Discrepancy C x j k i - Discrepancy C y j k i ∈
      C.overlapIdeal j k ^ (m + 2)) →
    discrepancyPart x hx = discrepancyPart y hy
  differential : ∀ a ha,
    IsCechPrimitive S U
      (discrepancyPart a (discrepancy_mem_pow C (m + 1) a ha))
      (localPart a ha)

/-- Injectivity of the lci principal-part identification.  This is exactly
equality of classes modulo the next ideal power for discrepancies of two
actual local systems.  It does not require arbitrary stalk families to be
holomorphic, and does not assert solvability of a coboundary equation. -/
@[expose] public def FaithfulPrincipalParts (C : RingCover J ι) (m : ℕ)
    (R : PrincipalRealization S U C m) : Prop :=
  ∀ (x y : LocalSystem C) (hx : HasType C m x) (hy : HasType C m y),
    R.discrepancyPart x hx = R.discrepancyPart y hy →
    ∀ j k i, Discrepancy C x j k i - Discrepancy C y j k i ∈
      C.overlapIdeal j k ^ (m + 2)

/-- The primitive used in a coefficient norm estimate cancels the same
ambient leading discrepancy whenever its chosen lift represents that
primitive.  Faithfulness of the lci identification supplies the actual
ideal-power congruence. -/
public theorem coefficient_primitive_cancels (C : RingCover J ι) (m : ℕ)
    (R : PrincipalRealization S U C m) (hfaith : FaithfulPrincipalParts S U C m R)
    (x a : LocalSystem C) (htx : HasType C m x) (ha : Agree C (m + 1) a 0)
    (b : CechZero S U)
    (hb : IsCechPrimitive S U (R.discrepancyPart x htx) b)
    (hlift : R.localPart a ha = b) :
    ∀ j k i, Discrepancy C x j k i - Discrepancy C a j k i ∈
      C.overlapIdeal j k ^ (m + 2) := by
  have hda := R.differential a ha
  rw [hlift] at hda
  exact hfaith _ _ _ _ (cech_cochain_eq_of_same_primitive S U _ _ b hb hda)

/-- An algebraically constructed order-(m+1) primitive becomes an actual
coefficient-sheaf primitive under the lci principal-part interpretation. -/
public theorem realize_obstruction_vanishing (C : RingCover J ι) (m : ℕ)
    (R : PrincipalRealization S U C m)
    (x : LocalSystem C) (ht : HasType C m x)
    (hx : ObstructionVanishes C m x) :
    CechCoboundary S U (R.discrepancyPart x ht) := by
  obtain ⟨a, ha, he⟩ := hx
  have hp : HasType C m a := discrepancy_mem_pow C (m + 1) a ha
  have hEq : R.discrepancyPart x ht =
      R.discrepancyPart a hp := by
    apply R.discrepancy_congr
    intro j k i
    simpa only [discrepancy_zero, sub_zero] using he j k i
  rw [hEq]
  exact ⟨R.localPart a ha, R.differential a ha⟩

/-- The key implication with the original cover retained.  The higher-type
witness may be supplied on any covering refinement.  The algebraic
well-definedness theorem constructs its primitive there, and genuine sheaf
descent returns a primitive on the original covering used for estimates.

The equality `hprincipal` is solely the restriction compatibility of the
lci principal-part description of the current system. -/
public theorem ueda_vanishing_from_refined_higher_type
    (W : K → Opens X) (ρ : K → J) (hW : ∀ a, W a ≤ U (ρ a))
    (hcover : ∀ i x, x ∈ U i → ∃ a, x ∈ W a)
    (g : CechOne S U) (hg : IsCechCocycle S U g)
    (C : RingCover K ι) (m : ℕ) (hm : 1 ≤ m)
    (s : LocalSystem C) (hs : InIdeal C s) (hflat : FlatLeadingLifts C s)
    (x w : LocalSystem C) (hx : InIdeal C x) (hw : InIdeal C w)
    (hxs : Agree C 2 x s) (hws : Agree C 2 w s)
    (htx : HasType C m x) (htw : HasType C (m + 1) w)
    (R : PrincipalRealization S W C m)
    (hprincipal : R.discrepancyPart x htx =
      refineCechOne S U W ρ hW g) :
    CechCoboundary S U g := by
  have halg := ueda_vanishing_of_higher_type_witness C s hs hflat m hm
    x w hx hw hxs hws htx htw
  have hactual := realize_obstruction_vanishing S W C m R x htx halg
  rw [hprincipal] at hactual
  exact cech_coboundary_descends S U W ρ hW hcover g hg hactual

end PrincipalParts

end Ueda

end Component_CechDescent

/- Component: FormalCorrectionInduction.lean -/
section Component_FormalCorrectionInduction

/-!
# An actual inverse-prefix correction step

Prefixes and new coefficients are finite polynomial lists over chart rings.
The new prefix is their literal concatenation.  Its inverse is constructed
over every nilpotent ideal, hence in actual I-adic quotients.  The polynomial
inverse correction law proves that its degree-q change is the chosen
primitive, with the sign required by the manuscript.  Arbitrary higher
terms are then handled by the already proved inverse stability theorem.

No extension operation on abstract states is an input.  The only local
coefficient lifting input says that an order-q element has a homogeneous
polynomial representative in the fixed first-order generators; this is the
lci associated-graded description plus the relevant coefficient extension.
Normed choices of the *same* primitive and representative can be substituted
in `polynomial_step_of_primitive` without altering its proof.
-/

namespace Ueda

open Theorem38

universe u v w z

variable {J : Type u} {ι : Type v} [Fintype ι]

/-- The induced map between actual finite ideal quotients. -/
@[expose] public def idealQuotientMap {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (I : Ideal R) (K : Ideal S)
    (hf : ∀ x, x ∈ I → f x ∈ K) (N : ℕ) :
    R ⧸ I ^ (N + 1) →+* S ⧸ K ^ (N + 1) :=
  Ideal.quotientMap (K ^ (N + 1)) f
    (fun _ hx => map_mem_ideal_pow f I K hf (N + 1) hx)

set_option backward.isDefEq.respectTransparency false in
public theorem idealQuotientMap_mem {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (I : Ideal R) (K : Ideal S)
    (hf : ∀ x, x ∈ I → f x ∈ K) (N : ℕ)
    (x : R ⧸ I ^ (N + 1)) (hx : x ∈ jetIdeal I N) :
    idealQuotientMap f I K hf N x ∈ jetIdeal K N := by
  obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective
    (Ideal.Quotient.mk (I ^ (N + 1))) Ideal.Quotient.mk_surjective).mp hx
  simpa only [idealQuotientMap, jetIdeal, Ideal.quotientMap_mk] using
    Ideal.mem_map_of_mem (Ideal.Quotient.mk (K ^ (N + 1))) (hf a ha)

/-- An actual finite-jet ringed cover.  Nilpotence is proved from these
quotients, with no assumed inverse maps or assumed separating filtration. -/
@[expose] public def quotientRingCover (C : RingCover.{u, v, w} J ι) (N : ℕ) : RingCover.{u, v, w} J ι where
  Ring j := C.Ring j ⧸ C.ideal j ^ (N + 1)
  ring _ := inferInstance
  Overlap j k := C.Overlap j k ⧸ C.overlapIdeal j k ^ (N + 1)
  overlapRing _ _ := inferInstance
  left j k := idealQuotientMap (C.left j k) (C.ideal j) (C.overlapIdeal j k)
    (C.left_mem j k) N
  right j k := idealQuotientMap (C.right j k) (C.ideal k) (C.overlapIdeal j k)
    (C.right_mem j k) N
  ideal j := jetIdeal (C.ideal j) N
  overlapIdeal j k := jetIdeal (C.overlapIdeal j k) N
  left_mem j k := idealQuotientMap_mem (C.left j k) (C.ideal j) (C.overlapIdeal j k)
    (C.left_mem j k) N
  right_mem j k := idealQuotientMap_mem (C.right j k) (C.ideal k) (C.overlapIdeal j k)
    (C.right_mem j k) N
  transition j k := (C.transition j k).map (Ideal.Quotient.mk (C.overlapIdeal j k ^ (N + 1)))

public theorem quotientRingCover_nilpotent (C : RingCover.{u, v, w} J ι) (N : ℕ) (j : J) :
    (quotientRingCover C N).ideal j ^ (N + 1) = ⊥ :=
  jetIdeal_pow (C.ideal j) N

@[expose] public def projectSystem (C : RingCover.{u, v, w} J ι) (N : ℕ)
    (x : LocalSystem C) : LocalSystem (quotientRingCover C N) :=
  fun j i => Ideal.Quotient.mk (C.ideal j ^ (N + 1)) (x j i)

@[expose] public def projectPolynomial (C : RingCover.{u, v, w} J ι) (N : ℕ)
    (P : LocalPolynomial C) : LocalPolynomial (quotientRingCover C N) :=
  fun j i => polyMap (Ideal.Quotient.mk (C.ideal j ^ (N + 1))) (P j i)

public theorem project_inIdeal (C : RingCover.{u, v, w} J ι) (N : ℕ)
    (x : LocalSystem C) (hx : InIdeal C x) :
    InIdeal (quotientRingCover C N) (projectSystem C N x) := by
  intro j i
  exact Ideal.mem_map_of_mem (Ideal.Quotient.mk (C.ideal j ^ (N + 1))) (hx j i)

public theorem projectSystem_surjective (C : RingCover.{u, v, w} J ι) (N : ℕ)
    (y : LocalSystem (quotientRingCover C N)) :
    ∃ x : LocalSystem C, projectSystem C N x = y := by
  have hloc (j : J) (i : ι) : ∃ a : C.Ring j,
      Ideal.Quotient.mk (C.ideal j ^ (N + 1)) a = y j i :=
    Ideal.Quotient.mk_surjective (y j i)
  choose x hx using hloc
  exact ⟨x, by funext j i; exact hx j i⟩

public theorem project_agree (C : RingCover.{u, v, w} J ι) (N d : ℕ)
    (x y : LocalSystem C) (hxy : Agree C d x y) :
    Agree (quotientRingCover C N) d (projectSystem C N x) (projectSystem C N y) := by
  intro j i
  have h := Ideal.mem_map_of_mem (Ideal.Quotient.mk (C.ideal j ^ (N + 1))) (hxy j i)
  rw [Ideal.map_pow, map_sub] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- Principal transition discrepancies commute with actual quotient maps. -/
public theorem project_discrepancy (C : RingCover.{u, v, w} J ι) (N : ℕ)
    (x : LocalSystem C) (j k : J) (i : ι) :
    Discrepancy (quotientRingCover C N) (projectSystem C N x) j k i =
      Ideal.Quotient.mk (C.overlapIdeal j k ^ (N + 1)) (Discrepancy C x j k i) := by
  simp only [Discrepancy, quotientRingCover, projectSystem, idealQuotientMap,
    Pi.sub_apply, Matrix.mulVec_apply_eq_sum, Matrix.map_apply, Ideal.quotientMap_mk,
    map_sub, map_sum, map_mul]

public theorem project_hasType (C : RingCover.{u, v, w} J ι) (N m : ℕ)
    (x : LocalSystem C) (ht : HasType C m x) :
    HasType (quotientRingCover C N) m (projectSystem C N x) := by
  intro j k i
  rw [project_discrepancy]
  have h := Ideal.mem_map_of_mem
    (Ideal.Quotient.mk (C.overlapIdeal j k ^ (N + 1))) (ht j k i)
  rw [Ideal.map_pow] at h
  exact h

/-- The quotient reflects every retained ideal-power condition. -/
public theorem quotient_mem_power_iff {R : Type*} [CommRing R]
    (I : Ideal R) (N d : ℕ) (hd : d ≤ N + 1) (x : R) :
    Ideal.Quotient.mk (I ^ (N + 1)) x ∈ jetIdeal I N ^ d ↔ x ∈ I ^ d := by
  change Ideal.Quotient.mk (I ^ (N + 1)) x ∈
    (I.map (Ideal.Quotient.mk (I ^ (N + 1)))) ^ d ↔ _
  rw [← Ideal.map_pow]
  constructor
  · intro hx
    obtain ⟨a, ha, he⟩ := (Ideal.mem_map_iff_of_surjective
      (Ideal.Quotient.mk (I ^ (N + 1))) Ideal.Quotient.mk_surjective).mp hx
    have hax : a - x ∈ I ^ (N + 1) := Ideal.Quotient.eq.mp he
    have hxa : x - a ∈ I ^ d :=
      Ideal.pow_le_pow_right hd (by simpa only [neg_sub] using (I ^ (N + 1)).neg_mem hax)
    simpa only [sub_add_cancel] using (I ^ d).add_mem hxa ha
  · exact Ideal.mem_map_of_mem (Ideal.Quotient.mk (I ^ (N + 1)))

public theorem project_inIdeal_iff (C : RingCover.{u, v, w} J ι) (N : ℕ)
    (x : LocalSystem C) :
    InIdeal (quotientRingCover C N) (projectSystem C N x) ↔ InIdeal C x := by
  constructor
  · intro hx j i
    have h := (quotient_mem_power_iff (C.ideal j) N 1 (by omega) (x j i))
    simp only [pow_one] at h
    exact h.mp (hx j i)
  · exact project_inIdeal C N x

set_option backward.isDefEq.respectTransparency false in
public theorem project_hasType_iff (C : RingCover.{u, v, w} J ι)
    (N m : ℕ) (hm : m ≤ N) (x : LocalSystem C) :
    HasType (quotientRingCover C N) m (projectSystem C N x) ↔ HasType C m x := by
  constructor
  · intro hx j k i
    apply (quotient_mem_power_iff (C.overlapIdeal j k) N (m + 1) (by omega)
      (Discrepancy C x j k i)).mp
    have h := hx j k i
    rw [project_discrepancy] at h
    simpa only [quotientRingCover] using h
  · exact project_hasType C N m x

@[expose] public def NonlinearPrefix (C : RingCover.{u, v, w} J ι)
    (P : LocalPolynomial C) : Prop :=
  ∀ j i, HasNoLowTerms (P j i)

@[expose] public def appendPolynomial (C : RingCover.{u, v, w} J ι)
    (P F : LocalPolynomial C) : LocalPolynomial C :=
  fun j i => P j i ++ F j i

@[expose] public def SolvesInverse (C : RingCover.{u, v, w} J ι)
    (P : LocalPolynomial C) (x s : LocalSystem C) : Prop :=
  ∀ j i, x j i + polynomialValue (P j i) (x j) = s j i

/-- The finite truncated equation, expressed in the original ring. -/
@[expose] public def SolvesInverseMod (C : RingCover.{u, v, w} J ι) (N : ℕ)
    (P : LocalPolynomial C) (x s : LocalSystem C) : Prop :=
  Agree C (N + 1) (x + Eval C P x) s

public theorem project_nonlinear (C : RingCover.{u, v, w} J ι) (N : ℕ)
    (P : LocalPolynomial C) (hP : NonlinearPrefix C P) :
    NonlinearPrefix (quotientRingCover C N) (projectPolynomial C N P) := by
  intro j i t ht
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
  exact hP j i a ha

set_option backward.isDefEq.respectTransparency false in
public theorem project_solves_of_mod (C : RingCover.{u, v, w} J ι) (N : ℕ)
    (P : LocalPolynomial C) (x s : LocalSystem C)
    (hx : SolvesInverseMod C N P x s) :
    SolvesInverse (quotientRingCover C N) (projectPolynomial C N P)
      (projectSystem C N x) (projectSystem C N s) := by
  intro j i
  change Ideal.Quotient.mk (C.ideal j ^ (N + 1)) (x j i) +
    polynomialValue (polyMap (Ideal.Quotient.mk (C.ideal j ^ (N + 1))) (P j i))
      (fun l => Ideal.Quotient.mk (C.ideal j ^ (N + 1)) (x j l)) =
    Ideal.Quotient.mk (C.ideal j ^ (N + 1)) (s j i)
  have he : Ideal.Quotient.mk (C.ideal j ^ (N + 1))
      (x j i + polynomialValue (P j i) (x j)) =
      Ideal.Quotient.mk (C.ideal j ^ (N + 1)) (s j i) :=
    Ideal.Quotient.eq.mpr (hx j i)
  simpa only [map_add, polynomialValue_map] using he

set_option backward.isDefEq.respectTransparency false in
public theorem solves_mod_of_project (C : RingCover.{u, v, w} J ι) (N : ℕ)
    (P : LocalPolynomial C) (x s : LocalSystem C)
    (hx : SolvesInverse (quotientRingCover C N) (projectPolynomial C N P)
      (projectSystem C N x) (projectSystem C N s)) :
    SolvesInverseMod C N P x s := by
  intro j i
  apply Ideal.Quotient.eq.mp
  have he := hx j i
  change Ideal.Quotient.mk (C.ideal j ^ (N + 1)) (x j i) +
    polynomialValue (polyMap (Ideal.Quotient.mk (C.ideal j ^ (N + 1))) (P j i))
      (fun l => Ideal.Quotient.mk (C.ideal j ^ (N + 1)) (x j l)) =
    Ideal.Quotient.mk (C.ideal j ^ (N + 1)) (s j i) at he
  simpa only [Pi.add_apply, Eval, map_add, polynomialValue_map] using he

public theorem solves_mod_mono (C : RingCover.{u, v, w} J ι)
    (N M : ℕ) (hNM : N ≤ M) (P : LocalPolynomial C)
    (x s : LocalSystem C) (h : SolvesInverseMod C M P x s) :
    SolvesInverseMod C N P x s := by
  intro j i
  exact Ideal.pow_le_pow_right (by omega : N + 1 ≤ M + 1) (h j i)

@[expose] public def HomogeneousDegree (C : RingCover.{u, v, w} J ι) (q : ℕ)
    (F : LocalPolynomial C) : Prop :=
  ∀ j i t, t ∈ F j i → t.2.length = q

public theorem homogeneous_degree_atLeast (C : RingCover.{u, v, w} J ι) (q : ℕ)
    (F : LocalPolynomial C) (hF : HomogeneousDegree C q F) : DegreeAtLeast C q F := by
  intro j i t ht
  exact (hF j i t ht).ge

public theorem nonlinear_append (C : RingCover.{u, v, w} J ι)
    (P F : LocalPolynomial C) (hP : NonlinearPrefix C P)
    (q : ℕ) (hq : 2 ≤ q) (hF : DegreeAtLeast C q F) :
    NonlinearPrefix C (appendPolynomial C P F) := by
  intro j i t ht
  rcases List.mem_append.mp ht with ht | ht
  · exact hP j i t ht
  · exact hq.trans (hF j i t ht)

/-- Existence of an actual inverse system over nilpotent chart ideals.
For chart rings R/I^(N+1), nilpotence is supplied by `jetIdeal_pow` in the
checked batch, rather than a new analytic assumption. -/
public theorem exists_nilpotent_inverse_system (C : RingCover.{u, v, w} J ι)
    (N : ℕ) (hNil : ∀ j, C.ideal j ^ (N + 1) = ⊥)
    (P : LocalPolynomial C) (hP : NonlinearPrefix C P)
    (s : LocalSystem C) (hs : InIdeal C s) :
    ∃ x : LocalSystem C, InIdeal C x ∧ SolvesInverse C P x s := by
  have hloc (j : J) : ∃ x : ι → C.Ring j,
      (∀ i, x i ∈ C.ideal j) ∧
      (∀ i, x i + polynomialValue (P j i) x = s j i) := by
    obtain ⟨x, hx, _⟩ := nilpotent_polynomial_inverse (C.ideal j)
      (P j) (hP j) N (hNil j) ⟨s j, hs j⟩
    exact ⟨x.val, x.property, hx⟩
  choose x hx he using hloc
  exact ⟨x, hx, he⟩

/-- The inverse on each finite quotient is unique. -/
public theorem nilpotent_inverse_system_unique (C : RingCover.{u, v, w} J ι)
    (N : ℕ) (hNil : ∀ j, C.ideal j ^ (N + 1) = ⊥)
    (P : LocalPolynomial C) (hP : NonlinearPrefix C P)
    (s x y : LocalSystem C) (hs : InIdeal C s)
    (hx : InIdeal C x) (hy : InIdeal C y)
    (hex : SolvesInverse C P x s) (hey : SolvesInverse C P y s) : x = y := by
  funext j
  obtain ⟨z, _hz, huniq⟩ := nilpotent_polynomial_inverse (C.ideal j)
    (P j) (hP j) N (hNil j) ⟨s j, hs j⟩
  have hxz := huniq ⟨x j, hx j⟩ (hex j)
  have hyz := huniq ⟨y j, hy j⟩ (hey j)
  exact congrArg Subtype.val (hxz.trans hyz.symm)

/-- A named canonical inverse, defined by the proved existence/uniqueness
theorem; it is not an assumed inverse operation. -/
@[expose] public noncomputable def canonicalInverse (C : RingCover.{u, v, w} J ι)
    (N : ℕ) (hNil : ∀ j, C.ideal j ^ (N + 1) = ⊥)
    (P : LocalPolynomial C) (hP : NonlinearPrefix C P)
    (s : LocalSystem C) (hs : InIdeal C s) : LocalSystem C :=
  Classical.choose (exists_nilpotent_inverse_system C N hNil P hP s hs)

public theorem canonicalInverse_spec (C : RingCover.{u, v, w} J ι)
    (N : ℕ) (hNil : ∀ j, C.ideal j ^ (N + 1) = ⊥)
    (P : LocalPolynomial C) (hP : NonlinearPrefix C P)
    (s : LocalSystem C) (hs : InIdeal C s) :
    InIdeal C (canonicalInverse C N hNil P hP s hs) ∧
    SolvesInverse C P (canonicalInverse C N hNil P hP s hs) s :=
  Classical.choose_spec (exists_nilpotent_inverse_system C N hNil P hP s hs)

/-- The canonical inverse in the genuine degree-N quotient of any cover. -/
@[expose] public noncomputable def canonicalJetInverse (C : RingCover.{u, v, w} J ι)
    (N : ℕ) (P : LocalPolynomial C) (hP : NonlinearPrefix C P)
    (s : LocalSystem C) (hs : InIdeal C s) : LocalSystem (quotientRingCover C N) :=
  canonicalInverse (quotientRingCover C N) N (quotientRingCover_nilpotent C N)
    (projectPolynomial C N P) (project_nonlinear C N P hP)
    (projectSystem C N s) (project_inIdeal C N s hs)

public theorem canonicalJetInverse_spec (C : RingCover.{u, v, w} J ι)
    (N : ℕ) (P : LocalPolynomial C) (hP : NonlinearPrefix C P)
    (s : LocalSystem C) (hs : InIdeal C s) :
    InIdeal (quotientRingCover C N) (canonicalJetInverse C N P hP s hs) ∧
    SolvesInverse (quotientRingCover C N) (projectPolynomial C N P)
      (canonicalJetInverse C N P hP s hs) (projectSystem C N s) :=
  canonicalInverse_spec (quotientRingCover C N) N (quotientRingCover_nilpotent C N)
    (projectPolynomial C N P) (project_nonlinear C N P hP)
    (projectSystem C N s) (project_inIdeal C N s hs)

/-- Any actual solution of the truncated equation has the canonical finite
jet.  This is the bridge used for a holomorphic inverse whose infinite
series reduces to the finite prefix modulo I^(N+1). -/
public theorem canonical_jet_agrees_of_mod (C : RingCover.{u, v, w} J ι)
    (N : ℕ) (P : LocalPolynomial C) (hP : NonlinearPrefix C P)
    (s x : LocalSystem C) (hs : InIdeal C s) (hx : InIdeal C x)
    (he : SolvesInverseMod C N P x s) :
    canonicalJetInverse C N P hP s hs = projectSystem C N x := by
  obtain ⟨hcan, hecan⟩ := canonicalJetInverse_spec C N P hP s hs
  exact nilpotent_inverse_system_unique (quotientRingCover C N) N
    (quotientRingCover_nilpotent C N) (projectPolynomial C N P)
    (project_nonlinear C N P hP) (projectSystem C N s)
    (canonicalJetInverse C N P hP s hs) (projectSystem C N x)
    (project_inIdeal C N s hs) hcan (project_inIdeal C N x hx) hecan
    (project_solves_of_mod C N P x s he)

public theorem actual_type_of_canonical_jet (C : RingCover.{u, v, w} J ι)
    (N m : ℕ) (hm : m ≤ N) (P : LocalPolynomial C) (hP : NonlinearPrefix C P)
    (s x : LocalSystem C) (hs : InIdeal C s) (hx : InIdeal C x)
    (he : SolvesInverseMod C N P x s)
    (ht : HasType (quotientRingCover C N) m (canonicalJetInverse C N P hP s hs)) :
    HasType C m x := by
  rw [canonical_jet_agrees_of_mod C N P hP s x hs hx he] at ht
  exact (project_hasType_iff C N m hm x).mp ht

/-- Types of canonical inverses are compatible across genuine quotient
levels.  This supplies the next induction step's larger quotient without
assuming a coherent family of inverses. -/
public theorem canonical_jet_type_lifts (C : RingCover.{u, v, w} J ι)
    (N M m : ℕ) (hNM : N ≤ M) (hm : m ≤ N)
    (P : LocalPolynomial C) (hP : NonlinearPrefix C P)
    (s : LocalSystem C) (hs : InIdeal C s)
    (ht : HasType (quotientRingCover C N) m (canonicalJetInverse C N P hP s hs)) :
    HasType (quotientRingCover C M) m (canonicalJetInverse C M P hP s hs) := by
  obtain ⟨x, hrep⟩ := projectSystem_surjective C M (canonicalJetInverse C M P hP s hs)
  obtain ⟨hxM, heM⟩ := canonicalJetInverse_spec C M P hP s hs
  rw [← hrep] at hxM heM
  have hx : InIdeal C x := (project_inIdeal_iff C M x).mp hxM
  have hmodM := solves_mod_of_project C M P x s heM
  have hmodN := solves_mod_mono C N M hNM P x s hmodM
  have htx : HasType C m x := actual_type_of_canonical_jet C N m hm P hP s x hs hx hmodN ht
  rw [← hrep]
  exact project_hasType C M m x htx

/-- Any inverse of a nonlinear prefix retains the first-order frame. -/
public theorem inverse_first_order (C : RingCover.{u, v, w} J ι)
    (P : LocalPolynomial C) (hP : NonlinearPrefix C P)
    (x s : LocalSystem C) (hx : InIdeal C x)
    (he : SolvesInverse C P x s) : Agree C 2 x s := by
  intro j i
  exact polynomial_inverse_first_order (C.ideal j) (P j) (hP j)
    (x j) (s j) (hx j) (he j) i

/-- Equality through degree m preserves the type-m property. -/
public theorem hasType_of_agree (C : RingCover.{u, v, w} J ι) (m : ℕ)
    (x y : LocalSystem C) (ht : HasType C m x)
    (hyx : Agree C (m + 1) y x) : HasType C m y := by
  have ha : Agree C (m + 1) (y - x) 0 := by
    intro j i
    simpa using hyx j i
  have h := discrepancy_mem_pow C (m + 1) (y - x) ha
  intro j k i
  have hsum := (C.overlapIdeal j k ^ (m + 1)).add_mem (h j k i) (ht j k i)
  simpa only [discrepancy_sub, sub_add_cancel] using hsum

/-- The actual next inverse differs from the old inverse by minus the
chosen homogeneous correction, modulo the next ideal power. -/
public theorem inverse_prefix_correction_leading (C : RingCover.{u, v, w} J ι)
    (P F : LocalPolynomial C) (hP : NonlinearPrefix C P)
    (q : ℕ) (hq : 2 ≤ q) (hF : DegreeAtLeast C q F)
    (x y s : LocalSystem C) (hx : InIdeal C x) (hy : InIdeal C y)
    (hex : SolvesInverse C P x s)
    (hey : SolvesInverse C (appendPolynomial C P F) y s) :
    Agree C (q + 1) (x - y) (Eval C F x) := by
  intro j i
  exact inverse_correction_leading (C.ideal j) (P j) (F j) (hP j)
    q hq (hF j) (x j) (y j) (s j) (hx j) (hy j) (hex j) (hey j) i

/-- All preexisting inverse jets below q remain fixed. -/
public theorem inverse_prefix_keeps_lower_jets (C : RingCover.{u, v, w} J ι)
    (P F : LocalPolynomial C) (hP : NonlinearPrefix C P)
    (q : ℕ) (hq : 1 ≤ q) (hF : DegreeAtLeast C q F)
    (x y s : LocalSystem C) (hx : InIdeal C x) (hy : InIdeal C y)
    (hex : SolvesInverse C P x s)
    (hey : SolvesInverse C (appendPolynomial C P F) y s) : Agree C q x y := by
  intro j i
  exact polynomial_high_order_inverse_stable (C.ideal j) (P j) (F j) (hP j)
    q hq (hF j) (x j) (y j) (s j) (hx j) (hy j) (hex j) (hey j) i

/-- The main concrete step: F represents the same primitive a that solves
the current principal discrepancy.  The proof computes the leading change
of the inverse and obtains the improved type.  No new-system hypothesis is
hidden in `hprimitive` or `hrepresent`: both are linear principal-part
identities for the old, already fixed system. -/
public theorem polynomial_step_of_primitive (C : RingCover.{u, v, w} J ι)
    (P F : LocalPolynomial C) (hP : NonlinearPrefix C P)
    (m : ℕ) (hm : 1 ≤ m) (hF : DegreeAtLeast C (m + 1) F)
    (x y s a : LocalSystem C) (hx : InIdeal C x) (hy : InIdeal C y)
    (hex : SolvesInverse C P x s)
    (hey : SolvesInverse C (appendPolynomial C P F) y s)
    (hprimitive : ∀ j k i, Discrepancy C x j k i - Discrepancy C a j k i ∈
      C.overlapIdeal j k ^ (m + 2))
    (hrepresent : Agree C (m + 2) a (Eval C F x)) :
    HasType C (m + 1) y ∧ Agree C (m + 1) x y := by
  have hlead := inverse_prefix_correction_leading C P F hP (m + 1)
    (by omega) hF x y s hx hy hex hey
  have heq : Agree C (m + 2) (x - y) a :=
    agree_trans C hlead (agree_symm C hrepresent)
  have hord : Agree C (m + 2) ((x - y) - a) 0 := by
    intro j i
    simpa using heq j i
  have hδ := discrepancy_mem_pow C (m + 2) ((x - y) - a) hord
  refine ⟨?_, inverse_prefix_keeps_lower_jets C P F hP (m + 1)
    (by omega) hF x y s hx hy hex hey⟩
  intro j k i
  have h := (C.overlapIdeal j k ^ (m + 2)).sub_mem
    (hprimitive j k i) (hδ j k i)
  simp only [discrepancy_sub] at h
  have hid : (Discrepancy C x j k i - Discrepancy C a j k i) -
      ((Discrepancy C x j k i - Discrepancy C y j k i) - Discrepancy C a j k i) =
      Discrepancy C y j k i := by ring
  rw [hid] at h
  simpa only [Nat.add_assoc] using h

/-- The correction step directly in terms of the actual coefficient-sheaf
primitive b.  In the analytic induction b is the bounded primitive supplied
by Lemma 2.1, and F is the extension of this very b supplied by Condition
III.  This theorem proves the improvement from their principal-part
identity; it does not assume an extension of the old polynomial prefix. -/
public theorem polynomial_step_of_coefficient_primitive
    {X : Type u} [TopologicalSpace X] (S : SectionSheaf.{u, z} X)
    (U : J → TopologicalSpace.Opens X) (C : RingCover.{u, v, w} J ι)
    (m : ℕ) (hm : 1 ≤ m)
    (R : PrincipalRealization S U C m) (hfaith : FaithfulPrincipalParts S U C m R)
    (P F : LocalPolynomial C) (hP : NonlinearPrefix C P)
    (hF : DegreeAtLeast C (m + 1) F)
    (x y s : LocalSystem C) (hx : InIdeal C x) (hy : InIdeal C y)
    (hex : SolvesInverse C P x s)
    (hey : SolvesInverse C (appendPolynomial C P F) y s)
    (htx : HasType C m x) (b : CechZero S U)
    (hb : IsCechPrimitive S U (R.discrepancyPart x htx) b)
    (hlift : R.localPart (Eval C F x) (eval_mem_order C (m + 1) F hF x hx) = b) :
    HasType C (m + 1) y ∧ Agree C (m + 1) x y := by
  apply polynomial_step_of_primitive C P F hP m hm hF x y s (Eval C F x)
    hx hy hex hey
  · exact coefficient_primitive_cancels S U C m R hfaith x (Eval C F x) htx
      (eval_mem_order C (m + 1) F hF x hx) b hb hlift
  · intro j i
    simp

/-- A local coefficient lift, separate from global flatness.  The
coefficients need not be constant and the lift need not be linear. -/
@[expose] public def LocalHomogeneousLifts (C : RingCover.{u, v, w} J ι)
    (s : LocalSystem C) : Prop :=
  ∀ q, 2 ≤ q → ∀ a : LocalSystem C, Agree C q a 0 →
    ∃ F : LocalPolynomial C, HomogeneousDegree C q F ∧ Agree C (q + 1) a (Eval C F s)

/-- Changing a first-order-equivalent argument does not change a leading
homogeneous coefficient. -/
public theorem homogeneous_lift_at_inverse (C : RingCover.{u, v, w} J ι)
    (q : ℕ) (F : LocalPolynomial C) (hF : DegreeAtLeast C q F)
    (s x a : LocalSystem C) (hs : InIdeal C s) (hx : InIdeal C x)
    (hxs : Agree C 2 x s) (ha : Agree C (q + 1) a (Eval C F s)) :
    Agree C (q + 1) a (Eval C F x) := by
  have hchange : Agree C (q + 1) (Eval C F x) (Eval C F s) := by
    intro j i
    have h := polynomialValue_sub_mem_order (C.ideal j) (F j i) q
      (hF j i) (x j) (s j) (hx j) (hs j) 2 (by omega) (hxs j)
    have he : 2 + q - 1 = q + 1 := by omega
    simpa only [Eval, he] using h
  exact agree_trans C ha (agree_symm C hchange)

/-- A finite-prefix step from the original higher-type witness: first
derive obstruction vanishing, then lift its primitive to actual polynomial
coefficients, then construct the new inverse over the finite quotient.
Only the first-order frame is shared with the higher-type witness. -/
public theorem finite_prefix_step_from_higher_type (C : RingCover.{u, v, w} J ι)
    (N : ℕ) (hNil : ∀ j, C.ideal j ^ (N + 1) = ⊥)
    (s : LocalSystem C) (hs : InIdeal C s)
    (hflat : FlatLeadingLifts C s) (hloc : LocalHomogeneousLifts C s)
    (P : LocalPolynomial C) (hP : NonlinearPrefix C P)
    (m : ℕ) (hm : 1 ≤ m)
    (x w : LocalSystem C) (hx : InIdeal C x) (hw : InIdeal C w)
    (hex : SolvesInverse C P x s) (hws : Agree C 2 w s)
    (htx : HasType C m x) (htw : HasType C (m + 1) w) :
    ∃ F : LocalPolynomial C, ∃ y : LocalSystem C,
      HomogeneousDegree C (m + 1) F ∧ InIdeal C y ∧
      SolvesInverse C (appendPolynomial C P F) y s ∧
      HasType C (m + 1) y ∧ Agree C (m + 1) x y := by
  have hxs := inverse_first_order C P hP x s hx hex
  obtain ⟨a, ha, hp⟩ := ueda_vanishing_of_higher_type_witness C s hs hflat
    m hm x w hx hw hxs hws htx htw
  obtain ⟨F, hFhom, hrepresent⟩ := hloc (m + 1) (by omega) a ha
  have hF := homogeneous_degree_atLeast C (m + 1) F hFhom
  have hF' := nonlinear_append C P F hP (m + 1) (by omega) hF
  obtain ⟨y, hy, hey⟩ := exists_nilpotent_inverse_system C N hNil
    (appendPolynomial C P F) hF' s hs
  have hrep := homogeneous_lift_at_inverse C (m + 1) F hF s x a hs hx hxs hrepresent
  have hstep := polynomial_step_of_primitive C P F hP m hm hF x y s a hx hy hex hey
    (fun j k i => by simpa only [discrepancy_zero, sub_zero] using hp j k i) hrep
  exact ⟨F, y, hFhom, hy, hey, hstep.1, hstep.2⟩

/-- Every higher convergent completion uses the same lower jet.  The
formal assertion here concerns any further finite polynomial tail; passing
from an analytic series to its finite jet is a separate analytic bridge. -/
public theorem higher_tail_preserves_improved_type (C : RingCover.{u, v, w} J ι)
    (P H : LocalPolynomial C) (hP : NonlinearPrefix C P)
    (m : ℕ) (hH : DegreeAtLeast C (m + 2) H)
    (y z s : LocalSystem C) (hy : InIdeal C y) (hz : InIdeal C z)
    (hey : SolvesInverse C P y s)
    (hez : SolvesInverse C (appendPolynomial C P H) z s)
    (hty : HasType C (m + 1) y) : HasType C (m + 1) z := by
  have hyz := inverse_prefix_keeps_lower_jets C P H hP (m + 2)
    (by omega) hH y z s hy hz hey hez
  apply hasType_of_agree C (m + 1) y z hty
  simpa only [Nat.add_assoc] using agree_symm C hyz

end Ueda

end Component_FormalCorrectionInduction

/- Component: OriginalRingBoundedStep.lean -/
section Component_OriginalRingBoundedStep

/-!
# Bounded corrections in the original coefficient rings

The old and new inverse equations need hold only modulo the current ideal
power.  Their canonical inverses are constructed in genuine quotients,
but every chosen polynomial coefficient remains in the original ring.
Thus no flat-section theorem inside a nilpotent quotient is assumed.

The bound predicates below are intended as pointwise uniform bounds on
actual sections.  Solving and extension are required only when such a
finite bound is supplied.  Unbounded holomorphic cochains are not silently
assigned real sup norms or included in the bounded extension hypothesis.
-/

namespace Ueda

open Theorem38

universe u v w z

variable {J : Type u} {ι : Type v} [Fintype ι]

public theorem project_degreeAtLeast (C : RingCover.{u, v, w} J ι)
    (N q : ℕ) (F : LocalPolynomial C) (hF : DegreeAtLeast C q F) :
    DegreeAtLeast (quotientRingCover C N) q (projectPolynomial C N F) := by
  intro j i t ht
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
  exact hF j i a ha

public theorem project_appendPolynomial (C : RingCover.{u, v, w} J ι)
    (N : ℕ) (P F : LocalPolynomial C) :
    projectPolynomial C N (appendPolynomial C P F) =
      appendPolynomial (quotientRingCover C N)
        (projectPolynomial C N P) (projectPolynomial C N F) := by
  funext j i
  exact List.map_append

public theorem project_Eval (C : RingCover.{u, v, w} J ι)
    (N : ℕ) (P : LocalPolynomial C) (x : LocalSystem C) :
    projectSystem C N (Eval C P x) =
      Eval (quotientRingCover C N) (projectPolynomial C N P) (projectSystem C N x) := by
  funext j i
  exact polynomialValue_map (Ideal.Quotient.mk (C.ideal j ^ (N + 1))) (P j i) (x j)

public theorem project_agree_iff (C : RingCover.{u, v, w} J ι)
    (N q : ℕ) (hq : q ≤ N + 1) (x y : LocalSystem C) :
    Agree (quotientRingCover C N) q (projectSystem C N x) (projectSystem C N y) ↔
      Agree C q x y := by
  constructor
  · intro h j i
    apply (quotient_mem_power_iff (C.ideal j) N q hq (x j i - y j i)).mp
    rw [map_sub]
    exact h j i
  · exact project_agree C N q x y

/-- An inverse equation modulo an order at least two preserves the actual
first-order frame in the original ring. -/
public theorem inverse_mod_first_order (C : RingCover.{u, v, w} J ι)
    (N : ℕ) (hN : 1 ≤ N) (P : LocalPolynomial C) (hP : NonlinearPrefix C P)
    (x s : LocalSystem C) (hx : InIdeal C x)
    (hex : SolvesInverseMod C N P x s) : Agree C 2 x s := by
  have hp := eval_mem_order C 2 P hP x hx
  intro j i
  have he : x j i + polynomialValue (P j i) (x j) - s j i ∈ C.ideal j ^ 2 :=
    Ideal.pow_le_pow_right (by omega : 2 ≤ N + 1) (hex j i)
  have h := (C.ideal j ^ 2).sub_mem he (hp j i)
  simp only [Eval, Pi.zero_apply, sub_zero] at h
  convert h using 1 <;> ring

/-- Every canonical finite inverse has a representative in the original
coefficient ring satisfying the finite equation.  No actual analytic
inverse, compatible tower, or lifting principle is assumed. -/
public theorem exists_original_inverse_mod (C : RingCover.{u, v, w} J ι)
    (N : ℕ) (P : LocalPolynomial C) (hP : NonlinearPrefix C P)
    (s : LocalSystem C) (hs : InIdeal C s) :
    ∃ x : LocalSystem C, InIdeal C x ∧ SolvesInverseMod C N P x s ∧
      projectSystem C N x = canonicalJetInverse C N P hP s hs := by
  obtain ⟨x, he⟩ := projectSystem_surjective C N (canonicalJetInverse C N P hP s hs)
  obtain ⟨hx, hxe⟩ := canonicalJetInverse_spec C N P hP s hs
  rw [← he] at hx hxe
  exact ⟨x, (project_inIdeal_iff C N x).mp hx,
    solves_mod_of_project C N P x s hxe, he⟩

/-- A typed representative of the finite inverse determines the type of
the canonical inverse itself. -/
public theorem canonical_jet_has_type_of_mod (C : RingCover.{u, v, w} J ι)
    (N m : ℕ) (P : LocalPolynomial C) (hP : NonlinearPrefix C P)
    (s x : LocalSystem C) (hs : InIdeal C s) (hx : InIdeal C x)
    (he : SolvesInverseMod C N P x s) (ht : HasType C m x) :
    HasType (quotientRingCover C N) m (canonicalJetInverse C N P hP s hs) := by
  rw [canonical_jet_agrees_of_mod C N P hP s x hs hx he]
  exact project_hasType C N m x ht

/-- The next induction stage may use an original-ring representative of
a larger canonical quotient, retaining every type already established at
the smaller quotient. -/
public theorem exists_typed_original_inverse_mod (C : RingCover.{u, v, w} J ι)
    (N M m : ℕ) (hNM : N ≤ M) (hm : m ≤ N)
    (P : LocalPolynomial C) (hP : NonlinearPrefix C P)
    (s : LocalSystem C) (hs : InIdeal C s)
    (ht : HasType (quotientRingCover C N) m (canonicalJetInverse C N P hP s hs)) :
    ∃ x : LocalSystem C, InIdeal C x ∧ SolvesInverseMod C M P x s ∧
      HasType C m x ∧ projectSystem C M x = canonicalJetInverse C M P hP s hs := by
  obtain ⟨x, hx, hxe, he⟩ := exists_original_inverse_mod C M P hP s hs
  have htx := actual_type_of_canonical_jet C N m hm P hP s x hs hx
    (solves_mod_mono C N M hNM P x s hxe) ht
  exact ⟨x, hx, hxe, htx, he⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual primitive improves an inverse equation modulo `I^(m+2)`.
The result is proved by projecting into the true quotient and reflecting
the retained order back into the original ring. -/
public theorem polynomial_step_of_primitive_mod (C : RingCover.{u, v, w} J ι)
    (P F : LocalPolynomial C) (hP : NonlinearPrefix C P)
    (m : ℕ) (hm : 1 ≤ m) (hF : DegreeAtLeast C (m + 1) F)
    (x y s a : LocalSystem C) (hx : InIdeal C x) (hy : InIdeal C y)
    (hex : SolvesInverseMod C (m + 1) P x s)
    (hey : SolvesInverseMod C (m + 1) (appendPolynomial C P F) y s)
    (hprimitive : ∀ j k i, Discrepancy C x j k i - Discrepancy C a j k i ∈
      C.overlapIdeal j k ^ (m + 2))
    (hrepresent : Agree C (m + 2) a (Eval C F x)) :
    HasType C (m + 1) y ∧ Agree C (m + 1) x y := by
  have hxe := project_solves_of_mod C (m + 1) P x s hex
  have hye := project_solves_of_mod C (m + 1) (appendPolynomial C P F) y s hey
  rw [project_appendPolynomial] at hye
  have hpQ : ∀ j k i,
      Discrepancy (quotientRingCover C (m + 1)) (projectSystem C (m + 1) x) j k i -
        Discrepancy (quotientRingCover C (m + 1)) (projectSystem C (m + 1) a) j k i ∈
          (quotientRingCover C (m + 1)).overlapIdeal j k ^ (m + 2) := by
    intro j k i
    rw [project_discrepancy, project_discrepancy]
    change Ideal.Quotient.mk (C.overlapIdeal j k ^ (m + 1 + 1))
        (Discrepancy C x j k i) -
      Ideal.Quotient.mk (C.overlapIdeal j k ^ (m + 1 + 1))
        (Discrepancy C a j k i) ∈ jetIdeal (C.overlapIdeal j k) (m + 1) ^ (m + 2)
    rw [← map_sub]
    exact (quotient_mem_power_iff (C.overlapIdeal j k) (m + 1) (m + 2)
      (by omega) _).mpr (hprimitive j k i)
  have hrQ := project_agree C (m + 1) (m + 2) a (Eval C F x) hrepresent
  rw [project_Eval] at hrQ
  have hstep := polynomial_step_of_primitive (quotientRingCover C (m + 1))
    (projectPolynomial C (m + 1) P) (projectPolynomial C (m + 1) F)
    (project_nonlinear C (m + 1) P hP) m hm
    (project_degreeAtLeast C (m + 1) (m + 1) F hF)
    (projectSystem C (m + 1) x) (projectSystem C (m + 1) y)
    (projectSystem C (m + 1) s) (projectSystem C (m + 1) a)
    (project_inIdeal C (m + 1) x hx) (project_inIdeal C (m + 1) y hy)
    hxe hye hpQ hrQ
  exact ⟨(project_hasType_iff C (m + 1) (m + 1) le_rfl y).mp hstep.1,
    (project_agree_iff C (m + 1) (m + 1) (by omega) x y).mp hstep.2⟩

variable {X : Type u} [TopologicalSpace X]

/-- Bounded one-step construction in the original rings.  The cochain
boundary may be supplied by the proved refined-cover vanishing theorem.
The bound predicates are ordinary finite pointwise bounds: the classical
solver and extension apply only to cochains for which a bound is proved. -/
public theorem bounded_original_polynomial_step_of_coboundary
    (S : SectionSheaf.{u, z} X) (U : J → TopologicalSpace.Opens X)
    (C : RingCover.{u, v, w} J ι)
    (s : LocalSystem C) (hs : InIdeal C s)
    (P : LocalPolynomial C) (hP : NonlinearPrefix C P)
    (m : ℕ) (hm : 1 ≤ m) (x : LocalSystem C) (hx : InIdeal C x)
    (hex : SolvesInverseMod C (m + 1) P x s) (htx : HasType C m x)
    (R : PrincipalRealization S U C m) (hfaith : FaithfulPrincipalParts S U C m R)
    (aBound : CechZero S U → ℝ → Prop) (gBound : CechOne S U → ℝ → Prop)
    (fBound : LocalPolynomial C → ℝ → Prop)
    (hfmono : ∀ F B₁ B₂, B₁ ≤ B₂ → fBound F B₁ → fBound F B₂)
    (K D e A : ℝ) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (he : 0 < e) (hA : 0 ≤ A) (hcost : 2 * K * D ≤ e⁻¹)
    (hsolve : ∀ g B, 0 ≤ B → gBound g B → CechCoboundary S U g →
      ∃ b, IsCechPrimitive S U g b ∧ aBound b (K * B))
    (hextend : ∀ b B, 0 ≤ B → aBound b B →
      ∃ F : LocalPolynomial C, ∃ hF : HomogeneousDegree C (m + 1) F,
        R.localPart (Eval C F x)
          (eval_mem_order C (m + 1) F (homogeneous_degree_atLeast C _ F hF) x hx) = b ∧
        fBound F (D * B))
    (hboundary : CechCoboundary S U (R.discrepancyPart x htx))
    (hg : gBound (R.discrepancyPart x htx) (2 * (e * A))) :
    ∃ b : CechZero S U, ∃ F : LocalPolynomial C, ∃ y : LocalSystem C,
      IsCechPrimitive S U (R.discrepancyPart x htx) b ∧
      HomogeneousDegree C (m + 1) F ∧ fBound F A ∧
      InIdeal C y ∧ SolvesInverseMod C (m + 1) (appendPolynomial C P F) y s ∧
      HasType C (m + 1) y ∧ Agree C (m + 1) x y := by
  have hB : 0 ≤ 2 * (e * A) := mul_nonneg (by norm_num) (mul_nonneg he.le hA)
  obtain ⟨b, hb, hbnorm⟩ := hsolve _ (2 * (e * A)) hB hg hboundary
  obtain ⟨F, hFhom, hFrepr, hFnorm⟩ :=
    hextend b (K * (2 * (e * A))) (mul_nonneg hK hB) hbnorm
  have hF := homogeneous_degree_atLeast C (m + 1) F hFhom
  have hP' := nonlinear_append C P F hP (m + 1) (by omega) hF
  obtain ⟨y, hy, hey, _⟩ := exists_original_inverse_mod C (m + 1)
    (appendPolynomial C P F) hP' s hs
  have hprimitive := coefficient_primitive_cancels S U C m R hfaith x (Eval C F x)
    htx (eval_mem_order C (m + 1) F hF x hx) b hb hFrepr
  have hrepresent : Agree C (m + 2) (Eval C F x) (Eval C F x) := by
    intro j i
    simp
  have hstep := polynomial_step_of_primitive_mod C P F hP m hm hF
    x y s (Eval C F x) hx hy hex hey hprimitive hrepresent
  refine ⟨b, F, y, hb, hFhom, ?_, hy, hey, hstep⟩
  apply hfmono F (D * (K * (2 * (e * A)))) A ?_ hFnorm
  apply correctionCostBound (2 * K * D) e A (e * A)
      (D * (K * (2 * (e * A))))
      (mul_nonneg (mul_nonneg (by norm_num) hK) hD) he hA hcost le_rfl
  exact le_of_eq (by ring)

/-- Derive the boundary needed in the bounded step from an arbitrary
higher-type defining system with the same first-order frame.  Its higher
coefficients need not agree with the chosen inverse prefix. -/
public theorem original_inverse_mod_obstruction_vanishes
    (S : SectionSheaf.{u, z} X) (U : J → TopologicalSpace.Opens X)
    (C : RingCover.{u, v, w} J ι) (s : LocalSystem C) (hs : InIdeal C s)
    (hflat : FlatLeadingLifts C s)
    (P : LocalPolynomial C) (hP : NonlinearPrefix C P)
    (m : ℕ) (hm : 1 ≤ m) (x w : LocalSystem C)
    (hx : InIdeal C x) (hw : InIdeal C w)
    (hex : SolvesInverseMod C (m + 1) P x s)
    (hws : Agree C 2 w s) (htx : HasType C m x) (htw : HasType C (m + 1) w)
    (R : PrincipalRealization S U C m) :
    CechCoboundary S U (R.discrepancyPart x htx) := by
  have hxs := inverse_mod_first_order C (m + 1) (by omega) P hP x s hx hex
  exact realize_obstruction_vanishing S U C m R x htx
    (ueda_vanishing_of_higher_type_witness C s hs hflat m hm
      x w hx hw hxs hws htx htw)

end Ueda

end Component_OriginalRingBoundedStep

/- Component: AmbientPrimitiveLift.lean -/
section Component_AmbientPrimitiveLift

/-!
# The same bounded coefficient primitive has an actual ambient lift

This module joins the scalar extension condition to the ideal-power
correction algebra.  Coefficient sections are represented by actual
homogeneous polynomials on the center.  Scalar Condition III constructs
holomorphic coefficient functions on the fixed ambient neighborhoods, with
the exact Fischer factor `D * sqrt(r * choose(r+q-1,q))`.  Their word
polynomials in genuine holomorphic germ rings are constructed explicitly.

The remaining lci input is a universal evaluation identity: in the chosen
first-order frame, the principal part of a homogeneous coefficient
polynomial is its restriction to the center.  Its ordinary quotient
congruence is stated separately.  Neither input asserts existence of a
correction, a bounded primitive, or improved type.
-/

open scoped Topology Manifold ContDiff BigOperators
open Filter Set TopologicalSpace

namespace Ueda

universe u v w

noncomputable section

variable {X : Type u} [TopologicalSpace X]
  {E H : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace H] (I : ModelWithCorners ℂ E H) [ChartedSpace H X]
  {J ι : Type u} [Fintype ι] [DecidableEq ι]

/-- Actual homogeneous polynomial coefficient functions on fixed ambient
open sets.  No norm or existence of an extension is built into the data. -/
public structure AmbientPolynomialFamily (V : J → Set X) (q : ℕ) where
  polynomial : J → X → ι → MvPolynomial ι ℂ
  homogeneous : ∀ j x, VectorHomogeneous q (polynomial j x)
  holomorphic : ∀ j i d,
    ContMDiffOn I 𝓘(ℂ) ∞ (fun x => (polynomial j x i).coeff d) (V j)

public theorem contMDiffOn_near_subset {S V : Set X} (hV : IsOpen V)
    (hSV : S ⊆ V) (f : X → ℂ) (hf : ContMDiffOn I 𝓘(ℂ) ∞ f V) :
    ∀ᶠ x in 𝓝ˢ S, ContMDiffAt I 𝓘(ℂ) ∞ f x := by
  have hneigh : V ∈ 𝓝ˢ S :=
    mem_nhdsSet_iff_forall.mpr (fun x hx => hV.mem_nhds (hSV hx))
  filter_upwards [hneigh] with x hx
  exact hf.contMDiffAt (hV.mem_nhds hx)

variable {I}

omit [Fintype ι] [DecidableEq ι] in
public theorem AmbientPolynomialFamily.holomorphic_near
    {U V : J → Set X} {q : ℕ} (F : AmbientPolynomialFamily (ι := ι) I V q)
    (hV : ∀ j, IsOpen (V j)) (hUV : ∀ j, U j ⊆ V j) (j : J) (i : ι)
    (d : ι →₀ ℕ) :
    ∀ᶠ x in 𝓝ˢ (U j), ContMDiffAt I 𝓘(ℂ) ∞
      (fun p => (F.polynomial j p i).coeff d) x :=
  contMDiffOn_near_subset I (hV j) (hUV j) _ (F.holomorphic j i d)

/-- Encoding of those same ambient coefficient functions in the original
holomorphic ring cover.  This does not choose new coefficient lifts. -/
@[expose] public def AmbientPolynomialFamily.toLocalPolynomial
    {U V : J → Set X} {q : ℕ} (F : AmbientPolynomialFamily (ι := ι) I V q)
    (hV : ∀ j, IsOpen (V j)) (hUV : ∀ j, U j ⊆ V j)
    (T : ∀ j k, Matrix ι ι (HolomorphicAlong I (U j ∩ U k))) :
    LocalPolynomial (holomorphicRingCover I U T) := fun j i =>
  Theorem38.polynomialWords (homogeneousGermPolynomial I q
    (fun x => F.polynomial j x i) (F.holomorphic_near hV hUV j i))

public theorem AmbientPolynomialFamily.toLocalPolynomial_homogeneous
    {U V : J → Set X} {q : ℕ} (F : AmbientPolynomialFamily (ι := ι) I V q)
    (hV : ∀ j, IsOpen (V j)) (hUV : ∀ j, U j ⊆ V j)
    (T : ∀ j k, Matrix ι ι (HolomorphicAlong I (U j ∩ U k))) :
    HomogeneousDegree (holomorphicRingCover I U T) q
      (F.toLocalPolynomial hV hUV T) := by
  intro j i t ht
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
  rw [Theorem38.exponentWord_length]
  exact homogeneousGermPolynomial_degree I q (fun x => F.polynomial j x i)
    (F.holomorphic_near hV hUV j i) d (Finset.mem_toList.mp hd)

/-- Pointwise finite bounds are used, avoiding a real supremum assigned to
an unbounded holomorphic section. -/
@[expose] public def AmbientPolynomialFamily.Bounded
    {V : J → Set X} {q : ℕ} (F : AmbientPolynomialFamily (ι := ι) I V q) (A : ℝ) : Prop :=
  ∀ j x, x ∈ V j → fischerNorm q (F.polynomial j x) ≤ A

variable (I)

/-- Extend an actual homogeneous center coefficient family.  The factor
uses the monomial dimension, not the larger space of ordered tensors. -/
public theorem exists_bounded_ambient_polynomial_family
    (U V : J → Set X) (D : ℝ)
    (hExt : ∀ j, ScalarBoundedHolomorphicExtension I (U j) (V j) D)
    (q : ℕ) (P : J → X → ι → MvPolynomial ι ℂ)
    (hP : ∀ j x, x ∈ U j → VectorHomogeneous q (P j x))
    (hhol : ∀ j i d, LocallyHolomorphicOnSubset I (U j)
      (fun x => (P j x i).coeff d))
    (A : ℝ) (hA : 0 ≤ A)
    (hbound : ∀ j x, x ∈ U j → fischerNorm q (P j x) ≤ A) :
    ∃ F : AmbientPolynomialFamily (ι := ι) I V q,
      (∀ j, EqOn (F.polynomial j) (P j) (U j)) ∧
      F.Bounded (D * Real.sqrt
        ((Fintype.card ι * (Fintype.card ι + q - 1).choose q : ℕ) : ℝ) * A) := by
  have hex (j : J) := exists_fischer_polynomial_extension I (hExt j) q
    (P j) (hP j) (hhol j) A hA (hbound j)
  choose f hf hholF hEq hnorm using hex
  exact ⟨⟨f, hf, hholF⟩, hEq, hnorm⟩

section Principal

variable {Y : Type u} [TopologicalSpace Y]
  (S : SectionSheaf.{u, w} Y) (W : J → Opens Y) (U V : J → Set X)

/-- Local polynomial coordinates for sections of the degree-q coefficient
bundle.  Only the ordinary local trivialization properties used below are
required; no Čech solvability is assumed. -/
public structure PolynomialSectionCharts (q : ℕ) where
  coordinates : ∀ j, S.Section (W j) → X → ι → MvPolynomial ι ℂ
  homogeneous : ∀ j b x, x ∈ U j → VectorHomogeneous q (coordinates j b x)
  holomorphic : ∀ j b i d, LocallyHolomorphicOnSubset I (U j)
    (fun x => (coordinates j b x i).coeff d)
  injective : ∀ j b c, EqOn (coordinates j b) (coordinates j c) (U j) → b = c

variable {I S W U V}

/-- The actual uniform bound on a coefficient 0-cochain in its Fischer
frames.  In particular the predicate explicitly restricts to bounded
sections, as required by scalar Condition III. -/
@[expose] public def PolynomialSectionCharts.Bounded {q : ℕ}
    (A : PolynomialSectionCharts (ι := ι) I S W U q) (b : CechZero S W) (B : ℝ) : Prop :=
  ∀ j x, x ∈ U j → fischerNorm q (A.coordinates j (b j) x) ≤ B

variable (I S W U V)

/-- The standard lci principal-evaluation law and quotient congruence.
This is an identity for every already-given ambient polynomial, not an
extension theorem.  The frame `s` represents the chosen conormal basis. -/
public structure LciCoefficientEvaluation
    (hV : ∀ j, IsOpen (V j)) (hUV : ∀ j, U j ⊆ V j)
    (T : ∀ j k, Matrix ι ι (HolomorphicAlong I (U j ∩ U k)))
    (m : ℕ) (s : LocalSystem (holomorphicRingCover I U T))
    (hs : InIdeal (holomorphicRingCover I U T) s)
    (R : PrincipalRealization S W (holomorphicRingCover I U T) m)
    (A : PolynomialSectionCharts (ι := ι) I S W U (m + 1)) : Prop where
  local_congr : ∀ a b ha hb,
    Agree (holomorphicRingCover I U T) (m + 2) a b → R.localPart a ha = R.localPart b hb
  evaluate : ∀ F : AmbientPolynomialFamily (ι := ι) I V (m + 1),
    ∀ j x, x ∈ U j →
      A.coordinates j
        ((R.localPart
          (Eval (holomorphicRingCover I U T) (F.toLocalPolynomial hV hUV T) s)
          (eval_mem_order (holomorphicRingCover I U T) (m + 1)
            (F.toLocalPolynomial hV hUV T)
            (homogeneous_degree_atLeast _ _ _
              (F.toLocalPolynomial_homogeneous hV hUV T)) s hs)) j) x = F.polynomial j x

variable {I S W U V}

/-- Changing the current defining system while keeping its first-order
frame does not change the coefficient section represented by this SAME
ambient polynomial.  The congruence is proved by the polynomial order
estimate; the lci map only reads its quotient class. -/
public theorem LciCoefficientEvaluation.evaluate_at_inverse
    {hV : ∀ j, IsOpen (V j)} {hUV : ∀ j, U j ⊆ V j}
    {T : ∀ j k, Matrix ι ι (HolomorphicAlong I (U j ∩ U k))}
    {m : ℕ} {s : LocalSystem (holomorphicRingCover I U T)}
    {hs : InIdeal (holomorphicRingCover I U T) s}
    {R : PrincipalRealization S W (holomorphicRingCover I U T) m}
    {A : PolynomialSectionCharts (ι := ι) I S W U (m + 1)}
    (L : LciCoefficientEvaluation I S W U V hV hUV T m s hs R A)
    (F : AmbientPolynomialFamily (ι := ι) I V (m + 1))
    (x : LocalSystem (holomorphicRingCover I U T))
    (hx : InIdeal (holomorphicRingCover I U T) x)
    (hxs : Agree (holomorphicRingCover I U T) 2 x s) :
    ∀ j p, p ∈ U j →
      A.coordinates j
        ((R.localPart (Eval (holomorphicRingCover I U T) (F.toLocalPolynomial hV hUV T) x)
          (eval_mem_order _ _ _ (homogeneous_degree_atLeast _ _ _
            (F.toLocalPolynomial_homogeneous hV hUV T)) x hx)) j) p = F.polynomial j p := by
  let C := holomorphicRingCover I U T
  let P := F.toLocalPolynomial hV hUV T
  have hP : DegreeAtLeast C (m + 1) P :=
    homogeneous_degree_atLeast _ _ _ (F.toLocalPolynomial_homogeneous hV hUV T)
  have hchange : Agree C (m + 2) (Eval C P s) (Eval C P x) := by
    exact homogeneous_lift_at_inverse C (m + 1) P hP s x (Eval C P s)
      hs hx hxs (by intro j i; simp)
  have he := L.local_congr (Eval C P x) (Eval C P s)
    (eval_mem_order C (m + 1) P hP x hx) (eval_mem_order C (m + 1) P hP s hs)
    (agree_symm C hchange)
  intro j p hp
  rw [he]
  exact L.evaluate F j p hp

/-- The actual bounded primitive supplied by KS has an actual ambient
holomorphic lift of the same section, encoded in the same ring cover and
representing the same principal part at any first-order-equivalent current
system.  The extension is constructed, not supplied as an existence field. -/
public theorem exists_bounded_ambient_primitive_lift
    (D : ℝ) (hExt : ∀ j, ScalarBoundedHolomorphicExtension I (U j) (V j) D)
    (T : ∀ j k, Matrix ι ι (HolomorphicAlong I (U j ∩ U k)))
    (m : ℕ) (s : LocalSystem (holomorphicRingCover I U T))
    (hs : InIdeal (holomorphicRingCover I U T) s)
    (R : PrincipalRealization S W (holomorphicRingCover I U T) m)
    (A : PolynomialSectionCharts (ι := ι) I S W U (m + 1))
    (L : LciCoefficientEvaluation I S W U V
      (fun j => (hExt j).ambient_open) (fun j => (hExt j).center_subset) T m s hs R A)
    (x : LocalSystem (holomorphicRingCover I U T))
    (hx : InIdeal (holomorphicRingCover I U T) x)
    (hxs : Agree (holomorphicRingCover I U T) 2 x s)
    (b : CechZero S W) (B : ℝ) (hB : 0 ≤ B) (hb : A.Bounded b B) :
    ∃ F : AmbientPolynomialFamily (ι := ι) I V (m + 1),
      F.Bounded (D * Real.sqrt
        ((Fintype.card ι * (Fintype.card ι + (m + 1) - 1).choose (m + 1) : ℕ) : ℝ) * B) ∧
      (∀ j, EqOn (F.polynomial j) (A.coordinates j (b j)) (U j)) ∧
      ∃ hF : HomogeneousDegree (holomorphicRingCover I U T) (m + 1)
          (F.toLocalPolynomial (fun j => (hExt j).ambient_open)
            (fun j => (hExt j).center_subset) T),
        R.localPart
          (Eval (holomorphicRingCover I U T)
            (F.toLocalPolynomial (fun j => (hExt j).ambient_open)
              (fun j => (hExt j).center_subset) T) x)
          (eval_mem_order _ _ _ (homogeneous_degree_atLeast _ _ _ hF) x hx) = b := by
  obtain ⟨F, hEq, hbound⟩ := exists_bounded_ambient_polynomial_family I U V D hExt
    (m + 1) (fun j => A.coordinates j (b j)) (fun j => A.homogeneous j (b j))
    (fun j => A.holomorphic j (b j)) B hB hb
  refine ⟨F, hbound, hEq, F.toLocalPolynomial_homogeneous _ _ T, ?_⟩
  funext j
  apply A.injective j
  intro p hp
  exact (L.evaluate_at_inverse F x hx hxs j p hp).trans (hEq j hp)

/-- A bounded actual coefficient primitive yields an actual bounded ambient
correction and a new canonical inverse class of improved type.  The old
inverse equation is only required to the retained finite order.  In
particular, no extension of a correction state and no ambient polynomial
lift is assumed as a hypothesis. -/
public theorem bounded_ambient_primitive_improves_type
    (D : ℝ) (hExt : ∀ j, ScalarBoundedHolomorphicExtension I (U j) (V j) D)
    (T : ∀ j k, Matrix ι ι (HolomorphicAlong I (U j ∩ U k)))
    (m : ℕ) (hm : 1 ≤ m)
    (s : LocalSystem (holomorphicRingCover I U T))
    (hs : InIdeal (holomorphicRingCover I U T) s)
    (P : LocalPolynomial (holomorphicRingCover I U T))
    (hP : NonlinearPrefix (holomorphicRingCover I U T) P)
    (x : LocalSystem (holomorphicRingCover I U T))
    (hx : InIdeal (holomorphicRingCover I U T) x)
    (hex : SolvesInverseMod (holomorphicRingCover I U T) (m + 1) P x s)
    (htx : HasType (holomorphicRingCover I U T) m x)
    (R : PrincipalRealization S W (holomorphicRingCover I U T) m)
    (hfaith : FaithfulPrincipalParts S W (holomorphicRingCover I U T) m R)
    (A : PolynomialSectionCharts (ι := ι) I S W U (m + 1))
    (L : LciCoefficientEvaluation I S W U V
      (fun j => (hExt j).ambient_open) (fun j => (hExt j).center_subset) T m s hs R A)
    (b : CechZero S W)
    (hb : IsCechPrimitive S W (R.discrepancyPart x htx) b)
    (B : ℝ) (hB : 0 ≤ B) (hbound : A.Bounded b B) :
    ∃ F : AmbientPolynomialFamily (ι := ι) I V (m + 1),
      F.Bounded (D * Real.sqrt
        ((Fintype.card ι * (Fintype.card ι + (m + 1) - 1).choose (m + 1) : ℕ) : ℝ) * B) ∧
      (∀ j, EqOn (F.polynomial j) (A.coordinates j (b j)) (U j)) ∧
      ∃ y : LocalSystem (holomorphicRingCover I U T),
        InIdeal (holomorphicRingCover I U T) y ∧
        SolvesInverseMod (holomorphicRingCover I U T) (m + 1)
          (appendPolynomial (holomorphicRingCover I U T) P
            (F.toLocalPolynomial (fun j => (hExt j).ambient_open)
              (fun j => (hExt j).center_subset) T)) y s ∧
        HasType (holomorphicRingCover I U T) (m + 1) y ∧
        Agree (holomorphicRingCover I U T) (m + 1) x y := by
  let C := holomorphicRingCover I U T
  have hxs := inverse_mod_first_order C (m + 1) (by omega) P hP x s hx hex
  obtain ⟨F, hFbound, hFEq, hFhom, hFrepr⟩ :=
    exists_bounded_ambient_primitive_lift D hExt T m s hs R A L x hx hxs b B hB hbound
  let Q := F.toLocalPolynomial (fun j => (hExt j).ambient_open)
    (fun j => (hExt j).center_subset) T
  have hQ : DegreeAtLeast C (m + 1) Q := homogeneous_degree_atLeast C _ _ hFhom
  have hPQ := nonlinear_append C P Q hP (m + 1) (by omega) hQ
  obtain ⟨y, hy, hey, _⟩ := exists_original_inverse_mod C (m + 1)
    (appendPolynomial C P Q) hPQ s hs
  have hprimitive := coefficient_primitive_cancels S W C m R hfaith x (Eval C Q x)
    htx (eval_mem_order C (m + 1) Q hQ x hx) b hb hFrepr
  have hrepresent : Agree C (m + 2) (Eval C Q x) (Eval C Q x) := by
    intro j i
    simp
  have hstep := polynomial_step_of_primitive_mod C P Q hP m hm hQ
    x y s (Eval C Q x) hx hy hex hey hprimitive hrepresent
  exact ⟨F, hFbound, hFEq, y, hy, hey, hstep⟩

end Principal

end

end Ueda

end Component_AmbientPrimitiveLift

/- Component: StalkProductPowers.lean -/
section Component_StalkProductPowers

/-!
# Uniform finite generation and products of local ideals

The index set of points may be infinite.  Ideal powers in a product of
rings need not commute with arbitrary products of ideals.  Here every
point ideal has the same finite number of generators, as for a local
complete intersection with a fixed defining tuple.  We prove the needed
power identity with this hypothesis visible.
-/

namespace Ueda

open scoped BigOperators Pointwise

noncomputable section

public theorem ideal_pow_span_products {R ι : Type*} [CommRing R]
    (g : ι → R) (n : ℕ) :
    (Ideal.span (Set.range g)) ^ n =
      Ideal.span (Set.range (fun w : Fin n → ι => ∏ k, g (w k))) := by
  classical
  induction n with
  | zero =>
      simp only [pow_zero, Finset.univ_eq_empty, Finset.prod_empty, Set.range_const]
      simpa only [Ideal.one_eq_top] using (Ideal.span_singleton_one (α := R)).symm
  | succ n ih =>
      rw [pow_succ', ih, Ideal.span_mul_span]
      congr 1
      ext z
      constructor
      · rintro ⟨a, ⟨i, rfl⟩, b, ⟨w, rfl⟩, rfl⟩
        exact ⟨Fin.cons i w, by simp [Fin.prod_univ_succ]⟩
      · rintro ⟨w, rfl⟩
        refine ⟨g (w 0), ⟨w 0, rfl⟩, ∏ k : Fin n, g (w k.succ),
          ⟨fun k => w k.succ, rfl⟩, ?_⟩
        exact (Fin.prod_univ_succ (fun k => g (w k))).symm

/-- The same finite list of generators can be assembled pointwise across
an arbitrary product of rings. -/
public theorem ideal_pi_span_range {P ι : Type*} {R : P → Type*}
    [∀ p, CommRing (R p)] [Fintype ι] (g : ∀ p, ι → R p) :
    Ideal.pi (fun p => Ideal.span (Set.range (g p))) =
      Ideal.span (Set.range (fun i p => g p i)) := by
  classical
  ext f
  rw [Ideal.mem_span_range_iff_exists_fun]
  constructor
  · intro hf
    have hp (p : P) : ∃ c : ι → R p, ∑ i, c i * g p i = f p :=
      Ideal.mem_span_range_iff_exists_fun.mp (hf p)
    choose c hc using hp
    refine ⟨fun i p => c p i, ?_⟩
    funext p
    simpa only [Finset.sum_apply, Pi.mul_apply] using hc p
  · rintro ⟨c, rfl⟩ p
    apply Ideal.mem_span_range_iff_exists_fun.mpr
    exact ⟨fun i => c i p, by simp only [Finset.sum_apply, Pi.mul_apply]⟩

/-- Powers commute with the point product under uniform finite generation.
The statement does not assume finiteness of the center or its point set. -/
public theorem ideal_pi_pow_of_uniform_generators {P ι : Type*} {R : P → Type*}
    [∀ p, CommRing (R p)] [Fintype ι]
    (I : ∀ p, Ideal (R p)) (g : ∀ p, ι → R p)
    (hgen : ∀ p, Ideal.span (Set.range (g p)) = I p) (n : ℕ) :
    (Ideal.pi I) ^ n = Ideal.pi (fun p => I p ^ n) := by
  classical
  have hI : I = fun p => Ideal.span (Set.range (g p)) := by
    funext p
    exact (hgen p).symm
  rw [hI, ideal_pi_span_range, ideal_pow_span_products]
  have hpow : (fun p => Ideal.span (Set.range (g p)) ^ n) =
      fun p => Ideal.span (Set.range (fun w : Fin n → ι => ∏ k, g p (w k))) := by
    funext p
    exact ideal_pow_span_products (g p) n
  rw [hpow, ideal_pi_span_range]
  congr 1
  congr 1
  funext w p
  simp only [Finset.prod_apply]

public theorem mem_ideal_pi_pow_iff {P ι : Type*} {R : P → Type*}
    [∀ p, CommRing (R p)] [Fintype ι]
    (I : ∀ p, Ideal (R p)) (g : ∀ p, ι → R p)
    (hgen : ∀ p, Ideal.span (Set.range (g p)) = I p)
    (n : ℕ) (f : ∀ p, R p) :
    f ∈ (Ideal.pi I) ^ n ↔ ∀ p, f p ∈ I p ^ n := by
  rw [ideal_pi_pow_of_uniform_generators I g hgen]
  exact Ideal.mem_pi _ _

end

end Ueda

end Component_StalkProductPowers

/- Component: HolomorphicSectionCover.lean -/
section Component_HolomorphicSectionCover

/-!
# Fixed ambient section rings with actual point-stalk overlap rings

Chart rings are actual holomorphic sections on the fixed open sets V_j,
represented as holomorphic germs along the OPEN set V_j.  Their ideals
consist of sections vanishing on Z∩V_j.  Overlap rings are products of the
actual ambient holomorphic local rings at points of Z∩V_j∩V_k.  The locally
constant transition matrix at such a point is a literal constant germ.
No extension of T_jk over the whole V_j∩V_k is required.

The center ideal in each point local ring is the kernel of restriction to
the center's neighborhood filter.  It is not the ambient maximal ideal.
Uniform finite generation by the local r-tuple identifies powers of the
product ideal with pointwise powers, by proved algebra.

An arbitrary product-stalk family need not be holomorphic in its point
parameter.  Accordingly this module supplies no map from arbitrary such
families to holomorphic sections.  The principal realization interface is
restricted to actual discrepancies of the fixed holomorphic chart sections.
Cartan/lci data are still needed for that geometric realization.
-/

open scoped Topology Manifold ContDiff BigOperators
open Filter Set

namespace Ueda

universe u v

noncomputable section

variable {X : Type u} [TopologicalSpace X]
  {E H : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace H] (I : ModelWithCorners ℂ E H) [ChartedSpace H X]

/-- Complex constants as genuine holomorphic germs. -/
@[expose] public def holomorphicConstant (S : Set X) : ℂ →+* HolomorphicAlong I S where
  toFun c := HolomorphicAlong.ofFun I (fun _ => c)
    (.of_forall (fun _ => contMDiffAt_const))
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

public theorem holomorphicValue_representative {S : Set X}
    (f : HolomorphicAlong I S) (g : X → ℂ)
    (hg : (g : Germ (𝓝ˢ S) ℂ) = f.val) (x : X) (hx : x ∈ S) :
    holomorphicValue I x hx f = g x := by
  change Germ.value (restrictFunctionGerm (nhds_le_nhdsSet hx) f.val) = g x
  rw [← hg]
  rfl

/-- For an open set V these germ rings are genuinely section rings:
agreement at every point of V implies equality. -/
public theorem holomorphic_open_section_ext (V : Set X) (hV : IsOpen V)
    (f g : HolomorphicAlong I V)
    (h : ∀ x (hx : x ∈ V), holomorphicValue I x hx f = holomorphicValue I x hx g) :
    f = g := by
  obtain ⟨f₀, hf, _⟩ := f.property
  obtain ⟨g₀, hg, _⟩ := g.property
  apply Subtype.ext
  rw [← hf, ← hg]
  apply Germ.coe_eq.mpr
  have hneigh : V ∈ 𝓝ˢ V :=
    mem_nhdsSet_iff_forall.mpr (fun x hx => hV.mem_nhds hx)
  filter_upwards [hneigh] with x hx
  rw [← holomorphicValue_representative I f f₀ hf x hx,
    ← holomorphicValue_representative I g g₀ hg x hx]
  exact h x hx

/-- The actual local defining ideal of the reduced subset at a point is
the kernel of restriction to that subset near the point. -/
@[expose] public def centerStalkIdeal (Z : Set X) (x : X) :
    Ideal (HolomorphicAlong I ({x} : Set X)) :=
  RingHom.ker ((restrictFunctionGerm (show 𝓝[Z] x ≤ 𝓝ˢ ({x} : Set X) by
      simpa only [nhdsSet_singleton] using nhdsWithin_le_nhds)).comp
    (holomorphicAlongSubring I ({x} : Set X)).subtype)

public theorem mem_centerStalkIdeal_representative (Z : Set X) (x : X)
    (f : HolomorphicAlong I ({x} : Set X)) (g : X → ℂ)
    (hg : (g : Germ (𝓝ˢ ({x} : Set X)) ℂ) = f.val) :
    f ∈ centerStalkIdeal I Z x ↔ ∀ᶠ y in 𝓝[Z] x, g y = 0 := by
  change restrictFunctionGerm (show 𝓝[Z] x ≤ 𝓝ˢ ({x} : Set X) by
    simpa only [nhdsSet_singleton] using nhdsWithin_le_nhds) f.val = 0 ↔ _
  rw [← hg, restrictFunctionGerm_ofFun]
  exact Germ.coe_eq

/-- This is the proper center ideal, and only its inclusion in the
ambient maximal ideal is used by final Krull separation. -/
public theorem centerStalkIdeal_le_maximal (Z : Set X) (x : X) (hx : x ∈ Z) :
    centerStalkIdeal I Z x ≤ holomorphicVanishingIdeal I ({x} : Set X) := by
  intro f hf
  obtain ⟨g, hg, _⟩ := f.property
  have hg0 := ((mem_centerStalkIdeal_representative I Z x f g hg).mp hf).self_of_nhdsWithin hx
  rw [mem_holomorphicVanishingIdeal]
  intro y hy
  have hyx : y = x := mem_singleton_iff.mp hy
  subst y
  rw [holomorphicValue_representative I f g hg x (mem_singleton x)]
  exact hg0

/-- The ideal of fixed ambient sections vanishing on the actual center. -/
@[expose] public def sectionCenterIdeal (Z V : Set X) : Ideal (HolomorphicAlong I V) :=
  (holomorphicVanishingIdeal I (Z ∩ V)).comap
    (holomorphicRestriction I (show Z ∩ V ⊆ V from inter_subset_right))

public theorem mem_sectionCenterIdeal (Z V : Set X) (f : HolomorphicAlong I V) :
    f ∈ sectionCenterIdeal I Z V ↔
      ∀ x, ∀ hx : x ∈ Z ∩ V, holomorphicValue I x hx.2 f = 0 := by
  change holomorphicRestriction I inter_subset_right f ∈
    holomorphicVanishingIdeal I (Z ∩ V) ↔ _
  rw [mem_holomorphicVanishingIdeal]
  simp only [holomorphicValue_restrict]

/-- Restriction of an actual fixed section to a point of its domain. -/
@[expose] public def sectionPointRestriction (V : Set X) (x : X) (hx : x ∈ V) :
    HolomorphicAlong I V →+* HolomorphicAlong I ({x} : Set X) :=
  holomorphicRestriction I (singleton_subset_iff.mpr hx)

public theorem sectionPointRestriction_mem_center
    (Z V : Set X) (hV : IsOpen V) (x : X) (hx : x ∈ Z ∩ V)
    (f : HolomorphicAlong I V) (hf : f ∈ sectionCenterIdeal I Z V) :
    sectionPointRestriction I V x hx.2 f ∈ centerStalkIdeal I Z x := by
  obtain ⟨g, hg, _⟩ := f.property
  have hrep : (g : Germ (𝓝ˢ ({x} : Set X)) ℂ) =
      (sectionPointRestriction I V x hx.2 f).val := by
    change _ = restrictFunctionGerm _ f.val
    rw [← hg, restrictFunctionGerm_ofFun]
  rw [mem_centerStalkIdeal_representative I Z x _ g hrep]
  have hvalue := (mem_sectionCenterIdeal I Z V f).mp hf
  have hneigh : V ∈ 𝓝[Z] x := nhdsWithin_le_nhds (hV.mem_nhds hx.2)
  filter_upwards [hneigh, self_mem_nhdsWithin] with y hyV hyZ
  rw [← holomorphicValue_representative I f g hg y hyV]
  exact hvalue y ⟨hyZ, hyV⟩

/-- A genuine ring homomorphism to a family of actual point local rings. -/
@[expose] public def sectionsToPointStalks {P : Type u} (V : Set X)
    (p : P → X) (hp : ∀ a, p a ∈ V) :
    HolomorphicAlong I V →+* (∀ a, HolomorphicAlong I ({p a} : Set X)) where
  toFun f a := sectionPointRestriction I V (p a) (hp a) f
  map_one' := funext (fun a => map_one (sectionPointRestriction I V (p a) (hp a)))
  map_zero' := funext (fun a => map_zero (sectionPointRestriction I V (p a) (hp a)))
  map_add' f g := funext (fun a => map_add (sectionPointRestriction I V (p a) (hp a)) f g)
  map_mul' f g := funext (fun a => map_mul (sectionPointRestriction I V (p a) (hp a)) f g)

variable {J ι : Type u} [Fintype ι]

public abbrev StalkOverlapPoints (Z : Set X) (V : J → Set X) (j k : J) :=
  ↥(Z ∩ (V j ∩ V k))

/-- The concrete fixed-domain model.  Its transition values need only be
given on the center, and become constant germs at the corresponding point.
The separate geometric model asserts their locally constant unitary law. -/
@[expose] public def fixedSectionStalkCover
    (Z : Set X) (V : J → Set X) (hV : ∀ j, IsOpen (V j))
    (T : ∀ j k, StalkOverlapPoints Z V j k → Matrix ι ι ℂ) : RingCover J ι where
  Ring j := HolomorphicAlong I (V j)
  ring _ := inferInstance
  Overlap j k := ∀ p : StalkOverlapPoints Z V j k,
    HolomorphicAlong I ({(p : X)} : Set X)
  overlapRing _ _ := inferInstance
  left j k := sectionsToPointStalks I (V j) Subtype.val (fun p => p.property.2.1)
  right j k := sectionsToPointStalks I (V k) Subtype.val (fun p => p.property.2.2)
  ideal j := sectionCenterIdeal I Z (V j)
  overlapIdeal j k := Ideal.pi (fun p : StalkOverlapPoints Z V j k =>
    centerStalkIdeal I Z (p : X))
  left_mem j k f hf p := sectionPointRestriction_mem_center I Z (V j) (hV j)
    (p : X) ⟨p.property.1, p.property.2.1⟩ f hf
  right_mem j k f hf p := sectionPointRestriction_mem_center I Z (V k) (hV k)
    (p : X) ⟨p.property.1, p.property.2.2⟩ f hf
  transition j k i l p := holomorphicConstant I ({(p : X)} : Set X) (T j k p i l)

/-- A fixed local defining tuple is uniformly finite in the point index,
so the product-stalk overlap order is exactly pointwise center-ideal order. -/
public theorem fixedSectionStalkCover_power_iff
    (Z : Set X) (V : J → Set X) (hV : ∀ j, IsOpen (V j))
    (T : ∀ j k, StalkOverlapPoints Z V j k → Matrix ι ι ℂ)
    (s : LocalSystem (fixedSectionStalkCover I Z V hV T))
    (j k : J)
    (hgen : ∀ p : StalkOverlapPoints Z V j k,
      Ideal.span (Set.range (fun i => sectionPointRestriction I (V j) (p : X)
        p.property.2.1 (s j i))) = centerStalkIdeal I Z (p : X))
    (q : ℕ) (f : (fixedSectionStalkCover I Z V hV T).Overlap j k) :
    f ∈ (fixedSectionStalkCover I Z V hV T).overlapIdeal j k ^ q ↔
      ∀ p : StalkOverlapPoints Z V j k, f p ∈ centerStalkIdeal I Z (p : X) ^ q :=
  mem_ideal_pi_pow_iff (fun p : StalkOverlapPoints Z V j k => centerStalkIdeal I Z (p : X))
    (fun p i => sectionPointRestriction I (V j) (p : X) p.property.2.1 (s j i)) hgen q f

/-- All finite Ueda orders in this actual overlap model force equality of
the actual point germs.  Only ordinary Noetherianity of ambient holomorphic
local rings is external to this Krull argument. -/
public theorem fixedSectionStalkCover_discrepancy_zero_of_all_types
    (Z : Set X) (V : J → Set X) (hV : ∀ j, IsOpen (V j))
    (T : ∀ j k, StalkOverlapPoints Z V j k → Matrix ι ι ℂ)
    (x : LocalSystem (fixedSectionStalkCover I Z V hV T))
    (hnoeth : ∀ p ∈ Z, IsNoetherianRing (HolomorphicAlong I ({p} : Set X)))
    (ht : ∀ m, 1 ≤ m → HasType (fixedSectionStalkCover I Z V hV T) m x) :
    ∀ j k i, Discrepancy (fixedSectionStalkCover I Z V hV T) x j k i = 0 := by
  intro j k i
  funext p
  letI := hnoeth (p : X) p.property.1
  apply holomorphicAlong_point_eq_of_all_orders I (p : X)
  intro q
  have heval : ∀ f, f ∈ (fixedSectionStalkCover I Z V hV T).overlapIdeal j k →
      (Pi.evalRingHom (fun p : StalkOverlapPoints Z V j k =>
        HolomorphicAlong I ({(p : X)} : Set X)) p) f ∈
          holomorphicVanishingIdeal I ({(p : X)} : Set X) := by
    intro f hf
    exact centerStalkIdeal_le_maximal I Z (p : X) p.property.1 (hf p)
  have hpow := map_mem_ideal_pow
    (Pi.evalRingHom (fun p : StalkOverlapPoints Z V j k =>
      HolomorphicAlong I ({(p : X)} : Set X)) p)
    ((fixedSectionStalkCover I Z V hV T).overlapIdeal j k)
    (holomorphicVanishingIdeal I ({(p : X)} : Set X)) heval (q + 2)
    (ht (q + 1) (by omega) j k i)
  change Discrepancy (fixedSectionStalkCover I Z V hV T) x j k i p ∈
    holomorphicVanishingIdeal I ({(p : X)} : Set X) ^ (q + 2) at hpow
  change Discrepancy (fixedSectionStalkCover I Z V hV T) x j k i p - 0 ∈
    holomorphicVanishingIdeal I ({(p : X)} : Set X) ^ q
  simpa only [sub_zero] using
    Ideal.pow_le_pow_right (I := holomorphicVanishingIdeal I ({(p : X)} : Set X))
      (by omega : q ≤ q + 2) hpow

end

end Ueda

end Component_HolomorphicSectionCover

/- Component: RegularCoefficientExtension.lean -/
section Component_RegularCoefficientExtension

/-!
# Canonical regular-chart extension and mixed ambient coefficient lifts

On a regular product chart, the coefficient function is extended by the
actual holomorphic retraction to the zero section.  This fixes its values
on every transverse fiber and preserves its bound.  On singular charts,
scalar Condition III supplies bounded holomorphic extensions.  The two
choices are combined without changing the coefficient section being lifted.

The holomorphic retraction is explicit input provided by Condition II's
product coordinates; it is not postulated on singular charts.  A general
scalar extension does not imply the fiberwise constancy proved here.
-/

open scoped Topology Manifold ContDiff BigOperators
open Filter Set TopologicalSpace

namespace Ueda

universe u v w

noncomputable section

variable {X : Type u} [TopologicalSpace X]
  {E H : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace H] (I : ModelWithCorners ℂ E H) [ChartedSpace H X]
  {J ι : Type u} [Fintype ι] [DecidableEq ι]

/-- The actual zero-section projection in a regular product chart. -/
public structure HolomorphicRetraction (S V : Set X) where
  ambient_open : IsOpen V
  center_subset : S ⊆ V
  toFun : X → X
  mapsTo_center : MapsTo toFun V S
  fixes_center : EqOn toFun id S
  holomorphic : ContMDiffOn I I ∞ toFun V

variable {I}

/-- Pullback along the regular projection is holomorphic even if the
coefficient is specified only by local ambient representatives on the
center.  The proof glues no new choices: the function is literally a∘ρ. -/
public theorem HolomorphicRetraction.pullback_locally_holomorphic
    {S V : Set X} (r : HolomorphicRetraction I S V) (a : X → ℂ)
    (ha : LocallyHolomorphicOnSubset I S a) :
    ContMDiffOn I 𝓘(ℂ) ∞ (a ∘ r.toFun) V := by
  intro x hx
  obtain ⟨W, hW, hrx, f, hf, he⟩ := ha (r.toFun x) (r.mapsTo_center hx)
  have hcomp := (hf.contMDiffAt (hW.mem_nhds hrx)).comp_contMDiffWithinAt x
    (r.holomorphic x hx)
  apply hcomp.congr_of_eventuallyEq_of_mem _ hx
  have hnear : ∀ᶠ y in 𝓝[V] x, r.toFun y ∈ W :=
    (r.holomorphic x hx).continuousWithinAt (hW.mem_nhds hrx)
  filter_upwards [hnear, self_mem_nhdsWithin] with y hyW hyV
  exact (he ⟨r.mapsTo_center hyV, hyW⟩).symm

/-- The harmless homogeneous projection only specifies values outside the
ambient chart where the original coefficient family has no meaning.  On V
this is exactly P∘ρ, proved below. -/
@[expose] public def regularPolynomialExtension {S V : Set X}
    (r : HolomorphicRetraction I S V) (q : ℕ)
    (P : X → ι → MvPolynomial ι ℂ) : X → ι → MvPolynomial ι ℂ :=
  fun x => weightedPolynomial q (weightedCoefficientL2 q (P (r.toFun x)))

public theorem regularPolynomialExtension_homogeneous {S V : Set X}
    (r : HolomorphicRetraction I S V) (q : ℕ)
    (P : X → ι → MvPolynomial ι ℂ) (x : X) :
    VectorHomogeneous q (regularPolynomialExtension r q P x) :=
  weightedPolynomial_homogeneous q _

public theorem regularPolynomialExtension_eq {S V : Set X}
    (r : HolomorphicRetraction I S V) (q : ℕ)
    (P : X → ι → MvPolynomial ι ℂ)
    (hP : ∀ x ∈ S, VectorHomogeneous q (P x)) (x : X) (hx : x ∈ V) :
    regularPolynomialExtension r q P x = P (r.toFun x) :=
  weightedPolynomial_weightedCoefficientL2 q _ (hP _ (r.mapsTo_center hx))

/-- Base-only dependence is an equality on fibers of the actual
projection, not a numerical property of a chosen extension. -/
public theorem regularPolynomialExtension_constant_on_fiber {S V : Set X}
    (r : HolomorphicRetraction I S V) (q : ℕ)
    (P : X → ι → MvPolynomial ι ℂ) (x y : X) (hxy : r.toFun x = r.toFun y) :
    regularPolynomialExtension r q P x = regularPolynomialExtension r q P y := by
  simp only [regularPolynomialExtension, hxy]

public theorem regularPolynomialExtension_holomorphic {S V : Set X}
    (r : HolomorphicRetraction I S V) (q : ℕ)
    (P : X → ι → MvPolynomial ι ℂ)
    (hP : ∀ x ∈ S, VectorHomogeneous q (P x))
    (ha : ∀ i d, LocallyHolomorphicOnSubset I S (fun x => (P x i).coeff d))
    (i : ι) (d : ι →₀ ℕ) :
    ContMDiffOn I 𝓘(ℂ) ∞
      (fun x => (regularPolynomialExtension r q P x i).coeff d) V := by
  apply (r.pullback_locally_holomorphic _ (ha i d)).congr
  intro x hx
  exact congrArg (fun Q : ι → MvPolynomial ι ℂ => (Q i).coeff d)
    (regularPolynomialExtension_eq r q P hP x hx)

public theorem regularPolynomialExtension_restrict {S V : Set X}
    (r : HolomorphicRetraction I S V) (q : ℕ)
    (P : X → ι → MvPolynomial ι ℂ)
    (hP : ∀ x ∈ S, VectorHomogeneous q (P x)) :
    EqOn (regularPolynomialExtension r q P) P S := by
  intro x hx
  rw [regularPolynomialExtension_eq r q P hP x (r.center_subset hx), r.fixes_center hx]
  rfl

/-- Canonical regular extension preserves the Fischer bound exactly;
there is no square-root dimension loss on these charts. -/
public theorem regularPolynomialExtension_bound {S V : Set X}
    (r : HolomorphicRetraction I S V) (q : ℕ)
    (P : X → ι → MvPolynomial ι ℂ)
    (hP : ∀ x ∈ S, VectorHomogeneous q (P x))
    (A : ℝ) (hbound : ∀ x ∈ S, fischerNorm q (P x) ≤ A) :
    ∀ x ∈ V, fischerNorm q (regularPolynomialExtension r q P x) ≤ A := by
  intro x hx
  rw [regularPolynomialExtension_eq r q P hP x hx]
  exact hbound _ (r.mapsTo_center hx)

variable (I)

omit [DecidableEq ι] in
/-- The exact finite coefficient dimension is nonzero whenever the
normal rank is positive. -/
public theorem one_le_fischer_extension_dimension [Nonempty ι] (q : ℕ) :
    (1 : ℝ) ≤ Real.sqrt
      ((Fintype.card ι * (Fintype.card ι + q - 1).choose q : ℕ) : ℝ) := by
  have hr : 0 < Fintype.card ι := Fintype.card_pos
  have hc : 0 < (Fintype.card ι + q - 1).choose q := Nat.choose_pos (by omega)
  have hdim : (1 : ℝ) ≤
      ((Fintype.card ι * (Fintype.card ι + q - 1).choose q : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hr hc
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hdim

/-- Mixed ambient construction: regular charts use their canonical
projection; singular charts use scalar Condition III.  All choices lift
the original coefficient family, with its exact regular restriction and
one common safe bound in the Fischer monomial dimension. -/
public theorem exists_mixed_ambient_polynomial_family [Nonempty ι]
    (U V : J → Set X) (regular : J → Prop) [DecidablePred regular]
    (r : ∀ j, regular j → HolomorphicRetraction I (U j) (V j))
    (D : ℝ) (hD : 1 ≤ D)
    (hExt : ∀ j, ¬regular j → ScalarBoundedHolomorphicExtension I (U j) (V j) D)
    (q : ℕ) (P : J → X → ι → MvPolynomial ι ℂ)
    (hP : ∀ j x, x ∈ U j → VectorHomogeneous q (P j x))
    (hhol : ∀ j i d, LocallyHolomorphicOnSubset I (U j)
      (fun x => (P j x i).coeff d))
    (A : ℝ) (hA : 0 ≤ A)
    (hbound : ∀ j x, x ∈ U j → fischerNorm q (P j x) ≤ A) :
    ∃ F : AmbientPolynomialFamily (ι := ι) I V q,
      (∀ j, EqOn (F.polynomial j) (P j) (U j)) ∧
      F.Bounded (D * Real.sqrt
        ((Fintype.card ι * (Fintype.card ι + q - 1).choose q : ℕ) : ℝ) * A) ∧
      (∀ j (hj : regular j) x, x ∈ V j → F.polynomial j x = P j ((r j hj).toFun x)) ∧
      (∀ j (_hj : regular j) x, x ∈ V j → fischerNorm q (F.polynomial j x) ≤ A) := by
  let C : ℝ := D * Real.sqrt
    ((Fintype.card ι * (Fintype.card ι + q - 1).choose q : ℕ) : ℝ)
  have hC : 1 ≤ C := by
    simpa only [one_mul] using
      mul_le_mul hD (one_le_fischer_extension_dimension (ι := ι) q)
        (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ D)
  have hex (j : J) : ∃ f : X → ι → MvPolynomial ι ℂ,
      (∀ x, VectorHomogeneous q (f x)) ∧
      (∀ i d, ContMDiffOn I 𝓘(ℂ) ∞ (fun x => (f x i).coeff d) (V j)) ∧
      EqOn f (P j) (U j) ∧
      (∀ x ∈ V j, fischerNorm q (f x) ≤ C * A) ∧
      (∀ hj : regular j, ∀ x ∈ V j, f x = P j ((r j hj).toFun x)) ∧
      (∀ hj : regular j, ∀ x ∈ V j, fischerNorm q (f x) ≤ A) := by
    by_cases hj : regular j
    · refine ⟨regularPolynomialExtension (r j hj) q (P j),
        regularPolynomialExtension_homogeneous _ _ _,
        regularPolynomialExtension_holomorphic _ _ _ (hP j) (hhol j),
        regularPolynomialExtension_restrict _ _ _ (hP j), ?_, ?_, ?_⟩
      · intro x hx
        exact (regularPolynomialExtension_bound _ _ _ (hP j) A (hbound j) x hx).trans
          (le_mul_of_one_le_left hA hC)
      · intro hj' x hx
        exact regularPolynomialExtension_eq _ _ _ (hP j) x hx
      · intro hj' x hx
        exact regularPolynomialExtension_bound _ _ _ (hP j) A (hbound j) x hx
    · obtain ⟨f, hf, hfh, hfe, hfb⟩ := exists_fischer_polynomial_extension I (hExt j hj)
        q (P j) (hP j) (hhol j) A hA (hbound j)
      exact ⟨f, hf, hfh, hfe, hfb, fun hj' => (hj hj').elim, fun hj' => (hj hj').elim⟩
  choose f hf hfh hfe hfb hfr hfrb using hex
  exact ⟨⟨f, hf, hfh⟩, hfe, hfb, hfr, hfrb⟩

section Principal

variable {Y : Type u} [TopologicalSpace Y]
  {S : SectionSheaf.{u, w} Y} {W : J → Opens Y} {U V : J → Set X}

/-- The mixed construction lifts the very same bounded coefficient
primitive.  The regular branches additionally remain constant on the
transverse fibers needed by the Taylor-discrepancy calculation. -/
public theorem exists_mixed_ambient_primitive_lift [Nonempty ι]
    (hV : ∀ j, IsOpen (V j)) (hUV : ∀ j, U j ⊆ V j)
    (regular : J → Prop) [DecidablePred regular]
    (r : ∀ j, regular j → HolomorphicRetraction I (U j) (V j))
    (D : ℝ) (hD : 1 ≤ D)
    (hExt : ∀ j, ¬regular j → ScalarBoundedHolomorphicExtension I (U j) (V j) D)
    (T : ∀ j k, Matrix ι ι (HolomorphicAlong I (U j ∩ U k)))
    (m : ℕ) (s : LocalSystem (holomorphicRingCover I U T))
    (hs : InIdeal (holomorphicRingCover I U T) s)
    (R : PrincipalRealization S W (holomorphicRingCover I U T) m)
    (A : PolynomialSectionCharts (ι := ι) I S W U (m + 1))
    (L : LciCoefficientEvaluation I S W U V hV hUV T m s hs R A)
    (x : LocalSystem (holomorphicRingCover I U T))
    (hx : InIdeal (holomorphicRingCover I U T) x)
    (hxs : Agree (holomorphicRingCover I U T) 2 x s)
    (b : CechZero S W) (B : ℝ) (hB : 0 ≤ B) (hb : A.Bounded b B) :
    ∃ F : AmbientPolynomialFamily (ι := ι) I V (m + 1),
      F.Bounded (D * Real.sqrt
        ((Fintype.card ι * (Fintype.card ι + (m + 1) - 1).choose (m + 1) : ℕ) : ℝ) * B) ∧
      (∀ j, EqOn (F.polynomial j) (A.coordinates j (b j)) (U j)) ∧
      (∀ j (hj : regular j) p, p ∈ V j →
        F.polynomial j p = A.coordinates j (b j) ((r j hj).toFun p)) ∧
      (∀ j (_hj : regular j) p, p ∈ V j → fischerNorm (m + 1) (F.polynomial j p) ≤ B) ∧
      ∃ hF : HomogeneousDegree (holomorphicRingCover I U T) (m + 1)
          (F.toLocalPolynomial hV hUV T),
        R.localPart (Eval (holomorphicRingCover I U T) (F.toLocalPolynomial hV hUV T) x)
          (eval_mem_order _ _ _ (homogeneous_degree_atLeast _ _ _ hF) x hx) = b := by
  obtain ⟨F, hEq, hbound, hreg, hregBound⟩ := exists_mixed_ambient_polynomial_family I
    U V regular r D hD hExt (m + 1) (fun j => A.coordinates j (b j))
    (fun j => A.homogeneous j (b j)) (fun j => A.holomorphic j (b j)) B hB hb
  refine ⟨F, hbound, hEq, hreg, hregBound, F.toLocalPolynomial_homogeneous _ _ T, ?_⟩
  funext j
  apply A.injective j
  intro p hp
  exact (L.evaluate_at_inverse F x hx hxs j p hp).trans (hEq j hp)

end Principal

end

end Ueda

end Component_RegularCoefficientExtension

/- Component: SectionCoefficientLift.lean -/
section Component_SectionCoefficientLift

/-!
# Actual bounded coefficient lifts in the fixed-section/stalk model

The same ambient polynomial produced by the regular/singular extension
is encoded in O(V_j), not in a ring of sections on an unspecified shrinking
neighborhood.  This is the concrete coefficient carrier for the bounded
prefix induction.  The local evaluation law below is only the standard
lci associated-graded identification in the original first-order frame.
-/

open scoped Topology Manifold ContDiff
open Filter Set TopologicalSpace

namespace Ueda

universe u v w

noncomputable section

variable {X : Type u} [TopologicalSpace X]
  {E H : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace H] (I : ModelWithCorners ℂ E H) [ChartedSpace H X]
  {J ι : Type u} [Fintype ι] [DecidableEq ι]

variable {I}

/-- Word encoding of the actual ambient coefficient functions in their
fixed O(V_j) chart rings.  It retains the original functions as a separate
carrier; no choice of a germ representative is made. -/
@[expose] public def AmbientPolynomialFamily.toSectionPolynomial
    {V : J → Set X} {q : ℕ} (F : AmbientPolynomialFamily (ι := ι) I V q)
    (Z : Set X) (hV : ∀ j, IsOpen (V j))
    (T : ∀ j k, StalkOverlapPoints Z V j k → Matrix ι ι ℂ) :
    LocalPolynomial (fixedSectionStalkCover I Z V hV T) := fun j i =>
  Theorem38.polynomialWords (homogeneousGermPolynomial I q
    (fun x => F.polynomial j x i)
    (fun d => contMDiffOn_near_subset I (hV j) (Subset.refl (V j)) _ (F.holomorphic j i d)))

public theorem AmbientPolynomialFamily.toSectionPolynomial_homogeneous
    {V : J → Set X} {q : ℕ} (F : AmbientPolynomialFamily (ι := ι) I V q)
    (Z : Set X) (hV : ∀ j, IsOpen (V j))
    (T : ∀ j k, StalkOverlapPoints Z V j k → Matrix ι ι ℂ) :
    HomogeneousDegree (fixedSectionStalkCover I Z V hV T) q
      (F.toSectionPolynomial Z hV T) := by
  intro j i t ht
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
  rw [Theorem38.exponentWord_length]
  exact homogeneousGermPolynomial_degree I q (fun x => F.polynomial j x i)
    (fun d => contMDiffOn_near_subset I (hV j) (Subset.refl (V j)) _ (F.holomorphic j i d))
    d (Finset.mem_toList.mp hd)

section Principal

variable {Y : Type u} [TopologicalSpace Y]
  (S : SectionSheaf.{u, w} Y) (W : J → Opens Y)
  (Z : Set X) (V : J → Set X) (hV : ∀ j, IsOpen (V j))
  (T : ∀ j k, StalkOverlapPoints Z V j k → Matrix ι ι ℂ)

variable (I)

/-- Universal local principal evaluation for the fixed section ring.
The congruence and monomial identity are the usual quotient/lci laws.
No extension, obstruction vanishing, or improved system is a field. -/
public structure SectionLciCoefficientEvaluation
    (m : ℕ) (s : LocalSystem (fixedSectionStalkCover I Z V hV T))
    (hs : InIdeal (fixedSectionStalkCover I Z V hV T) s)
    (R : PrincipalRealization S W (fixedSectionStalkCover I Z V hV T) m)
    (A : PolynomialSectionCharts (ι := ι) I S W (fun j => Z ∩ V j) (m + 1)) : Prop where
  local_congr : ∀ a b ha hb,
    Agree (fixedSectionStalkCover I Z V hV T) (m + 2) a b →
      R.localPart a ha = R.localPart b hb
  evaluate : ∀ F : AmbientPolynomialFamily (ι := ι) I V (m + 1),
    ∀ j x, x ∈ Z ∩ V j →
      A.coordinates j
        ((R.localPart
          (Eval (fixedSectionStalkCover I Z V hV T) (F.toSectionPolynomial Z hV T) s)
          (eval_mem_order _ _ _
            (homogeneous_degree_atLeast _ _ _
              (F.toSectionPolynomial_homogeneous Z hV T)) s hs)) j) x = F.polynomial j x

variable {I S W Z V hV T}

public theorem SectionLciCoefficientEvaluation.evaluate_at_inverse
    {m : ℕ} {s : LocalSystem (fixedSectionStalkCover I Z V hV T)}
    {hs : InIdeal (fixedSectionStalkCover I Z V hV T) s}
    {R : PrincipalRealization S W (fixedSectionStalkCover I Z V hV T) m}
    {A : PolynomialSectionCharts (ι := ι) I S W (fun j => Z ∩ V j) (m + 1)}
    (L : SectionLciCoefficientEvaluation I S W Z V hV T m s hs R A)
    (F : AmbientPolynomialFamily (ι := ι) I V (m + 1))
    (x : LocalSystem (fixedSectionStalkCover I Z V hV T))
    (hx : InIdeal (fixedSectionStalkCover I Z V hV T) x)
    (hxs : Agree (fixedSectionStalkCover I Z V hV T) 2 x s) :
    ∀ j p, p ∈ Z ∩ V j →
      A.coordinates j
        ((R.localPart (Eval (fixedSectionStalkCover I Z V hV T) (F.toSectionPolynomial Z hV T) x)
          (eval_mem_order _ _ _ (homogeneous_degree_atLeast _ _ _
            (F.toSectionPolynomial_homogeneous Z hV T)) x hx)) j) p = F.polynomial j p := by
  let C := fixedSectionStalkCover I Z V hV T
  let P := F.toSectionPolynomial Z hV T
  have hP : DegreeAtLeast C (m + 1) P :=
    homogeneous_degree_atLeast _ _ _ (F.toSectionPolynomial_homogeneous Z hV T)
  have hchange : Agree C (m + 2) (Eval C P s) (Eval C P x) :=
    homogeneous_lift_at_inverse C (m + 1) P hP s x (Eval C P s)
      hs hx hxs (by intro j i; simp)
  have he := L.local_congr (Eval C P x) (Eval C P s)
    (eval_mem_order C (m + 1) P hP x hx) (eval_mem_order C (m + 1) P hP s hs)
    (agree_symm C hchange)
  intro j p hp
  rw [he]
  exact L.evaluate F j p hp

/-- A concrete fixed-domain lift of the same bounded coefficient section.
The regular choice is literally pullback along its product projection;
the singular choice is constructed from scalar Condition III. -/
public theorem exists_mixed_section_primitive_lift [Nonempty ι]
    (regular : J → Prop) [DecidablePred regular]
    (r : ∀ j, regular j → HolomorphicRetraction I (Z ∩ V j) (V j))
    (D : ℝ) (hD : 1 ≤ D)
    (hExt : ∀ j, ¬regular j → ScalarBoundedHolomorphicExtension I (Z ∩ V j) (V j) D)
    (m : ℕ) (s : LocalSystem (fixedSectionStalkCover I Z V hV T))
    (hs : InIdeal (fixedSectionStalkCover I Z V hV T) s)
    (R : PrincipalRealization S W (fixedSectionStalkCover I Z V hV T) m)
    (A : PolynomialSectionCharts (ι := ι) I S W (fun j => Z ∩ V j) (m + 1))
    (L : SectionLciCoefficientEvaluation I S W Z V hV T m s hs R A)
    (x : LocalSystem (fixedSectionStalkCover I Z V hV T))
    (hx : InIdeal (fixedSectionStalkCover I Z V hV T) x)
    (hxs : Agree (fixedSectionStalkCover I Z V hV T) 2 x s)
    (b : CechZero S W) (B : ℝ) (hB : 0 ≤ B) (hb : A.Bounded b B) :
    ∃ F : AmbientPolynomialFamily (ι := ι) I V (m + 1),
      F.Bounded (D * Real.sqrt
        ((Fintype.card ι * (Fintype.card ι + (m + 1) - 1).choose (m + 1) : ℕ) : ℝ) * B) ∧
      (∀ j, EqOn (F.polynomial j) (A.coordinates j (b j)) (Z ∩ V j)) ∧
      (∀ j (hj : regular j) p, p ∈ V j →
        F.polynomial j p = A.coordinates j (b j) ((r j hj).toFun p)) ∧
      (∀ j (_hj : regular j) p, p ∈ V j → fischerNorm (m + 1) (F.polynomial j p) ≤ B) ∧
      ∃ hF : HomogeneousDegree (fixedSectionStalkCover I Z V hV T) (m + 1)
          (F.toSectionPolynomial Z hV T),
        R.localPart (Eval (fixedSectionStalkCover I Z V hV T) (F.toSectionPolynomial Z hV T) x)
          (eval_mem_order _ _ _ (homogeneous_degree_atLeast _ _ _ hF) x hx) = b := by
  obtain ⟨F, hEq, hbound, hreg, hregBound⟩ := exists_mixed_ambient_polynomial_family I
    (fun j => Z ∩ V j) V regular r D hD hExt (m + 1) (fun j => A.coordinates j (b j))
    (fun j => A.homogeneous j (b j)) (fun j => A.holomorphic j (b j)) B hB hb
  refine ⟨F, hbound, hEq, hreg, hregBound, F.toSectionPolynomial_homogeneous _ _ T, ?_⟩
  funext j
  apply A.injective j
  intro p hp
  exact (L.evaluate_at_inverse F x hx hxs j p hp).trans (hEq j hp)

end Principal

end

end Ueda

end Component_SectionCoefficientLift

/- Component: InfiniteTypeOnCover.lean -/
section Component_InfiniteTypeOnCover

/-!
# Arbitrary higher-type witnesses on a fixed ring cover

This auxiliary definition asserts existence of independent systems of
every finite type with the same first-order frame.  It does not assert
that any chosen prefix extends, and does not require a coherent family of
witnesses.  Obstruction vanishing for every chosen current system is a
consequence of the proved well-definedness theorem.

The manuscript permits witnesses on refinements and smaller neighborhoods.
`InfiniteTypeOnCover` is explicitly the fixed-cover version, not a replacement
for that geometric definition.  A refined witness can instead be used via
`ueda_vanishing_from_refined_higher_type`; no fixed-cover representative of
such a witness is postulated here.
-/

namespace Ueda

universe u v w z

variable {J : Type u} {ι : Type v} [Fintype ι]

/-- Independent finite-type witnesses with one first-order frame on the
given cover.  No assertion about a prescribed higher-order prefix occurs. -/
@[expose] public def InfiniteTypeOnCover (C : RingCover.{u, v, w} J ι)
    (s : LocalSystem C) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ w : LocalSystem C,
    InIdeal C w ∧ Agree C 2 w s ∧ HasType C m w

/-- The current class vanishes for every type-m system in the fixed first
frame, even when its higher-order coefficients differ from all the chosen
infinite-type witnesses. -/
public theorem obstruction_vanishes_of_infiniteTypeOnCover
    (C : RingCover.{u, v, w} J ι) (s : LocalSystem C) (hs : InIdeal C s)
    (hflat : FlatLeadingLifts C s) (hinf : InfiniteTypeOnCover C s)
    (m : ℕ) (hm : 1 ≤ m) (x : LocalSystem C) (hx : InIdeal C x)
    (hxs : Agree C 2 x s) (htx : HasType C m x) :
    ObstructionVanishes C m x := by
  obtain ⟨w, hw, hws, htw⟩ := hinf (m + 1) (by omega)
  exact ueda_vanishing_of_higher_type_witness C s hs hflat m hm
    x w hx hw hxs hws htx htw

variable {X : Type u} [TopologicalSpace X]

/-- The coefficient-sheaf Čech class of the arbitrary current system is
zero.  The local and overlap maps here are only the principal realization. -/
public theorem cech_boundary_of_infiniteTypeOnCover
    (S : SectionSheaf.{u, z} X) (U : J → TopologicalSpace.Opens X)
    (C : RingCover.{u, v, w} J ι) (s : LocalSystem C) (hs : InIdeal C s)
    (hflat : FlatLeadingLifts C s) (hinf : InfiniteTypeOnCover C s)
    (m : ℕ) (hm : 1 ≤ m) (x : LocalSystem C) (hx : InIdeal C x)
    (hxs : Agree C 2 x s) (htx : HasType C m x)
    (R : PrincipalRealization S U C m) :
    CechCoboundary S U (R.discrepancyPart x htx) :=
  realize_obstruction_vanishing S U C m R x htx
    (obstruction_vanishes_of_infiniteTypeOnCover C s hs hflat hinf m hm x hx hxs htx)

/-- Applied to a concrete finite inverse prefix, the first-order agreement
is derived from its inverse equation rather than added to infinite type. -/
public theorem inverse_prefix_boundary_of_infiniteTypeOnCover
    (S : SectionSheaf.{u, z} X) (U : J → TopologicalSpace.Opens X)
    (C : RingCover.{u, v, w} J ι) (s : LocalSystem C) (hs : InIdeal C s)
    (hflat : FlatLeadingLifts C s) (hinf : InfiniteTypeOnCover C s)
    (P : LocalPolynomial C) (hP : NonlinearPrefix C P)
    (m : ℕ) (hm : 1 ≤ m) (x : LocalSystem C) (hx : InIdeal C x)
    (hex : SolvesInverseMod C (m + 1) P x s) (htx : HasType C m x)
    (R : PrincipalRealization S U C m) :
    CechCoboundary S U (R.discrepancyPart x htx) := by
  exact cech_boundary_of_infiniteTypeOnCover S U C s hs hflat hinf m hm x hx
    (inverse_mod_first_order C (m + 1) (by omega) P hP x s hx hex) htx R

end Ueda

end Component_InfiniteTypeOnCover

/- Component: BoundedCoefficientTower.lean -/
section Component_BoundedCoefficientTower

/-!
# Coherent prefixes of the actual chosen ambient coefficients

The coefficient carrier is retained, not merely its germ: later Cauchy
estimates must use the very ambient coefficient functions chosen earlier.
The encoder records their polynomial words in the fixed original ring.

This module is an assembly result. Its classical principal-part/Čech data
and the original Taylor bound must be instantiated for the geometric
cover before it yields the manuscript's theorem. No abstract operation
extending valid states is assumed.
-/

namespace Ueda

open Theorem38

universe u v w z a

variable {J : Type u} {ι : Type v} [Fintype ι] {A : Type a}

/-- Concatenate the encoded coefficients in their exact chosen order.
Index i corresponds to homogeneous degree i+2. -/
@[expose] public def coefficientPrefix (C : RingCover.{u, v, w} J ι)
    (encode : A → LocalPolynomial C) {n : ℕ} (f : Fin n → A) : LocalPolynomial C :=
  fun j i => (List.ofFn fun k => encode (f k) j i).flatten

public theorem coefficientPrefix_nonlinear (C : RingCover.{u, v, w} J ι)
    (encode : A → LocalPolynomial C) {n : ℕ} (f : Fin n → A)
    (hf : ∀ k, HomogeneousDegree C (k.val + 2) (encode (f k))) :
    NonlinearPrefix C (coefficientPrefix C encode f) := by
  intro j i t ht
  obtain ⟨l, hl, ht⟩ := List.mem_flatten.mp ht
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hl
  have h := hf k j i t ht
  omega

public theorem coefficientPrefix_snoc (C : RingCover.{u, v, w} J ι)
    (encode : A → LocalPolynomial C) {n : ℕ} (f : Fin n → A) (F : A) :
    coefficientPrefix C encode (Fin.snoc f F) =
      appendPolynomial C (coefficientPrefix C encode f) (encode F) := by
  funext j i
  simp only [coefficientPrefix, appendPolynomial]
  rw [List.ofFn_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append, List.flatten_concat]

public theorem coefficientPrefix_empty (C : RingCover.{u, v, w} J ι)
    (encode : A → LocalPolynomial C) (f : Fin 0 → A) :
    coefficientPrefix C encode f = fun _ _ => [] := by
  funext j i
  simp [coefficientPrefix]

/-- A finite state stores the actual ambient coefficients, their proved
degree and bounds, and the type of the canonical inverse of that prefix. -/
public structure BoundedPrefixState (C : RingCover.{u, v, w} J ι)
    (encode : A → LocalPolynomial C) (fBound : ℕ → A → ℝ → Prop)
    (majorant : ℕ → ℝ) (s : LocalSystem C) (hs : InIdeal C s) (n : ℕ) where
  coefficient : Fin n → A
  homogeneous : ∀ k, HomogeneousDegree C (k.val + 2) (encode (coefficient k))
  bounded : ∀ k, fBound (k.val + 2) (coefficient k) (majorant (k.val + 2))
  typed : HasType (quotientRingCover C (n + 1)) (n + 1)
    (canonicalJetInverse C (n + 1) (coefficientPrefix C encode coefficient)
      (coefficientPrefix_nonlinear C encode coefficient homogeneous) s hs)

public noncomputable def initialBoundedPrefixState (C : RingCover.{u, v, w} J ι)
    (encode : A → LocalPolynomial C) (fBound : ℕ → A → ℝ → Prop)
    (majorant : ℕ → ℝ) (s : LocalSystem C) (hs : InIdeal C s)
    (hts : HasType C 1 s) : BoundedPrefixState C encode fBound majorant s hs 0 where
  coefficient := Fin.elim0
  homogeneous := fun k => Fin.elim0 k
  bounded := fun k => Fin.elim0 k
  typed := by
    apply canonical_jet_has_type_of_mod C 1 1 _ _ s s hs hs _ hts
    intro j i
    simp [SolvesInverseMod, Agree, coefficientPrefix, Eval, polynomialValue]

variable {X : Type u} [TopologicalSpace X]

/-- One actual bounded prefix extends without changing its previous ambient
coefficients. The class-zero proof is obtained from a higher-type witness,
not assumed as an extension operation.

The explicit `hg` is the remaining quantitative geometric input to this
assembly theorem. In the application it must be supplied by the original
Taylor estimates and whole-cocycle recovery proved in separate modules.
It must not be counted as a consequence of Conditions I--V before those
geometric identifications are instantiated. -/
public theorem extend_bounded_coefficient_prefix
    (C : RingCover.{u, v, w} J ι) (encode : A → LocalPolynomial C)
    (fBound : ℕ → A → ℝ → Prop) (majorant : ℕ → ℝ)
    (s : LocalSystem C) (hs : InIdeal C s) (hflat : FlatLeadingLifts C s)
    (n : ℕ) (p : BoundedPrefixState C encode fBound majorant s hs n)
    (S : SectionSheaf.{u, z} X) (U : J → TopologicalSpace.Opens X)
    (R : PrincipalRealization S U C (n + 1))
    (hfaith : FaithfulPrincipalParts S U C (n + 1) R)
    (w : LocalSystem C) (hw : InIdeal C w) (hws : Agree C 2 w s)
    (htw : HasType C (n + 2) w)
    (aBound : CechZero S U → ℝ → Prop) (gBound : CechOne S U → ℝ → Prop)
    (hfmono : ∀ F B₁ B₂, B₁ ≤ B₂ → fBound (n + 2) F B₁ → fBound (n + 2) F B₂)
    (K D e : ℝ) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (he : 0 < e) (hA : 0 ≤ majorant (n + 2)) (hcost : 2 * K * D ≤ e⁻¹)
    (hsolve : ∀ g B, 0 ≤ B → gBound g B → CechCoboundary S U g →
      ∃ b, IsCechPrimitive S U g b ∧ aBound b (K * B))
    (hextend : ∀ (x : LocalSystem C) (hx : InIdeal C x), Agree C 2 x s →
      ∀ b B, 0 ≤ B → aBound b B →
      ∃ F : A, ∃ hF : HomogeneousDegree C (n + 2) (encode F),
        R.localPart (Eval C (encode F) x)
          (eval_mem_order C (n + 2) (encode F)
            (homogeneous_degree_atLeast C _ (encode F) hF) x hx) = b ∧
        fBound (n + 2) F (D * B))
    (hg : ∀ (x : LocalSystem C) (hx : InIdeal C x),
      SolvesInverseMod C (n + 2) (coefficientPrefix C encode p.coefficient) x s →
      ∀ ht : HasType C (n + 1) x,
        gBound (R.discrepancyPart x ht) (2 * (e * majorant (n + 2)))) :
    ∃ q : BoundedPrefixState C encode fBound majorant s hs (n + 1),
      ∀ k : Fin n, q.coefficient k.castSucc = p.coefficient k := by
  let P := coefficientPrefix C encode p.coefficient
  have hP := coefficientPrefix_nonlinear C encode p.coefficient p.homogeneous
  obtain ⟨x, hx, hxe, htx, _⟩ := exists_typed_original_inverse_mod C
    (n + 1) (n + 2) (n + 1) (by omega) le_rfl P hP s hs p.typed
  have hxs := inverse_mod_first_order C (n + 2) (by omega) P hP x s hx hxe
  have hboundary := original_inverse_mod_obstruction_vanishes S U C s hs hflat
    P hP (n + 1) (by omega) x w hx hw hxe hws htx htw R
  let wordBound : LocalPolynomial C → ℝ → Prop :=
    fun Q B => ∃ F : A, encode F = Q ∧ fBound (n + 2) F B
  have hwordmono : ∀ F B₁ B₂, B₁ ≤ B₂ → wordBound F B₁ → wordBound F B₂ := by
    intro Q B₁ B₂ hB hQ
    obtain ⟨F, rfl, hF⟩ := hQ
    exact ⟨F, rfl, hfmono F B₁ B₂ hB hF⟩
  have hwordextend : ∀ b B, 0 ≤ B → aBound b B →
      ∃ F : LocalPolynomial C, ∃ hF : HomogeneousDegree C (n + 2) F,
        R.localPart (Eval C F x)
          (eval_mem_order C (n + 2) F (homogeneous_degree_atLeast C _ F hF) x hx) = b ∧
        wordBound F (D * B) := by
    intro b B hB hb
    obtain ⟨F, hF, hrep, hnorm⟩ := hextend x hx hxs b B hB hb
    exact ⟨encode F, hF, hrep, F, rfl, hnorm⟩
  obtain ⟨b, Fword, y, _hb, hFword, hFbound, hy, hye, hty, _hkeep⟩ :=
    bounded_original_polynomial_step_of_coboundary S U C s hs P hP (n + 1)
      (by omega) x hx hxe htx R hfaith aBound gBound wordBound hwordmono
      K D e (majorant (n + 2)) hK hD he hA hcost hsolve hwordextend
      hboundary (hg x hx hxe htx)
  obtain ⟨F, hencode, hFbound⟩ := hFbound
  rw [← hencode] at hFword hye
  let f : Fin (n + 1) → A := Fin.snoc p.coefficient F
  have hhom : ∀ k, HomogeneousDegree C (k.val + 2) (encode (f k)) := by
    intro k
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simpa only [f, Fin.snoc_last, Fin.val_last] using hFword
    · simpa only [f, Fin.snoc_castSucc, Fin.val_castSucc] using p.homogeneous i
  have hbounded : ∀ k, fBound (k.val + 2) (f k) (majorant (k.val + 2)) := by
    intro k
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simpa only [f, Fin.snoc_last, Fin.val_last] using hFbound
    · simpa only [f, Fin.snoc_castSucc, Fin.val_castSucc] using p.bounded i
  have hnewP : NonlinearPrefix C (coefficientPrefix C encode f) :=
    coefficientPrefix_nonlinear C encode f hhom
  have hye' : SolvesInverseMod C (n + 2) (coefficientPrefix C encode f) y s := by
    simpa only [f, coefficientPrefix_snoc] using hye
  have hnewtype := canonical_jet_has_type_of_mod C (n + 2) (n + 2)
    (coefficientPrefix C encode f) hnewP s y hs hy hye' hty
  refine ⟨⟨f, hhom, hbounded, ?_⟩, ?_⟩
  · simpa only [Nat.add_assoc] using hnewtype
  · intro k
    change f k.castSucc = p.coefficient k
    simp only [f, Fin.snoc_castSucc]

/-- A genuinely single infinite sequence of ambient coefficients.  Each
finite prefix has the canonical inverse of the corresponding type, and
every coefficient retains its original fixed-domain bound.

The infinite-type input in this version is explicitly `InfiniteTypeOnCover`.
The manuscript's refinement-permitting definition must be connected by
the proved Čech descent result or finite-jet realization, rather than
silently equated to this input. The estimate `hg` is likewise a visible
geometric obligation, not a global axiom or a disguised state extension. -/
public theorem exists_coherent_bounded_coefficients
    (C : RingCover.{u, v, w} J ι) (encode : A → LocalPolynomial C)
    (fBound : ℕ → A → ℝ → Prop) (majorant : ℕ → ℝ)
    (s : LocalSystem C) (hs : InIdeal C s) (hts : HasType C 1 s)
    (hflat : FlatLeadingLifts C s) (hinfinite : InfiniteTypeOnCover C s)
    (S : ℕ → SectionSheaf.{u, z} X) (U : J → TopologicalSpace.Opens X)
    (R : ∀ n, PrincipalRealization (S n) U C (n + 1))
    (hfaith : ∀ n, FaithfulPrincipalParts (S n) U C (n + 1) (R n))
    (aBound : ∀ n, CechZero (S n) U → ℝ → Prop)
    (gBound : ∀ n, CechOne (S n) U → ℝ → Prop)
    (hfmono : ∀ n F B₁ B₂, B₁ ≤ B₂ →
      fBound (n + 2) F B₁ → fBound (n + 2) F B₂)
    (K D e : ℕ → ℝ) (hK : ∀ n, 0 ≤ K n) (hD : ∀ n, 0 ≤ D n)
    (he : ∀ n, 0 < e n) (hA : ∀ n, 0 ≤ majorant (n + 2))
    (hcost : ∀ n, 2 * K n * D n ≤ (e n)⁻¹)
    (hsolve : ∀ n g B, 0 ≤ B → gBound n g B → CechCoboundary (S n) U g →
      ∃ b, IsCechPrimitive (S n) U g b ∧ aBound n b (K n * B))
    (hextend : ∀ n (x : LocalSystem C) (hx : InIdeal C x), Agree C 2 x s →
      ∀ b B, 0 ≤ B → aBound n b B →
      ∃ F : A, ∃ hF : HomogeneousDegree C (n + 2) (encode F),
        (R n).localPart (Eval C (encode F) x)
          (eval_mem_order C (n + 2) (encode F)
            (homogeneous_degree_atLeast C _ (encode F) hF) x hx) = b ∧
        fBound (n + 2) F (D n * B))
    (hg : ∀ n (p : BoundedPrefixState C encode fBound majorant s hs n)
      (x : LocalSystem C) (hx : InIdeal C x),
      SolvesInverseMod C (n + 2) (coefficientPrefix C encode p.coefficient) x s →
      ∀ ht : HasType C (n + 1) x,
        gBound n ((R n).discrepancyPart x ht)
          (2 * (e n * majorant (n + 2)))) :
    ∃ f : ℕ → A,
      (∀ n, HomogeneousDegree C (n + 2) (encode (f n))) ∧
      (∀ n, fBound (n + 2) (f n) (majorant (n + 2))) ∧
      ∀ n, ∃ hP : NonlinearPrefix C (coefficientPrefix C encode (fun k : Fin n => f k.val)),
        HasType (quotientRingCover C (n + 1)) (n + 1)
          (canonicalJetInverse C (n + 1)
            (coefficientPrefix C encode (fun k : Fin n => f k.val)) hP s hs) := by
  let State := fun n => BoundedPrefixState C encode fBound majorant s hs n
  let initial : State 0 := initialBoundedPrefixState C encode fBound majorant s hs hts
  let Step := fun n (p : State n) (q : State (n + 1)) =>
    ∀ k : Fin n, q.coefficient k.castSucc = p.coefficient k
  have extend : ∀ n p, ∃ q, Step n p q := by
    intro n p
    obtain ⟨w, hw, hws, htw⟩ := hinfinite (n + 2) (by omega)
    exact extend_bounded_coefficient_prefix C encode fBound majorant s hs hflat n p
      (S n) U (R n) (hfaith n) w hw hws htw (aBound n) (gBound n) (hfmono n)
      (K n) (D n) (e n) (hK n) (hD n) (he n) (hA n) (hcost n)
      (hsolve n) (hextend n) (hg n p)
  let states := correctionStates State initial Step extend
  have hnext (n : ℕ) : Step n (states n) (states (n + 1)) :=
    correctionStates_step State initial Step extend n
  let f := fun n => (states (n + 1)).coefficient ⟨n, Nat.lt_succ_self n⟩
  have hstable (k n : ℕ) (hkn : k < n) :
      (states n).coefficient ⟨k, hkn⟩ = f k := by
    have hle : k + 1 ≤ n := hkn
    induction hle with
    | refl => rfl
    | @step n hle ih =>
      have hlt : k < n := hle
      exact (hnext n ⟨k, hlt⟩).trans (ih hlt)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro n
    exact (states (n + 1)).homogeneous ⟨n, Nat.lt_succ_self n⟩
  · intro n
    exact (states (n + 1)).bounded ⟨n, Nat.lt_succ_self n⟩
  · intro n
    have heq : (states n).coefficient = fun k : Fin n => f k.val := by
      funext k
      exact hstable k.val n k.isLt
    have hhom : ∀ k : Fin n, HomogeneousDegree C (k.val + 2) (encode (f k.val)) := by
      intro k
      exact (states (k.val + 1)).homogeneous ⟨k.val, Nat.lt_succ_self k.val⟩
    refine ⟨coefficientPrefix_nonlinear C encode _ hhom, ?_⟩
    have ht := (states n).typed
    change HasType (quotientRingCover C (n + 1)) (n + 1)
      (canonicalJetInverse C (n + 1) (coefficientPrefix C encode (states n).coefficient)
        (coefficientPrefix_nonlinear C encode (states n).coefficient
          (states n).homogeneous) s hs) at ht
    have hpre : coefficientPrefix C encode (states n).coefficient =
        coefficientPrefix C encode (fun k : Fin n => f k.val) := congrArg _ heq
    convert ht using 1
    congr 1
    exact hpre.symm

end Ueda

end Component_BoundedCoefficientTower

/- Component: AnalyticNormalConvergence.lean -/
section Component_AnalyticNormalConvergence

/-!
# Normal convergence of parameter-dependent holomorphic series

The estimates here are on actual functions on complex Banach spaces. A
one-dimensional Cauchy estimate is applied along complex lines to obtain
operator-norm derivative bounds in arbitrary dimension.
-/

open scoped Topology ContDiff
open Filter Set Metric

namespace Ueda

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Cauchy's first-derivative estimate in arbitrary complex dimension,
deduced from its one-variable version along unit complex directions. -/
public theorem norm_fderiv_le_of_differentiable_closedBall
    (f : E → F) (x : E) (r M : ℝ) (hr : 0 < r)
    (hf : ∀ y ∈ closedBall x r, DifferentiableAt ℂ f y)
    (hbound : ∀ y ∈ closedBall x r, ‖f y‖ ≤ M) :
    ‖fderiv ℂ f x‖ ≤ M / r := by
  have hx : x ∈ closedBall x r := mem_closedBall_self hr.le
  have hM : 0 ≤ M := (norm_nonneg _).trans (hbound x hx)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg hM hr.le)
  intro v hv
  let g : ℂ → F := fun z => f (x + z • v)
  have hmap : ∀ z ∈ closedBall (0 : ℂ) r, x + z • v ∈ closedBall x r := by
    intro z hz
    simpa [mem_closedBall, dist_eq_norm, norm_smul, hv] using hz
  have hg : DifferentiableOn ℂ g (closedBall (0 : ℂ) r) := by
    intro z hz
    exact ((hf _ (hmap z hz)).comp z
      ((differentiableAt_id.smul_const v).const_add x)).differentiableWithinAt
  have hd : HasDerivAt g ((fderiv ℂ f x) v) 0 := by
    have hline : HasDerivAt (fun z : ℂ => x + z • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x
    have hfx : HasFDerivAt f (fderiv ℂ f x) (x + (0 : ℂ) • v) := by
      simpa using (hf x hx).hasFDerivAt
    exact hfx.comp_hasDerivAt 0 hline
  rw [← hd.deriv]
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hg.diffContOnCl_ball (Subset.refl _))
    (fun z hz => hbound _ (hmap z (sphere_subset_closedBall hz)))

/-- A uniform summable bound on holomorphic functions on a ball gives a
uniform summable derivative bound on the concentric half-sized ball. -/
public theorem norm_fderiv_le_on_half_ball
    (f : E → F) (a : E) (R M : ℝ) (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball a R))
    (hbound : ∀ x ∈ ball a R, ‖f x‖ ≤ M)
    (x : E) (hx : x ∈ ball a (R / 2)) :
    ‖fderiv ℂ f x‖ ≤ M / (R / 2) := by
  have hsub : closedBall x (R / 2) ⊆ ball a R := by
    intro y hy
    rw [mem_ball] at hx ⊢
    rw [mem_closedBall] at hy
    calc
      dist y a ≤ dist y x + dist x a := dist_triangle _ _ _
      _ < R / 2 + R / 2 := add_lt_add_of_le_of_lt hy hx
      _ = R := by ring
  exact norm_fderiv_le_of_differentiable_closedBall f x (R / 2) M (by positivity)
    (fun y hy => (hf y (hsub hy)).differentiableAt (isOpen_ball.mem_nhds (hsub hy)))
    (fun y hy => hbound y (hsub hy))

/-- Termwise differentiation of a normally convergent holomorphic series,
in arbitrary complex dimension. -/
public theorem hasFDerivAt_tsum_of_holomorphic_bound
    (f : ℕ → E → F) (a : E) (R : ℝ) (hR : 0 < R)
    (A : ℕ → ℝ) (hA : Summable A)
    (hf : ∀ n, DifferentiableOn ℂ (f n) (ball a R))
    (hbound : ∀ n x, x ∈ ball a R → ‖f n x‖ ≤ A n)
    (x : E) (hx : x ∈ ball a (R / 2)) :
    HasFDerivAt (fun y => ∑' n, f n y) (∑' n, fderiv ℂ (f n) x) x := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  have hhalf : ball a (R / 2) ⊆ ball a R := ball_subset_ball (by linarith)
  apply hasFDerivAt_tsum_of_isPreconnected
    (hA.div_const (R / 2)) isOpen_ball (convex_ball a (R / 2)).isPreconnected
    (fun n y hy => ((hf n y (hhalf hy)).differentiableAt
      (isOpen_ball.mem_nhds (hhalf hy))).hasFDerivAt)
    (fun n y hy => norm_fderiv_le_on_half_ball (f n) a R (A n) hR
      (hf n) (hbound n) y hy)
    (mem_ball_self (by positivity : 0 < R / 2))
    (.of_norm_bounded hA (fun n => hbound n a (mem_ball_self hR))) hx

/-- Every finite degree of complex smoothness survives normal convergence.
The induction differentiates the same actual sum and uses the Cauchy bound
again for the derivative-valued series. -/
public theorem contDiffAt_tsum_of_holomorphic_bound
    (k : ℕ) (f : ℕ → E → F) (a : E) (R : ℝ) (hR : 0 < R)
    (A : ℕ → ℝ) (hA : Summable A)
    (hf : ∀ n, ContDiffOn ℂ ∞ (f n) (ball a R))
    (hbound : ∀ n x, x ∈ ball a R → ‖f n x‖ ≤ A n) :
    ContDiffAt ℂ k (fun x => ∑' n, f n x) a := by
  induction k generalizing F R A with
  | zero =>
      exact contDiffAt_zero.mpr ⟨ball a R, ball_mem_nhds _ hR,
        continuousOn_tsum (fun n => (hf n).continuousOn) hA hbound⟩
  | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, contDiffAt_succ_iff_hasFDerivAt]
      refine ⟨(fun x => ∑' n, fderiv ℂ (f n) x),
        ⟨ball a (R / 2), ball_mem_nhds _ (by positivity), ?_⟩, ?_⟩
      · intro x hx
        exact hasFDerivAt_tsum_of_holomorphic_bound f a R hR A hA
          (fun n => (hf n).differentiableOn (by simp)) hbound x hx
      · apply ih (f := fun n => fderiv ℂ (f n)) (R := R / 2)
          (A := fun n => A n / (R / 2)) (by positivity) (hA.div_const (R / 2))
        · intro n
          exact ((hf n).fderiv_of_isOpen isOpen_ball (by simp)).mono
            (ball_subset_ball (by linarith))
        · intro n x hx
          exact norm_fderiv_le_on_half_ball (f n) a R (A n) hR
            ((hf n).differentiableOn (by simp)) (hbound n) x hx

/-- A normally convergent series of actual complex-smooth (holomorphic)
functions has an actual complex-smooth sum at the center. -/
public theorem holomorphic_tsum_of_bound
    (f : ℕ → E → F) (a : E) (R : ℝ) (hR : 0 < R)
    (A : ℕ → ℝ) (hA : Summable A)
    (hf : ∀ n, ContDiffOn ℂ ∞ (f n) (ball a R))
    (hbound : ∀ n x, x ∈ ball a R → ‖f n x‖ ≤ A n) :
    ContDiffAt ℂ ∞ (fun x => ∑' n, f n x) a := by
  rw [contDiffAt_infty]
  intro k
  exact contDiffAt_tsum_of_holomorphic_bound k f a R hR A hA hf hbound

/-- Normal convergence preserves holomorphicity on an arbitrary open
domain. This includes products of parameter and normal-coordinate balls. -/
public theorem contDiffOn_tsum_of_holomorphic_bound
    (f : ℕ → E → F) (U : Set E) (hU : IsOpen U)
    (A : ℕ → ℝ) (hA : Summable A)
    (hf : ∀ n, ContDiffOn ℂ ∞ (f n) U)
    (hbound : ∀ n x, x ∈ U → ‖f n x‖ ≤ A n) :
    ContDiffOn ℂ ∞ (fun x => ∑' n, f n x) U := by
  intro x hx
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  exact (holomorphic_tsum_of_bound f x R hR A hA
    (fun n => (hf n).mono hsub)
    (fun n y hy => hbound n y (hsub hy))).contDiffWithinAt

/-- The actual derivative of the normally convergent sum on an open domain. -/
public theorem hasFDerivAt_tsum_of_holomorphic_bound_on
    (f : ℕ → E → F) (U : Set E) (hU : IsOpen U)
    (A : ℕ → ℝ) (hA : Summable A)
    (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    (hbound : ∀ n x, x ∈ U → ‖f n x‖ ≤ A n)
    (x : E) (hx : x ∈ U) :
    HasFDerivAt (fun y => ∑' n, f n y) (∑' n, fderiv ℂ (f n) x) x := by
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  exact hasFDerivAt_tsum_of_holomorphic_bound f x R hR A hA
    (fun n => (hf n).mono hsub)
    (fun n y hy => hbound n y (hsub hy)) x (mem_ball_self (by positivity))

end Ueda

end Component_AnalyticNormalConvergence

/- Component: AnalyticFactorization.lean -/
section Component_AnalyticFactorization

/-!
# Actual holomorphic coefficient series and their normal-coordinate factors

The parameter space and the normal space may have arbitrary finite complex
dimensions. Coefficients are actual holomorphic families of continuous
multilinear maps. Normal convergence gives actual functions, and currying
one normal variable gives an actual holomorphic operator factor.
-/

open scoped Topology ContDiff
open Set Filter Metric

namespace Ueda

variable {P W G : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- Joint holomorphicity of a parameter-dependent homogeneous polynomial. -/
public theorem contDiffOn_multilinear_diagonal
    (q : ℕ) (c : P → W [×q]→L[ℂ] G) (U : Set P) (V : Set W)
    (hc : ContDiffOn ℂ ∞ c U) :
    ContDiffOn ℂ ∞ (fun z : P × W => c z.1 (fun _ => z.2)) (U ×ˢ V) := by
  have heval : ContDiff ℂ ∞
      (fun z : (W [×q]→L[ℂ] G) × (Fin q → W) => z.1 z.2) :=
    contDiff_iff_contDiffAt.mpr (fun _ =>
      ContinuousMultilinearMap.cpolynomialAt_apply.contDiffAt)
  exact heval.comp_contDiffOn
    ((hc.comp contDiffOn_fst (prod_subset_preimage_fst U V)).prodMk
      (contDiffOn_pi.mpr (fun _ => contDiffOn_snd)))

/-- A scalar coefficient bound gives the expected bound after evaluation. -/
public theorem multilinear_diagonal_bound
    (q : ℕ) (c : W [×q]→L[ℂ] G) (A R : ℝ) (hc : ‖c‖ ≤ A)
    (u : W) (hu : ‖u‖ ≤ R) :
    ‖c (fun _ => u)‖ ≤ A * R ^ q := by
  calc
    ‖c (fun _ => u)‖ ≤ ‖c‖ * ‖u‖ ^ q := by simpa using c.le_opNorm (fun _ => u)
    _ ≤ A * R ^ q := mul_le_mul hc (pow_le_pow_left₀ (norm_nonneg _) hu q)
      (pow_nonneg (norm_nonneg _) _) ((norm_nonneg _).trans hc)

variable [CompleteSpace G]

/-- Parameter-dependent homogeneous coefficients with a summable scalar
majorant give an actual jointly holomorphic sum on the product domain. -/
public theorem holomorphic_diagonal_series
    (d : ℕ → ℕ) (c : ∀ n, P → W [×d n]→L[ℂ] G)
    (U : Set P) (hU : IsOpen U) (R : ℝ)
    (A : ℕ → ℝ) (hA : Summable (fun n => A n * R ^ d n))
    (hc : ∀ n, ContDiffOn ℂ ∞ (c n) U)
    (hbound : ∀ n x, x ∈ U → ‖c n x‖ ≤ A n) :
    ContDiffOn ℂ ∞ (fun z : P × W => ∑' n, c n z.1 (fun _ => z.2))
      (U ×ˢ ball 0 R) := by
  apply contDiffOn_tsum_of_holomorphic_bound
    (fun (n : ℕ) (z : P × W) => c n z.1 (fun _ => z.2))
    (U ×ˢ ball 0 R) (hU.prod isOpen_ball) (fun n => A n * R ^ d n) hA
  · intro n
    exact contDiffOn_multilinear_diagonal (d n) (c n) U (ball 0 R) (hc n)
  · intro n z hz
    apply multilinear_diagonal_bound (d n) (c n z.1) (A n) R (hbound n z.1 hz.1) z.2
    exact (mem_ball_zero_iff.mp hz.2).le

/-- Pointwise summability of the actual operator-valued or vector-valued
homogeneous series; used when transporting the sum by continuous linear maps. -/
public theorem summable_diagonal_series
    (d : ℕ → ℕ) (c : ∀ n, P → W [×d n]→L[ℂ] G)
    (U : Set P) (R : ℝ)
    (A : ℕ → ℝ) (hA : Summable (fun n => A n * R ^ d n))
    (hbound : ∀ n x, x ∈ U → ‖c n x‖ ≤ A n)
    (x : P) (hx : x ∈ U) (u : W) (hu : ‖u‖ ≤ R) :
    Summable (fun n => c n x (fun _ => u)) := by
  exact .of_norm_bounded hA
    (fun n => multilinear_diagonal_bound (d n) (c n x) (A n) R (hbound n x hx) u hu)

section OperatorFactor

variable [CompleteSpace W]

/-- Curry the last normal variable of a degree `n+2` coefficient. -/
@[expose] public noncomputable def operatorFactorCoefficient
    (c : ∀ n, P → W [×(n + 2)]→L[ℂ] W) (n : ℕ) (x : P) :
    W [×(n + 1)]→L[ℂ] (W →L[ℂ] W) :=
  continuousMultilinearCurryRightEquiv' ℂ (n + 1) W W (c n x)

/-- The actual nonlinear sum, with all terms of normal degree at least two. -/
@[expose] public noncomputable def nonlinearSeries
    (c : ∀ n, P → W [×(n + 2)]→L[ℂ] W) (z : P × W) : W :=
  ∑' n, c n z.1 (fun _ => z.2)

/-- The actual operator factor obtained by summing the curried coefficients. -/
@[expose] public noncomputable def nonlinearOperatorFactor
    (c : ∀ n, P → W [×(n + 2)]→L[ℂ] W) (z : P × W) : W →L[ℂ] W :=
  ∑' n, operatorFactorCoefficient c n z.1 (fun _ => z.2)

public theorem operatorFactorCoefficient_norm
    (c : ∀ n, P → W [×(n + 2)]→L[ℂ] W) (n : ℕ) (x : P) :
    ‖operatorFactorCoefficient c n x‖ = ‖c n x‖ :=
  (continuousMultilinearCurryRightEquiv' ℂ (n + 1) W W).norm_map _

public theorem operatorFactorCoefficient_diagonal
    (c : ∀ n, P → W [×(n + 2)]→L[ℂ] W) (n : ℕ) (x : P) (u : W) :
    operatorFactorCoefficient c n x (fun _ => u) u = c n x (fun _ => u) := by
  simp only [operatorFactorCoefficient, continuousMultilinearCurryRightEquiv_apply']
  congr 1
  funext i
  exact Fin.lastCases (by simp) (fun j => by simp) i

public theorem summable_operator_factor_majorant
    (A : ℕ → ℝ) (R : ℝ) (hR : 0 < R)
    (hA : Summable (fun n => A n * R ^ (n + 2))) :
    Summable (fun n => A n * R ^ (n + 1)) := by
  convert hA.div_const R using 1
  ext n
  rw [show n + 2 = (n + 1) + 1 by omega]
  field_simp
  ring

/-- Both the nonlinear sum and its operator factor are genuinely jointly
holomorphic on the same product neighborhood. -/
public theorem holomorphic_nonlinear_and_factor
    (c : ∀ n, P → W [×(n + 2)]→L[ℂ] W)
    (U : Set P) (hU : IsOpen U) (R : ℝ) (hR : 0 < R)
    (A : ℕ → ℝ) (hA : Summable (fun n => A n * R ^ (n + 2)))
    (hc : ∀ n, ContDiffOn ℂ ∞ (c n) U)
    (hbound : ∀ n x, x ∈ U → ‖c n x‖ ≤ A n) :
    ContDiffOn ℂ ∞ (nonlinearSeries c) (U ×ˢ ball 0 R) ∧
      ContDiffOn ℂ ∞ (nonlinearOperatorFactor c) (U ×ˢ ball 0 R) := by
  constructor
  · exact holomorphic_diagonal_series (fun n => n + 2) c U hU R A hA hc hbound
  · apply holomorphic_diagonal_series (fun n => n + 1) (operatorFactorCoefficient c)
      U hU R A (summable_operator_factor_majorant A R hR hA)
    · intro n
      exact ((continuousMultilinearCurryRightEquiv' ℂ (n + 1) W W).toContinuousLinearEquiv.contDiff).comp_contDiffOn (hc n)
    · intro n x hx
      rw [operatorFactorCoefficient_norm]
      exact hbound n x hx

/-- The factorization is an identity of actual sums, proved by continuous
linear evaluation and summability. -/
public theorem nonlinear_series_factorization
    (c : ∀ n, P → W [×(n + 2)]→L[ℂ] W)
    (U : Set P) (R : ℝ) (hR : 0 < R)
    (A : ℕ → ℝ) (hA : Summable (fun n => A n * R ^ (n + 2)))
    (hbound : ∀ n x, x ∈ U → ‖c n x‖ ≤ A n)
    (x : P) (hx : x ∈ U) (u : W) (hu : ‖u‖ ≤ R) :
    nonlinearSeries c (x, u) = nonlinearOperatorFactor c (x, u) u := by
  have hs := summable_diagonal_series (fun n => n + 1) (operatorFactorCoefficient c) U R A
    (summable_operator_factor_majorant A R hR hA)
    (fun n y hy => by rw [operatorFactorCoefficient_norm]; exact hbound n y hy) x hx u hu
  have heval := (ContinuousLinearMap.apply ℂ W u).map_tsum hs
  simpa only [ContinuousLinearMap.apply_apply, operatorFactorCoefficient_diagonal,
    nonlinearSeries, nonlinearOperatorFactor] using heval.symm

/-- The operator factor itself vanishes on the zero section, which is the
ingredient needed for ideal-square normalization rather than just equality
of first derivatives at one point. -/
public theorem nonlinear_operator_factor_zero
    (c : ∀ n, P → W [×(n + 2)]→L[ℂ] W) (x : P) :
    nonlinearOperatorFactor c (x, 0) = 0 := by
  unfold nonlinearOperatorFactor
  calc
    _ = ∑' n : ℕ, (0 : W →L[ℂ] W) := tsum_congr
      (fun n => (operatorFactorCoefficient c n x).map_coord_zero 0 rfl)
    _ = 0 := tsum_zero

public theorem nonlinear_series_zero
    (c : ∀ n, P → W [×(n + 2)]→L[ℂ] W) (x : P) :
    nonlinearSeries c (x, 0) = 0 := by
  unfold nonlinearSeries
  calc
    _ = ∑' n : ℕ, (0 : W) := tsum_congr
      (fun n => (c n x).map_coord_zero 0 rfl)
    _ = 0 := tsum_zero

/-- The actual nonlinear correction has zero total first derivative along
the zero section. This follows from its holomorphic operator factor. -/
public theorem nonlinear_series_first_derivative_zero
    (c : ∀ n, P → W [×(n + 2)]→L[ℂ] W)
    (U : Set P) (hU : IsOpen U) (R : ℝ) (hR : 0 < R)
    (A : ℕ → ℝ) (hA : Summable (fun n => A n * R ^ (n + 2)))
    (hc : ∀ n, ContDiffOn ℂ ∞ (c n) U)
    (hbound : ∀ n x, x ∈ U → ‖c n x‖ ≤ A n)
    (a : P) (ha : a ∈ U) :
    HasFDerivAt (nonlinearSeries c) (0 : P × W →L[ℂ] W) (a, 0) := by
  have hneigh : U ×ˢ ball (0 : W) R ∈ 𝓝 (a, (0 : W)) :=
    (hU.prod isOpen_ball).mem_nhds ⟨ha, mem_ball_self hR⟩
  have hB := ((holomorphic_nonlinear_and_factor c U hU R hR A hA hc hbound).2).contDiffAt hneigh
  have hd : HasFDerivAt (fun z : P × W => nonlinearOperatorFactor c z z.2)
      (0 : P × W →L[ℂ] W) (a, 0) := by
    simpa only [nonlinear_operator_factor_zero, ContinuousLinearMap.zero_comp,
      map_zero, add_zero] using
      ((hB.differentiableAt (by simp)).hasFDerivAt.clm_apply hasFDerivAt_snd)
  apply hd.congr_of_eventuallyEq
  filter_upwards [hneigh] with z hz
  exact nonlinear_series_factorization c U R hR A hA hbound z.1 hz.1 z.2
    (mem_ball_zero_iff.mp hz.2).le

/-- A normally convergent family of actual holomorphic coefficients gives
an actual normalized holomorphic implicit solution and its operator factor.
The zero locus is preserved locally, and the factor vanishes there. -/
public theorem exists_holomorphic_solution_of_coefficient_majorant
    [CompleteSpace P]
    (s : P → W) (a : P) (hs : ContDiffAt ℂ ∞ s a) (hs0 : s a = 0)
    (c : ∀ n, P → W [×(n + 2)]→L[ℂ] W)
    (U : Set P) (hU : IsOpen U) (ha : a ∈ U) (R : ℝ) (hR : 0 < R)
    (A : ℕ → ℝ) (hA : Summable (fun n => A n * R ^ (n + 2)))
    (hc : ∀ n, ContDiffOn ℂ ∞ (c n) U)
    (hbound : ∀ n x, x ∈ U → ‖c n x‖ ≤ A n) :
    ∃ (u : P → W) (B : P → W →L[ℂ] W),
      ContDiffAt ℂ ∞ u a ∧ u a = 0 ∧
      ContDiffAt ℂ ∞ B a ∧ B a = 0 ∧
      (∀ᶠ x in 𝓝 a, u x + nonlinearSeries c (x, u x) = s x) ∧
      (∀ᶠ x in 𝓝 a, u x + B x (u x) = s x) ∧
      (∀ᶠ x in 𝓝 a, (u x = 0 ↔ s x = 0) ∧ (s x = 0 → B x = 0)) ∧
      HasFDerivAt u (fderiv ℂ s a) a ∧
      (∀ᶠ z in 𝓝 (a, (0 : W)),
        z.2 + nonlinearSeries c z = s z.1 ↔ u z.1 = z.2) := by
  have hneigh : U ×ˢ ball (0 : W) R ∈ 𝓝 (a, (0 : W)) :=
    (hU.prod isOpen_ball).mem_nhds ⟨ha, mem_ball_self hR⟩
  obtain ⟨hq, hB⟩ := holomorphic_nonlinear_and_factor c U hU R hR A hA hc hbound
  obtain ⟨u, hu, hu0, heq, hdu, huniq⟩ :=
    exists_holomorphic_normalized_solution s (nonlinearSeries c) a hs hs0
      (hq.contDiffAt hneigh) (nonlinear_series_zero c a)
      (nonlinear_series_first_derivative_zero c U hU R hR A hA hc hbound a ha)
  let B : P → W →L[ℂ] W := fun x => nonlinearOperatorFactor c (x, u x)
  have hBu : ContDiffAt ℂ ∞ B a := by
    have hb0 : ContDiffAt ℂ ∞ (nonlinearOperatorFactor c) (a, u a) := by
      simpa only [hu0] using hB.contDiffAt hneigh
    exact hb0.comp a (contDiffAt_id.prodMk hu)
  have hmap : Tendsto (fun x => (x, u x)) (𝓝 a) (𝓝 (a, (0 : W))) := by
    simpa only [hu0, id_eq] using (continuousAt_id.prodMk hu.continuousAt).tendsto
  have hfactor : ∀ᶠ x in 𝓝 a, nonlinearSeries c (x, u x) = B x (u x) := by
    filter_upwards [hmap.eventually hneigh] with x hx
    exact nonlinear_series_factorization c U R hR A hA hbound x hx.1 (u x)
      (mem_ball_zero_iff.mp hx.2).le
  have hzero : ∀ᶠ x in 𝓝 a, u x = 0 ↔ s x = 0 := by
    have hzmap : Tendsto (fun x : P => (x, (0 : W))) (𝓝 a) (𝓝 (a, (0 : W))) :=
      (continuousAt_id.prodMk continuousAt_const).tendsto
    filter_upwards [hzmap.eventually huniq] with x hx
    simpa only [nonlinear_series_zero, add_zero, eq_comm] using hx.symm
  refine ⟨u, B, hu, hu0, hBu, ?_, heq, ?_, ?_, hdu, huniq⟩
  · simp only [B, hu0, nonlinear_operator_factor_zero]
  · filter_upwards [heq, hfactor] with x hx hfx
    rwa [← hfx]
  · filter_upwards [hzero] with x hx
    refine ⟨hx, fun hsx => ?_⟩
    simp only [B, hx.mpr hsx, nonlinear_operator_factor_zero]

/-- Germ-ready version: actual holomorphic input functions on an open
neighborhood yield solution and operator factor holomorphic on a common
open neighborhood. In particular both functions define genuine holomorphic
germs, rather than only having every derivative at the base point. -/
public theorem exists_holomorphic_solution_germ_of_coefficient_majorant
    [CompleteSpace P]
    (s : P → W) (a : P)
    (c : ∀ n, P → W [×(n + 2)]→L[ℂ] W)
    (U : Set P) (hU : IsOpen U) (ha : a ∈ U)
    (hs : ContDiffOn ℂ ∞ s U) (hs0 : s a = 0)
    (R : ℝ) (hR : 0 < R)
    (A : ℕ → ℝ) (hA : Summable (fun n => A n * R ^ (n + 2)))
    (hc : ∀ n, ContDiffOn ℂ ∞ (c n) U)
    (hbound : ∀ n x, x ∈ U → ‖c n x‖ ≤ A n) :
    ∃ (u : P → W) (B : P → W →L[ℂ] W),
      (∀ᶠ x in 𝓝 a, ContDiffAt ℂ ∞ u x ∧ ContDiffAt ℂ ∞ B x) ∧
      u a = 0 ∧ B a = 0 ∧
      (∀ᶠ x in 𝓝 a, u x + nonlinearSeries c (x, u x) = s x) ∧
      (∀ᶠ x in 𝓝 a, u x + B x (u x) = s x) ∧
      (∀ᶠ x in 𝓝 a, (u x = 0 ↔ s x = 0) ∧ (s x = 0 → B x = 0)) ∧
      HasFDerivAt u (fderiv ℂ s a) a ∧
      (∀ᶠ z in 𝓝 (a, (0 : W)),
        z.2 + nonlinearSeries c z = s z.1 ↔ u z.1 = z.2) := by
  have hsa := hs.contDiffAt (hU.mem_nhds ha)
  obtain ⟨u, B₀, hu, hu0, _, _, heq, _, hzero, hdu, huniq⟩ :=
    exists_holomorphic_solution_of_coefficient_majorant s a hsa hs0 c U hU ha R hR A hA hc hbound
  have hneigh : U ×ˢ ball (0 : W) R ∈ 𝓝 (a, (0 : W)) :=
    (hU.prod isOpen_ball).mem_nhds ⟨ha, mem_ball_self hR⟩
  obtain ⟨hq, hB⟩ := holomorphic_nonlinear_and_factor c U hU R hR A hA hc hbound
  let f : P × W → W := fun z => z.2 + nonlinearSeries c z - s z.1
  have hfOn : ContDiffOn ℂ ∞ f (U ×ˢ ball 0 R) :=
    (contDiffOn_snd.add hq).sub
      (hs.comp contDiffOn_fst (prod_subset_preimage_fst U (ball 0 R)))
  have hf : ∀ᶠ z in 𝓝 (a, (0 : W)), ContDiffAt ℂ ∞ f z := by
    filter_upwards [hneigh] with z hz
    exact hfOn.contDiffAt ((hU.prod isOpen_ball).mem_nhds hz)
  have hdq := nonlinear_series_first_derivative_zero c U hU R hR A hA hc hbound a ha
  have hdf : fderiv ℂ f (a, 0) = ContinuousLinearMap.snd ℂ P W -
      fderiv ℂ s a ∘L ContinuousLinearMap.fst ℂ P W := by
    have hd := (hasFDerivAt_snd.add hdq).sub
      ((hsa.differentiableAt (by simp)).hasFDerivAt.comp (a, (0 : W)) hasFDerivAt_fst)
    rw [show Prod.snd + nonlinearSeries c - s ∘ Prod.fst = f by rfl] at hd
    simpa using hd.fderiv
  have hn : (fderiv ℂ f (a, 0) ∘L ContinuousLinearMap.inr ℂ P W).IsInvertible := by
    have hni : fderiv ℂ f (a, 0) ∘L ContinuousLinearMap.inr ℂ P W =
        ContinuousLinearMap.id ℂ W := by
      rw [hdf]
      ext v
      simp
    rw [hni]
    exact ⟨ContinuousLinearEquiv.refl ℂ W, rfl⟩
  have hfeq : ∀ᶠ x in 𝓝 a, f (x, u x) = f (a, 0) := by
    filter_upwards [heq] with x hx
    simpa [f, hs0, nonlinear_series_zero, sub_eq_zero] using hx
  have hfuniq : ∀ᶠ z in 𝓝 (a, (0 : W)), f z = f (a, 0) ↔ u z.1 = z.2 := by
    filter_upwards [huniq] with z hz
    simpa [f, hs0, nonlinear_series_zero, sub_eq_zero] using hz
  have hunear := eventually_contDiff_implicit_solution f a 0 u hf hu.continuousAt hu0 hn hfeq hfuniq
  let B : P → W →L[ℂ] W := fun x => nonlinearOperatorFactor c (x, u x)
  have hmap : Tendsto (fun x => (x, u x)) (𝓝 a) (𝓝 (a, (0 : W))) := by
    simpa only [hu0, id_eq] using (continuousAt_id.prodMk hu.continuousAt).tendsto
  have hBnear : ∀ᶠ x in 𝓝 a, ContDiffAt ℂ ∞ B x := by
    filter_upwards [hunear, hmap.eventually hneigh] with x hux hx
    exact (hB.contDiffAt ((hU.prod isOpen_ball).mem_nhds hx)).comp x
      (contDiffAt_id.prodMk hux)
  refine ⟨u, B, hunear.and hBnear, hu0, ?_, heq, ?_, ?_, hdu, huniq⟩
  · simp only [B, hu0, nonlinear_operator_factor_zero]
  · filter_upwards [heq, hmap.eventually hneigh] with x hx hdom
    rw [nonlinear_series_factorization c U R hR A hA hbound x hdom.1 (u x)
      (mem_ball_zero_iff.mp hdom.2).le] at hx
    exact hx
  · filter_upwards [hzero] with x hx
    refine ⟨hx.1, fun hsx => ?_⟩
    simp only [B, hx.1.mpr hsx, nonlinear_operator_factor_zero]

end OperatorFactor

end Ueda

end Component_AnalyticFactorization

/- Component: AnalyticTail.lean -/
section Component_AnalyticTail

/-!
# Holomorphic factors for actual infinite tails

Currying retains an arbitrary number `d` of normal variables. The tail is
an actual convergent sum and equals a holomorphic `d`-multilinear map
evaluated on those variables. Thus its order is not merely a claim about
formal symbols or derivatives at a single point.
-/

open scoped Topology ContDiff
open Set Filter Metric

namespace Ueda

variable {P W G : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- Isometrically retain the final `d` slots of an `(n+d)`-linear map. -/
@[expose] public noncomputable def tailCurryEquiv (n d : ℕ) :
    (W [×(n + d)]→L[ℂ] G) ≃ₗᵢ[ℂ]
      (W [×n]→L[ℂ] (W [×d]→L[ℂ] G)) :=
  (ContinuousMultilinearMap.domDomCongrₗᵢ ℂ W G
    (@finSumFinEquiv n d).symm).trans
      (ContinuousMultilinearMap.currySumEquiv ℂ (Fin n) (Fin d) W G)

public theorem tailCurryEquiv_diagonal (n d : ℕ)
    (c : W [×(n + d)]→L[ℂ] G) (u : W) :
    tailCurryEquiv (W := W) (G := G) n d c (fun _ => u) (fun _ => u) = c (fun _ => u) := by
  change c (fun i => Sum.elim (fun _ => u) (fun _ => u)
    (finSumFinEquiv.symm i)) = c (fun _ => u)
  congr 1
  funext i
  cases finSumFinEquiv.symm i <;> rfl

/-- Coefficients of the actual multilinear tail factor. -/
@[expose] public noncomputable def tailFactorCoefficient
    (d : ℕ) (c : ∀ n, P → W [×(n + d)]→L[ℂ] G) (n : ℕ) (x : P) :
    W [×n]→L[ℂ] (W [×d]→L[ℂ] G) := tailCurryEquiv (W := W) (G := G) n d (c n x)

/-- The actual sum of the tail. -/
@[expose] public noncomputable def tailSeries
    (d : ℕ) (c : ∀ n, P → W [×(n + d)]→L[ℂ] G) (z : P × W) : G :=
  ∑' n, c n z.1 (fun _ => z.2)

/-- The actual `d`-multilinear factor, obtained by summing curried terms. -/
@[expose] public noncomputable def holomorphicTailFactor
    (d : ℕ) (c : ∀ n, P → W [×(n + d)]→L[ℂ] G)
    (z : P × W) : W [×d]→L[ℂ] G :=
  ∑' n, tailFactorCoefficient d c n z.1 (fun _ => z.2)

public theorem tailFactorCoefficient_norm
    (d : ℕ) (c : ∀ n, P → W [×(n + d)]→L[ℂ] G) (n : ℕ) (x : P) :
    ‖tailFactorCoefficient d c n x‖ = ‖c n x‖ :=
  (tailCurryEquiv (W := W) (G := G) n d).norm_map _

public theorem tailFactorCoefficient_diagonal
    (d : ℕ) (c : ∀ n, P → W [×(n + d)]→L[ℂ] G) (n : ℕ) (x : P) (u : W) :
    tailFactorCoefficient d c n x (fun _ => u) (fun _ => u) = c n x (fun _ => u) :=
  tailCurryEquiv_diagonal n d (c n x) u

/-- Removing finitely many powers preserves a summable majorant at a
strictly positive radius. -/
public theorem summable_tail_factor_majorant
    (d : ℕ) (A : ℕ → ℝ) (R : ℝ) (hR : 0 < R)
    (hA : Summable (fun n => A n * R ^ (n + d))) :
    Summable (fun n => A n * R ^ n) := by
  convert hA.div_const (R ^ d) using 1
  ext n
  rw [pow_add, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero d hR.ne')]

variable [CompleteSpace G]

/-- The tail and its retained-slot factor are actual jointly holomorphic
functions, with no analyticity hypothesis imposed on their sums. -/
public theorem holomorphic_tail_and_factor
    (d : ℕ) (c : ∀ n, P → W [×(n + d)]→L[ℂ] G)
    (U : Set P) (hU : IsOpen U) (R : ℝ) (hR : 0 < R)
    (A : ℕ → ℝ) (hA : Summable (fun n => A n * R ^ (n + d)))
    (hc : ∀ n, ContDiffOn ℂ ∞ (c n) U)
    (hbound : ∀ n x, x ∈ U → ‖c n x‖ ≤ A n) :
    ContDiffOn ℂ ∞ (tailSeries d c) (U ×ˢ ball 0 R) ∧
      ContDiffOn ℂ ∞ (holomorphicTailFactor d c) (U ×ˢ ball 0 R) := by
  constructor
  · exact holomorphic_diagonal_series (fun n => n + d) c U hU R A hA hc hbound
  · apply holomorphic_diagonal_series (fun n => n) (tailFactorCoefficient d c)
      U hU R A (summable_tail_factor_majorant d A R hR hA)
    · intro n
      let L : (W [×(n + d)]→L[ℂ] G) →L[ℂ]
          (W [×n]→L[ℂ] (W [×d]→L[ℂ] G)) :=
        { toLinearMap := (tailCurryEquiv (W := W) (G := G) n d).toLinearEquiv.toLinearMap
          cont := (tailCurryEquiv (W := W) (G := G) n d).continuous }
      have hL := ContinuousLinearMap.contDiff (𝕜 := ℂ)
        (E := W [×(n + d)]→L[ℂ] G)
        (F := W [×n]→L[ℂ] (W [×d]→L[ℂ] G)) (n := (∞ : ℕ∞ω)) L
      exact hL.comp_contDiffOn (hc n)
    · intro n x hx
      rw [tailFactorCoefficient_norm]
      exact hbound n x hx

/-- Exact factorization of the actual infinite tail by `d` normal variables. -/
public theorem actual_tail_factorization
    (d : ℕ) (c : ∀ n, P → W [×(n + d)]→L[ℂ] G)
    (U : Set P) (R : ℝ) (hR : 0 < R)
    (A : ℕ → ℝ) (hA : Summable (fun n => A n * R ^ (n + d)))
    (hbound : ∀ n x, x ∈ U → ‖c n x‖ ≤ A n)
    (x : P) (hx : x ∈ U) (u : W) (hu : ‖u‖ ≤ R) :
    tailSeries d c (x, u) = holomorphicTailFactor d c (x, u) (fun _ => u) := by
  have hs := summable_diagonal_series (fun n => n) (tailFactorCoefficient d c) U R A
    (summable_tail_factor_majorant d A R hR hA)
    (fun n y hy => by rw [tailFactorCoefficient_norm]; exact hbound n y hy) x hx u hu
  have heval := (ContinuousMultilinearMap.apply ℂ (fun _ : Fin d => W) G
    (fun _ => u)).map_tsum hs
  simpa only [ContinuousMultilinearMap.apply_apply, tailFactorCoefficient_diagonal,
    tailSeries, holomorphicTailFactor] using heval.symm

/-- The actual sum equals its finite truncation plus its actual tail. -/
public theorem actual_series_eq_truncation_add_tail
    (d : ℕ) (c : ∀ n, P → W [×n]→L[ℂ] G)
    (U : Set P) (R : ℝ) (A : ℕ → ℝ)
    (hA : Summable (fun n => A n * R ^ n))
    (hbound : ∀ n x, x ∈ U → ‖c n x‖ ≤ A n)
    (x : P) (hx : x ∈ U) (u : W) (hu : ‖u‖ ≤ R) :
    (∑' n, c n x (fun _ => u)) =
      (∑ n ∈ Finset.range d, c n x (fun _ => u)) +
        tailSeries d (fun n => c (n + d)) (x, u) := by
  exact ((summable_diagonal_series (fun n => n) c U R A hA hbound x hx u hu).sum_add_tsum_nat_add d).symm

/-- A retained `d`-linear factor is a finite sum of products of exactly `d`
normal coordinates, with actual coefficient functions. -/
public theorem multilinear_diagonal_basis_expansion
    {ι : Type} [Fintype ι] (d : ℕ) (b : Module.Basis ι ℂ W)
    (T : W [×d]→L[ℂ] G) (u : W) :
    T (fun _ => u) = ∑ w : Fin d → ι,
      (∏ j, b.repr u (w j)) • T (fun j => b (w j)) := by
  classical
  calc
    T (fun _ => u) = T (fun _ => ∑ i, b.repr u i • b i) := by
      simp only [b.sum_repr]
    _ = ∑ w : Fin d → ι, T (fun j => b.repr u (w j) • b (w j)) :=
      T.map_sum (fun _ i => b.repr u i • b i)
    _ = _ := Finset.sum_congr rfl (fun w _ =>
      T.map_smul_univ (fun j => b.repr u (w j)) (fun j => b (w j)))

/-- Evaluation of the tail factor on any fixed tuple of basis vectors is
holomorphic, so the finite-coordinate factorization has holomorphic
coefficients rather than arbitrary functions. -/
public theorem contDiffOn_tail_basis_coefficient
    {ι : Type} [Fintype ι] (d : ℕ) (b : Module.Basis ι ℂ W) (w : Fin d → ι)
    (c : ∀ n, P → W [×(n + d)]→L[ℂ] G)
    (U : Set P) (hU : IsOpen U) (R : ℝ) (hR : 0 < R)
    (A : ℕ → ℝ) (hA : Summable (fun n => A n * R ^ (n + d)))
    (hc : ∀ n, ContDiffOn ℂ ∞ (c n) U)
    (hbound : ∀ n x, x ∈ U → ‖c n x‖ ≤ A n) :
    ContDiffOn ℂ ∞ (fun z => holomorphicTailFactor d c z (fun j => b (w j)))
      (U ×ˢ ball 0 R) := by
  exact (ContinuousMultilinearMap.apply ℂ (fun _ : Fin d => W) G
    (fun j => b (w j))).contDiff.comp_contDiffOn
      (holomorphic_tail_and_factor d c U hU R hR A hA hc hbound).2

/-- The actual infinite tail is a finite sum of degree-`d` products of
normal coordinates. This is the exact identity used to put its germs in
the `d`th power of the defining ideal. -/
public theorem actual_tail_basis_expansion
    {ι : Type} [Fintype ι] (d : ℕ) (b : Module.Basis ι ℂ W)
    (c : ∀ n, P → W [×(n + d)]→L[ℂ] G)
    (U : Set P) (R : ℝ) (hR : 0 < R)
    (A : ℕ → ℝ) (hA : Summable (fun n => A n * R ^ (n + d)))
    (hbound : ∀ n x, x ∈ U → ‖c n x‖ ≤ A n)
    (x : P) (hx : x ∈ U) (u : W) (hu : ‖u‖ ≤ R) :
    tailSeries d c (x, u) = ∑ w : Fin d → ι,
      (∏ j, b.repr u (w j)) •
        holomorphicTailFactor d c (x, u) (fun j => b (w j)) := by
  rw [actual_tail_factorization d c U R hR A hA hbound x hx u hu]
  exact multilinear_diagonal_basis_expansion d b _ u

end Ueda

end Component_AnalyticTail

/- Component: PolynomialAnalyticRealization.lean -/
section Component_PolynomialAnalyticRealization

/-!
# Actual polynomial coefficients to holomorphic normalization

This module connects the modified Fischer norm on actual multivariate
polynomials to the actual analytic series and implicit solutions. All
coefficient regularity is stated on ordinary scalar coefficient functions.
No field assumes convergence, a holomorphic sum, or an implicit solution.
-/

open scoped Topology ContDiff
open Set Filter Metric

namespace Ueda

variable {P ι α : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
  [Fintype ι] [DecidableEq ι] [Fintype α]

/-- The vector evaluation of a polynomial family, using Euclidean norms. -/
@[expose] public noncomputable def vectorPolynomialEvaluation
    (p : α → MvPolynomial ι ℂ) (u : EuclideanSpace ℂ ι) : EuclideanSpace ℂ α :=
  WithLp.toLp 2 (fun o => MvPolynomial.eval (fun i => u i) (p o))

/-- The actual sum of the polynomial family. Its regularity is subsequently
proved from a scalar majorant and holomorphic scalar coefficient functions. -/
@[expose] public noncomputable def homogeneousPolynomialSeries
    (p : ℕ → P → α → MvPolynomial ι ℂ)
    (z : P × EuclideanSpace ℂ ι) : EuclideanSpace ℂ α :=
  ∑' n, vectorPolynomialEvaluation (p n z.1) z.2

/-- Canonical continuous multilinear representatives of the actual
polynomials, with the degrees indexed from `d`. -/
@[expose] public noncomputable def polynomialCMLFamily (d : ℕ)
    (p : ℕ → P → α → MvPolynomial ι ℂ) (n : ℕ) (x : P) :
    (EuclideanSpace ℂ ι) [×(n + d)]→L[ℂ] (EuclideanSpace ℂ α) :=
  polynomialContinuousMultilinear (n + d) (p n x)

public theorem polynomialCMLFamily_norm_le (d : ℕ)
    (p : ℕ → P → α → MvPolynomial ι ℂ) (n : ℕ) (x : P) :
    ‖polynomialCMLFamily d p n x‖ ≤ fischerNorm (n + d) (p n x) :=
  polynomialContinuousMultilinear_norm_le (n + d) (p n x)

public theorem polynomialCMLFamily_contDiffOn (d : ℕ)
    (p : ℕ → P → α → MvPolynomial ι ℂ) (n : ℕ) (U : Set P)
    (hc : ∀ o a, ContDiffOn ℂ ∞ (fun x => (p n x o).coeff a) U) :
    ContDiffOn ℂ ∞ (polynomialCMLFamily d p n) U :=
  contDiffOn_polynomialContinuousMultilinear (n + d) (p n) U hc

public theorem polynomialCMLFamily_diagonal (d : ℕ)
    (p : ℕ → P → α → MvPolynomial ι ℂ) (n : ℕ) (x : P)
    (hp : VectorHomogeneous (n + d) (p n x)) (u : EuclideanSpace ℂ ι) :
    polynomialCMLFamily d p n x (fun _ => u) = vectorPolynomialEvaluation (p n x) u := by
  ext o
  exact polynomialContinuousMultilinear_diagonal (n + d) (p n x) hp u o

/-- Equality of the actual polynomial sum and its multilinear realization. -/
public theorem polynomialSeries_eq_tailSeries (d : ℕ)
    (p : ℕ → P → α → MvPolynomial ι ℂ) (x : P)
    (hp : ∀ n, VectorHomogeneous (n + d) (p n x)) (u : EuclideanSpace ℂ ι) :
    homogeneousPolynomialSeries p (x, u) =
      tailSeries d (polynomialCMLFamily d p) (x, u) := by
  apply tsum_congr
  intro n
  exact (polynomialCMLFamily_diagonal d p n x (hp n) u).symm

/-- A normally bounded tail of actual homogeneous polynomials has an
actual holomorphic retained-slot factor of every prescribed order `d`. -/
public theorem exists_holomorphic_polynomial_tail_factor
    (d : ℕ) (p : ℕ → P → α → MvPolynomial ι ℂ)
    (U : Set P) (hU : IsOpen U) (R : ℝ) (hR : 0 < R)
    (A : ℕ → ℝ) (hA : Summable (fun n => A n * R ^ (n + d)))
    (hp : ∀ n x, x ∈ U → VectorHomogeneous (n + d) (p n x))
    (hc : ∀ n o a, ContDiffOn ℂ ∞ (fun x => (p n x o).coeff a) U)
    (hbound : ∀ n x, x ∈ U → fischerNorm (n + d) (p n x) ≤ A n) :
    ∃ H : P × EuclideanSpace ℂ ι →
        (EuclideanSpace ℂ ι) [×d]→L[ℂ] (EuclideanSpace ℂ α),
      ContDiffOn ℂ ∞ H (U ×ˢ ball 0 R) ∧
      ∀ x ∈ U, ∀ u : EuclideanSpace ℂ ι, ‖u‖ ≤ R →
        homogeneousPolynomialSeries p (x, u) = H (x, u) (fun _ => u) := by
  have hcb : ∀ n x, x ∈ U → ‖polynomialCMLFamily d p n x‖ ≤ A n :=
    fun n x hx => (polynomialCMLFamily_norm_le d p n x).trans (hbound n x hx)
  refine ⟨holomorphicTailFactor d (polynomialCMLFamily d p),
    (holomorphic_tail_and_factor d (polynomialCMLFamily d p) U hU R hR A hA
      (fun n => polynomialCMLFamily_contDiffOn d p n U (hc n)) hcb).2, ?_⟩
  intro x hx u hu
  rw [polynomialSeries_eq_tailSeries d p x (fun n => hp n x hx) u]
  exact actual_tail_factorization d (polynomialCMLFamily d p) U R hR A hA hcb x hx u hu

section Nonlinear

variable [CompleteSpace P]

/-- Actual homogeneous polynomial corrections, bounded in the exact
modified Fischer norm, produce actual holomorphic normalized coordinates
on an open neighborhood. The operator factor vanishes on the common zero
locus, enabling the algebraic preservation of the defining ideal. -/
public theorem exists_holomorphic_polynomial_normalization
    (s : P → EuclideanSpace ℂ ι) (a : P)
    (p : ℕ → P → ι → MvPolynomial ι ℂ)
    (U : Set P) (hU : IsOpen U) (ha : a ∈ U)
    (hs : ContDiffOn ℂ ∞ s U) (hs0 : s a = 0)
    (R : ℝ) (hR : 0 < R)
    (A : ℕ → ℝ) (hA : Summable (fun n => A n * R ^ (n + 2)))
    (hp : ∀ n x, x ∈ U → VectorHomogeneous (n + 2) (p n x))
    (hc : ∀ n o b, ContDiffOn ℂ ∞ (fun x => (p n x o).coeff b) U)
    (hbound : ∀ n x, x ∈ U → fischerNorm (n + 2) (p n x) ≤ A n) :
    ∃ (u : P → EuclideanSpace ℂ ι)
        (B : P → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι),
      (∀ᶠ x in 𝓝 a, ContDiffAt ℂ ∞ u x ∧ ContDiffAt ℂ ∞ B x) ∧
      u a = 0 ∧ B a = 0 ∧
      (∀ᶠ x in 𝓝 a, u x + homogeneousPolynomialSeries p (x, u x) = s x) ∧
      (∀ᶠ x in 𝓝 a, u x + B x (u x) = s x) ∧
      (∀ᶠ x in 𝓝 a, (u x = 0 ↔ s x = 0) ∧ (s x = 0 → B x = 0)) ∧
      HasFDerivAt u (fderiv ℂ s a) a ∧
      (∀ᶠ z in 𝓝 (a, (0 : EuclideanSpace ℂ ι)),
        z.2 + homogeneousPolynomialSeries p z = s z.1 ↔ u z.1 = z.2) := by
  have hcb : ∀ n x, x ∈ U → ‖polynomialCMLFamily 2 p n x‖ ≤ A n :=
    fun n x hx => (polynomialCMLFamily_norm_le 2 p n x).trans (hbound n x hx)
  obtain ⟨u, B, huB, hu0, hB0, heq, hfactor, hzero, hdu, huniq⟩ :=
    exists_holomorphic_solution_germ_of_coefficient_majorant s a (polynomialCMLFamily 2 p)
      U hU ha hs hs0 R hR A hA
      (fun n => polynomialCMLFamily_contDiffOn 2 p n U (hc n)) hcb
  have heval (x : P) (hx : x ∈ U) (v : EuclideanSpace ℂ ι) :
      homogeneousPolynomialSeries p (x, v) = nonlinearSeries (polynomialCMLFamily 2 p) (x, v) :=
    polynomialSeries_eq_tailSeries 2 p x (fun n => hp n x hx) v
  refine ⟨u, B, huB, hu0, hB0, ?_, hfactor, hzero, hdu, ?_⟩
  · filter_upwards [heq, hU.mem_nhds ha] with x hx hxU
    rwa [heval x hxU (u x)]
  · have hdom : U ×ˢ (Set.univ : Set (EuclideanSpace ℂ ι)) ∈
        𝓝 (a, (0 : EuclideanSpace ℂ ι)) :=
      (hU.prod isOpen_univ).mem_nhds ⟨ha, mem_univ _⟩
    filter_upwards [huniq, hdom] with z hz hzU
    rw [show homogeneousPolynomialSeries p z =
      nonlinearSeries (polynomialCMLFamily 2 p) z from heval z.1 hzU.1 z.2]
    exact hz

end Nonlinear

end Ueda

end Component_PolynomialAnalyticRealization

/- Component: AnalyticGermTail.lean -/
section Component_AnalyticGermTail

/-!
# Actual holomorphic tails lie in powers of the defining ideal

A holomorphic retained-slot factor has finitely many basis coefficients.
Its diagonal is therefore a finite sum of products of `d` normal-coordinate
functions. This module passes that exact identity to actual holomorphic
germs along a possibly singular center and proves ideal-power membership.
-/

open scoped Topology Manifold ContDiff BigOperators
open Set Filter

namespace Ueda

universe u v

variable {X : Type u} [TopologicalSpace X]
  {E H₀ : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace H₀] (I : ModelWithCorners ℂ E H₀) [ChartedSpace H₀ X]
  {W ι : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [Fintype ι]

noncomputable section

/-- The actual holomorphic germ of a finite-coordinate diagonal expression.
Every coefficient here is a genuine holomorphic function near the center. -/
@[expose] public def holomorphicMultilinearDiagonalGerm {S : Set X}
    (d : ℕ) (b : Module.Basis ι ℂ W)
    (H : X → W [×d]→L[ℂ] ℂ) (u : X → W)
    (hH : ∀ w : Fin d → ι, ∀ᶠ x in 𝓝ˢ S,
      ContMDiffAt I 𝓘(ℂ) ∞ (fun y => H y (fun j => b (w j))) x)
    (hu : ∀ i, ∀ᶠ x in 𝓝ˢ S,
      ContMDiffAt I 𝓘(ℂ) ∞ (fun y => b.repr (u y) i) x) :
    HolomorphicAlong I S :=
  ∑ w : Fin d → ι,
    (∏ j, HolomorphicAlong.ofFun I (fun x => b.repr (u x) (w j)) (hu (w j))) *
      HolomorphicAlong.ofFun I (fun x => H x (fun j => b (w j))) (hH w)

/-- The germ defined by the finite expression is exactly the germ of the
actual diagonal evaluation, not a separately stipulated formal series. -/
public theorem holomorphicMultilinearDiagonalGerm_val {S : Set X}
    (d : ℕ) (b : Module.Basis ι ℂ W)
    (H : X → W [×d]→L[ℂ] ℂ) (u : X → W)
    (hH : ∀ w : Fin d → ι, ∀ᶠ x in 𝓝ˢ S,
      ContMDiffAt I 𝓘(ℂ) ∞ (fun y => H y (fun j => b (w j))) x)
    (hu : ∀ i, ∀ᶠ x in 𝓝ˢ S,
      ContMDiffAt I 𝓘(ℂ) ∞ (fun y => b.repr (u y) i) x) :
    (holomorphicMultilinearDiagonalGerm I d b H u hH hu).val =
      ((fun x => H x (fun _ => u x)) : Germ (𝓝ˢ S) ℂ) := by
  classical
  have hfun : (fun x => H x (fun _ => u x)) =
      ∑ w : Fin d → ι,
        (∏ j, (fun x => b.repr (u x) (w j))) *
          (fun x => H x (fun j => b (w j))) := by
    funext x
    simp only [Finset.sum_apply, Finset.prod_apply, Pi.mul_apply]
    simpa only [smul_eq_mul] using multilinear_diagonal_basis_expansion d b (H x) (u x)
  change (holomorphicAlongSubring I S).subtype
    (holomorphicMultilinearDiagonalGerm I d b H u hH hu) = _
  rw [hfun]
  simp only [holomorphicMultilinearDiagonalGerm, map_sum, map_mul, map_prod]
  change (∑ w : Fin d → ι,
      (∏ j, (Germ.coeRingHom (R := ℂ) (𝓝ˢ S)) (fun x => b.repr (u x) (w j))) *
        (Germ.coeRingHom (R := ℂ) (𝓝ˢ S)) (fun x => H x (fun j => b (w j)))) =
    (Germ.coeRingHom (R := ℂ) (𝓝ˢ S))
      (∑ w : Fin d → ι,
        (∏ j, (fun x => b.repr (u x) (w j))) *
          (fun x => H x (fun j => b (w j))))
  simp only [map_sum, map_mul, map_prod]

/-- If the normal coordinates vanish on the center, the actual diagonal
germ lies in the `d`th power of its actual vanishing ideal. -/
public theorem holomorphicMultilinearDiagonalGerm_mem_pow {S : Set X}
    (d : ℕ) (b : Module.Basis ι ℂ W)
    (H : X → W [×d]→L[ℂ] ℂ) (u : X → W)
    (hH : ∀ w : Fin d → ι, ∀ᶠ x in 𝓝ˢ S,
      ContMDiffAt I 𝓘(ℂ) ∞ (fun y => H y (fun j => b (w j))) x)
    (hu : ∀ i, ∀ᶠ x in 𝓝ˢ S,
      ContMDiffAt I 𝓘(ℂ) ∞ (fun y => b.repr (u y) i) x)
    (hu0 : ∀ x ∈ S, u x = 0) :
    holomorphicMultilinearDiagonalGerm I d b H u hH hu ∈
      holomorphicVanishingIdeal I S ^ d := by
  classical
  have hcoord (i : ι) : HolomorphicAlong.ofFun I
      (fun x => b.repr (u x) i) (hu i) ∈ holomorphicVanishingIdeal I S := by
    rw [mem_holomorphicVanishingIdeal]
    intro x hx
    change b.repr (u x) i = 0
    simp [hu0 x hx]
  apply Ideal.sum_mem
  intro w hw
  apply Ideal.mul_mem_right
  have hp := Ideal.prod_mem_prod (s := Finset.univ)
    (I := fun _ : Fin d => holomorphicVanishingIdeal I S)
    (x := fun j => HolomorphicAlong.ofFun I
      (fun x => b.repr (u x) (w j)) (hu (w j)))
    (fun j _ => hcoord (w j))
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hp

/-- Any genuine holomorphic germ represented by the actual diagonal has
the proved ideal order. This is the transfer used for convergent tails. -/
public theorem actual_multilinear_diagonal_germ_mem_pow {S : Set X}
    (d : ℕ) (b : Module.Basis ι ℂ W)
    (H : X → W [×d]→L[ℂ] ℂ) (u : X → W)
    (hH : ∀ w : Fin d → ι, ∀ᶠ x in 𝓝ˢ S,
      ContMDiffAt I 𝓘(ℂ) ∞ (fun y => H y (fun j => b (w j))) x)
    (hu : ∀ i, ∀ᶠ x in 𝓝ˢ S,
      ContMDiffAt I 𝓘(ℂ) ∞ (fun y => b.repr (u y) i) x)
    (hu0 : ∀ x ∈ S, u x = 0)
    (f : HolomorphicAlong I S)
    (hf : f.val = ((fun x => H x (fun _ => u x)) : Germ (𝓝ˢ S) ℂ)) :
    f ∈ holomorphicVanishingIdeal I S ^ d := by
  have heq : f = holomorphicMultilinearDiagonalGerm I d b H u hH hu := by
    apply Subtype.ext
    exact hf.trans (holomorphicMultilinearDiagonalGerm_val I d b H u hH hu).symm
  rw [heq]
  exact holomorphicMultilinearDiagonalGerm_mem_pow I d b H u hH hu hu0

end

end Ueda

end Component_AnalyticGermTail

/- Component: ConvergentJetCompatibility.lean -/
section Component_ConvergentJetCompatibility

/-!
# Actual convergent completions have the canonical finite jet

The finite prefix consists of actual homogeneous polynomial coefficient
functions, passed to the actual holomorphic germ rings. The remaining
analytic interface is an equality with the holomorphic retained-slot
factor constructed in `AnalyticTail`; no ideal-order or jet-agreement
assertion is supplied as a hypothesis. Order is proved from the finite
multilinear basis expansion, then the proved uniqueness of the inverse in
the finite quotient identifies the canonical jet.
-/

open scoped Topology Manifold ContDiff BigOperators
open Set Filter Theorem38

namespace Ueda

variable {X E H₀ J ι W : Type} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H₀]
  (I : ModelWithCorners ℂ E H₀) [ChartedSpace H₀ X]
  [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  (S : J → Set X)
  (T : ∀ j k, Matrix ι ι (HolomorphicAlong I (S j ∩ S k)))

noncomputable section

variable (p : J → ℕ → ι → X → MvPolynomial ι ℂ)
  (hc : ∀ j q i a, ∀ᶠ x in 𝓝ˢ (S j),
    ContMDiffAt I 𝓘(ℂ) ∞ (fun y => (p j q i y).coeff a) x)

/-- The actual polynomial with germ coefficients retained through degree `ν`. -/
@[expose] public def convergentPrefixPolynomial (ν : ℕ) (j : J) (i : ι) :
    MvPolynomial ι (HolomorphicAlong I (S j)) :=
  ∑ q ∈ Finset.Icc 2 ν, homogeneousGermPolynomial I q (p j q i) (hc j q i)

/-- The same prefix in the finite-word representation used by the checked
nilpotent inverse and obstruction induction. -/
@[expose] public def convergentPrefixWords (ν : ℕ) :
    LocalPolynomial (holomorphicRingCover I S T) :=
  fun j i => polynomialWords (convergentPrefixPolynomial I S p hc ν j i)

public theorem convergentPrefixWords_nonlinear (ν : ℕ) :
    NonlinearPrefix (holomorphicRingCover I S T)
      (convergentPrefixWords I S T p hc ν) := by
  intro j i
  apply polynomialWords_min_degree
  intro a ha
  change 2 ≤ a.degree
  by_contra hn
  have hlt : a.degree < 2 := Nat.lt_of_not_ge hn
  have hzero : (convergentPrefixPolynomial I S p hc ν j i).coeff a = 0 := by
    rw [convergentPrefixPolynomial, MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero
    intro q hq
    rw [homogeneousGermPolynomial_coeff]
    exact ite_eq_right (ne_of_lt (hlt.trans_le (Finset.mem_Icc.mp hq).1))
  exact (MvPolynomial.mem_support_iff.mp ha) hzero

variable (b : Module.Basis ι ℂ W) (u : J → X → W)
  (hu : ∀ j i, ∀ᶠ x in 𝓝ˢ (S j),
    ContMDiffAt I 𝓘(ℂ) ∞ (fun y => b.repr (u j y) i) x)

/-- The actual local defining-function germs of a holomorphic coordinate
family in a fixed normal frame. -/
@[expose] public def convergentCoordinateSystem :
    LocalSystem (holomorphicRingCover I S T) :=
  fun j i => HolomorphicAlong.ofFun I (fun x => b.repr (u j x) i) (hu j i)

set_option backward.isDefEq.respectTransparency false in
public theorem convergentCoordinateSystem_inIdeal
    (hu0 : ∀ j x, x ∈ S j → u j x = 0) :
    InIdeal (holomorphicRingCover I S T)
      (convergentCoordinateSystem I S T b u hu) := by
  intro j i
  change HolomorphicAlong.ofFun I (fun x => b.repr (u j x) i) (hu j i) ∈
    holomorphicVanishingIdeal I (S j)
  rw [mem_holomorphicVanishingIdeal]
  intro x hx
  change b.repr (u j x) i = 0
  simp [hu0 j x hx]

set_option backward.isDefEq.respectTransparency false in
/-- The finite prefix used by the formal inverse evaluates to the germ of
the actual finite polynomial sum, with no identification by assumption. -/
public theorem convergentPrefixWords_eval_val (ν : ℕ)
    (hhom : ∀ j q i x a, a.degree ≠ q → (p j q i x).coeff a = 0)
    (j : J) (i : ι) :
    (polynomialValue (convergentPrefixWords I S T p hc ν j i)
      (convergentCoordinateSystem I S T b u hu j)).val =
        ((fun x => ∑ q ∈ Finset.Icc 2 ν,
          MvPolynomial.eval (fun l => b.repr (u j x) l) (p j q i x)) :
            Germ (𝓝ˢ (S j)) ℂ) := by
  rw [convergentPrefixWords, polynomialWords_eval]
  change (holomorphicAlongSubring I (S j)).subtype
    (MvPolynomial.eval (convergentCoordinateSystem I S T b u hu j)
      (convergentPrefixPolynomial I S p hc ν j i)) = _
  simp only [convergentPrefixPolynomial, MvPolynomial.eval_sum, map_sum]
  have he (q : ℕ) :
      (holomorphicAlongSubring I (S j)).subtype
        (MvPolynomial.eval (convergentCoordinateSystem I S T b u hu j)
          (homogeneousGermPolynomial I q (p j q i) (hc j q i))) =
        ((fun x => MvPolynomial.eval (fun l => b.repr (u j x) l) (p j q i x)) :
          Germ (𝓝ˢ (S j)) ℂ) :=
    homogeneousGermPolynomial_eval_val I q (p j q i) (hhom j q i)
      (hc j q i) (fun l x => b.repr (u j x) l) (hu j)
  simp_rw [he]
  change (∑ q ∈ Finset.Icc 2 ν, (Germ.coeRingHom (R := ℂ) (𝓝ˢ (S j)))
      (fun x => MvPolynomial.eval (fun l => b.repr (u j x) l) (p j q i x))) =
    (Germ.coeRingHom (R := ℂ) (𝓝ˢ (S j)))
      (fun x => ∑ q ∈ Finset.Icc 2 ν,
        MvPolynomial.eval (fun l => b.repr (u j x) l) (p j q i x))
  rw [show (fun x => ∑ q ∈ Finset.Icc 2 ν,
      MvPolynomial.eval (fun l => b.repr (u j x) l) (p j q i x)) =
    ∑ q ∈ Finset.Icc 2 ν,
      (fun x => MvPolynomial.eval (fun l => b.repr (u j x) l) (p j q i x)) by
        ext x; simp only [Finset.sum_apply]]
  rw [map_sum]

variable (ν : ℕ)
  (H : J → ι → X → W [×(ν + 1)]→L[ℂ] ℂ)
  (hH : ∀ j i (w : Fin (ν + 1) → ι), ∀ᶠ x in 𝓝ˢ (S j),
    ContMDiffAt I 𝓘(ℂ) ∞ (fun y => H j i y (fun k => b (w k))) x)
  (hu0 : ∀ j x, x ∈ S j → u j x = 0)
  (s : LocalSystem (holomorphicRingCover I S T))
  (sfun : J → ι → X → ℂ)
  (hsfun : ∀ j i, (s j i).val = (sfun j i : Germ (𝓝ˢ (S j)) ℂ))
  (hhom : ∀ j q i x a, a.degree ≠ q → (p j q i x).coeff a = 0)
  (heq : ∀ j i, ∀ᶠ x in 𝓝ˢ (S j),
    b.repr (u j x) i +
        (∑ q ∈ Finset.Icc 2 ν,
          MvPolynomial.eval (fun l => b.repr (u j x) l) (p j q i x)) +
        H j i x (fun _ => u j x) = sfun j i x)

include hc hH hu0 hsfun hhom heq

set_option backward.isDefEq.respectTransparency false in
/-- An actual convergent completion satisfies the finite inverse equation
modulo `I^(ν+1)`. Its tail order is proved here from the actual holomorphic
multilinear factor, not supplied as an input. -/
public theorem convergent_completion_solves_inverse_mod :
    SolvesInverseMod (holomorphicRingCover I S T) ν
      (convergentPrefixWords I S T p hc ν)
      (convergentCoordinateSystem I S T b u hu) s := by
  intro j i
  change (convergentCoordinateSystem I S T b u hu j i +
    polynomialValue (convergentPrefixWords I S T p hc ν j i)
      (convergentCoordinateSystem I S T b u hu j) - s j i) ∈
        holomorphicVanishingIdeal I (S j) ^ (ν + 1)
  have hval :
      (s j i - ((convergentCoordinateSystem I S T b u hu) j i +
        polynomialValue (convergentPrefixWords I S T p hc ν j i)
          (convergentCoordinateSystem I S T b u hu j))).val =
        ((fun x => H j i x (fun _ => u j x)) : Germ (𝓝ˢ (S j)) ℂ) := by
    change (holomorphicAlongSubring I (S j)).subtype
      (s j i - ((convergentCoordinateSystem I S T b u hu) j i +
        polynomialValue (convergentPrefixWords I S T p hc ν j i)
          (convergentCoordinateSystem I S T b u hu j))) = _
    simp only [map_sub, map_add]
    change (s j i).val - ((convergentCoordinateSystem I S T b u hu j i).val +
      (polynomialValue (convergentPrefixWords I S T p hc ν j i)
        (convergentCoordinateSystem I S T b u hu j)).val) = _
    rw [hsfun j i, convergentPrefixWords_eval_val I S T p hc b u hu ν hhom j i]
    change ((fun x => sfun j i x - (b.repr (u j x) i +
      ∑ q ∈ Finset.Icc 2 ν,
        MvPolynomial.eval (fun l => b.repr (u j x) l) (p j q i x))) :
          Germ (𝓝ˢ (S j)) ℂ) = _
    apply Germ.coe_eq.mpr
    filter_upwards [heq j i] with x hx
    rw [← hx]
    ring
  have hmem := actual_multilinear_diagonal_germ_mem_pow I (ν + 1) b
    (H j i) (u j) (hH j i) (hu j) (hu0 j) _ hval
  simpa only [neg_sub, Pi.add_apply, Eval] using
    (holomorphicVanishingIdeal I (S j) ^ (ν + 1)).neg_mem hmem

/-- The finite jet of the actual completion is the canonical inverse of
the finite prefix. Higher terms of the convergent completion are arbitrary. -/
public theorem convergent_completion_has_canonical_jet
    (hs : InIdeal (holomorphicRingCover I S T) s) :
    canonicalJetInverse (holomorphicRingCover I S T) ν
      (convergentPrefixWords I S T p hc ν)
      (convergentPrefixWords_nonlinear I S T p hc ν) s hs =
        projectSystem (holomorphicRingCover I S T) ν
          (convergentCoordinateSystem I S T b u hu) := by
  apply canonical_jet_agrees_of_mod
  · exact convergentCoordinateSystem_inIdeal I S T b u hu hu0
  · exact convergent_completion_solves_inverse_mod I S T p hc b u hu ν
      H hH hu0 s sfun hsfun hhom heq

/-- Any type retained by the canonical finite inverse is a type of the
actual holomorphic completion. -/
public theorem convergent_completion_has_type
    (hs : InIdeal (holomorphicRingCover I S T) s)
    (m : ℕ) (hm : m ≤ ν)
    (ht : HasType (quotientRingCover (holomorphicRingCover I S T) ν) m
      (canonicalJetInverse (holomorphicRingCover I S T) ν
        (convergentPrefixWords I S T p hc ν)
        (convergentPrefixWords_nonlinear I S T p hc ν) s hs)) :
    HasType (holomorphicRingCover I S T) m
      (convergentCoordinateSystem I S T b u hu) := by
  apply actual_type_of_canonical_jet (holomorphicRingCover I S T) ν m hm
    (convergentPrefixWords I S T p hc ν)
    (convergentPrefixWords_nonlinear I S T p hc ν) s
    (convergentCoordinateSystem I S T b u hu) hs
    (convergentCoordinateSystem_inIdeal I S T b u hu hu0)
    (convergent_completion_solves_inverse_mod I S T p hc b u hu ν
      H hH hu0 s sfun hsfun hhom heq) ht

/-- Two actual holomorphic completions with the same finite polynomial
prefix have the same finite jet and the same retained type, even when all
of their higher analytic coefficients differ. This is the independence
needed when the induction changes or truncates the higher completion. -/
public theorem convergent_completions_same_prefix
    (hs : InIdeal (holomorphicRingCover I S T) s)
    (v : J → X → W)
    (hv : ∀ j i, ∀ᶠ x in 𝓝ˢ (S j),
      ContMDiffAt I 𝓘(ℂ) ∞ (fun y => b.repr (v j y) i) x)
    (K : J → ι → X → W [×(ν + 1)]→L[ℂ] ℂ)
    (hK : ∀ j i (w : Fin (ν + 1) → ι), ∀ᶠ x in 𝓝ˢ (S j),
      ContMDiffAt I 𝓘(ℂ) ∞ (fun y => K j i y (fun k => b (w k))) x)
    (hv0 : ∀ j x, x ∈ S j → v j x = 0)
    (hveq : ∀ j i, ∀ᶠ x in 𝓝ˢ (S j),
      b.repr (v j x) i +
          (∑ q ∈ Finset.Icc 2 ν,
            MvPolynomial.eval (fun l => b.repr (v j x) l) (p j q i x)) +
          K j i x (fun _ => v j x) = sfun j i x) :
    Agree (holomorphicRingCover I S T) (ν + 1)
      (convergentCoordinateSystem I S T b u hu)
      (convergentCoordinateSystem I S T b v hv) ∧
    ∀ m ≤ ν,
      (HasType (holomorphicRingCover I S T) m
        (convergentCoordinateSystem I S T b u hu) ↔
       HasType (holomorphicRingCover I S T) m
        (convergentCoordinateSystem I S T b v hv)) := by
  have hx := convergent_completion_has_canonical_jet I S T p hc b u hu ν
    H hH hu0 s sfun hsfun hhom heq hs
  have hy := convergent_completion_has_canonical_jet I S T p hc b v hv ν
    K hK hv0 s sfun hsfun hhom hveq hs
  have hproj := hx.symm.trans hy
  have hagree : Agree (holomorphicRingCover I S T) (ν + 1)
      (convergentCoordinateSystem I S T b u hu)
      (convergentCoordinateSystem I S T b v hv) := by
    intro j i
    exact Ideal.Quotient.eq.mp (congrArg (fun z => z j i) hproj)
  refine ⟨hagree, ?_⟩
  intro m hm
  have hlow : Agree (holomorphicRingCover I S T) (m + 1)
      (convergentCoordinateSystem I S T b u hu)
      (convergentCoordinateSystem I S T b v hv) := by
    intro j i
    exact Ideal.pow_le_pow_right (Nat.add_le_add_right hm 1) (hagree j i)
  constructor
  · intro ht
    exact hasType_of_agree (holomorphicRingCover I S T) m _ _ ht
      (agree_symm (holomorphicRingCover I S T) hlow)
  · intro ht
    exact hasType_of_agree (holomorphicRingCover I S T) m _ _ ht hlow

/-- In particular, replacing every term above the retained prefix by zero
preserves its finite jet and every retained type. The finite inverse is an
actual holomorphic solution of the displayed truncated equation. -/
public theorem convergent_completion_agrees_with_finite_truncation
    (hs : InIdeal (holomorphicRingCover I S T) s)
    (v : J → X → W)
    (hv : ∀ j i, ∀ᶠ x in 𝓝ˢ (S j),
      ContMDiffAt I 𝓘(ℂ) ∞ (fun y => b.repr (v j y) i) x)
    (hv0 : ∀ j x, x ∈ S j → v j x = 0)
    (hvfinite : ∀ j i, ∀ᶠ x in 𝓝ˢ (S j),
      b.repr (v j x) i +
          (∑ q ∈ Finset.Icc 2 ν,
            MvPolynomial.eval (fun l => b.repr (v j x) l) (p j q i x)) = sfun j i x) :
    Agree (holomorphicRingCover I S T) (ν + 1)
      (convergentCoordinateSystem I S T b u hu)
      (convergentCoordinateSystem I S T b v hv) ∧
    ∀ m ≤ ν,
      (HasType (holomorphicRingCover I S T) m
        (convergentCoordinateSystem I S T b u hu) ↔
       HasType (holomorphicRingCover I S T) m
        (convergentCoordinateSystem I S T b v hv)) := by
  apply convergent_completions_same_prefix I S T p hc b u hu ν
    H hH hu0 s sfun hsfun hhom heq hs v hv (fun _ _ _ => 0)
  · intro j i w
    exact .of_forall (fun _ => contMDiffAt_const)
  · exact hv0
  · intro j i
    simpa only [ContinuousMultilinearMap.zero_apply, add_zero] using hvfinite j i

end

end Ueda

end Component_ConvergentJetCompatibility

/- Component: ConvergentPolynomialJets.lean -/
section Component_ConvergentPolynomialJets

/-!
# One actual normalized solution and all its finite jets

The center used here is the full set `S ∩ V` in a local ambient complex
chart. Its vanishing ideal is not replaced by the maximal ideal at the
base point. The same actual solution is used at every finite degree.
-/

open scoped Topology Manifold ContDiff BigOperators
open Set Filter Metric

namespace Ueda

set_option maxHeartbeats 800000

variable {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
  [Fintype ι] [DecidableEq ι]

/-- Reindex nonlinear coefficients by their actual degrees, inserting
literal zero polynomials in degrees zero and one. -/
@[expose] public noncomputable def fullPolynomialCoefficients
    (p : ℕ → P → ι → MvPolynomial ι ℂ) (q : ℕ) (x : P) (i : ι) :
    MvPolynomial ι ℂ := if 2 ≤ q then p (q - 2) x i else 0

public theorem fullPolynomialCoefficients_degree
    (p : ℕ → P → ι → MvPolynomial ι ℂ)
    (hp : ∀ n x, VectorHomogeneous (n + 2) (p n x))
    (q : ℕ) (x : P) (i : ι) (a : ι →₀ ℕ) (ha : a.degree ≠ q) :
    (fullPolynomialCoefficients p q x i).coeff a = 0 := by
  by_cases hq : 2 ≤ q
  · simp only [fullPolynomialCoefficients, ite_eq_left hq]
    by_contra hn
    have h := hp (q - 2) x i a hn
    exact ha (h.trans (Nat.sub_add_cancel hq))
  · simp [fullPolynomialCoefficients, hq]

public theorem fullPolynomialCoefficients_contDiffOn
    (p : ℕ → P → ι → MvPolynomial ι ℂ) (U : Set P)
    (hc : ∀ n i a, ContDiffOn ℂ ∞ (fun x => (p n x i).coeff a) U)
    (q : ℕ) (i : ι) (a : ι →₀ ℕ) :
    ContDiffOn ℂ ∞ (fun x => (fullPolynomialCoefficients p q x i).coeff a) U := by
  by_cases hq : 2 ≤ q
  · simpa only [fullPolynomialCoefficients, ite_eq_left hq] using hc (q - 2) i a
  · simpa [fullPolynomialCoefficients, hq] using
      (contDiffOn_const : ContDiffOn ℂ ∞ (fun _ : P => (0 : ℂ)) U)

/-- A finite degree prefix is precisely the corresponding finite partial sum. -/
public theorem fullPolynomial_prefix_sum
    (p : ℕ → P → ι → MvPolynomial ι ℂ) (m : ℕ) (x : P) (i : ι)
    (z : ι → ℂ) :
    (∑ q ∈ Finset.Icc 2 (m + 1),
      MvPolynomial.eval z (fullPolynomialCoefficients p q x i)) =
        ∑ n ∈ Finset.range m, MvPolynomial.eval z (p n x i) := by
  apply Finset.sum_bij (fun q _ => q - 2)
  · intro q hq
    have h := Finset.mem_Icc.mp hq
    apply Finset.mem_range.mpr
    omega
  · intro q hq r hr hqr
    have hq' := Finset.mem_Icc.mp hq
    have hr' := Finset.mem_Icc.mp hr
    omega
  · intro n hn
    refine ⟨n + 2, ?_, by omega⟩
    have hn' := Finset.mem_range.mp hn
    apply Finset.mem_Icc.mpr
    omega
  · intro q hq
    simp only [fullPolynomialCoefficients, ite_eq_left (Finset.mem_Icc.mp hq).1]

/-- The actual vector polynomial evaluation series is summable on the
closed majorant ball. -/
public theorem summable_polynomial_evaluations
    (p : ℕ → P → ι → MvPolynomial ι ℂ) (U : Set P) (R : ℝ)
    (A : ℕ → ℝ) (hA : Summable (fun n => A n * R ^ (n + 2)))
    (hp : ∀ n x, VectorHomogeneous (n + 2) (p n x))
    (hbound : ∀ n x, x ∈ U → fischerNorm (n + 2) (p n x) ≤ A n)
    (x : P) (hx : x ∈ U) (z : EuclideanSpace ℂ ι) (hz : ‖z‖ ≤ R) :
    Summable (fun n => vectorPolynomialEvaluation (p n x) z) := by
  have h := summable_diagonal_series (fun n => n + 2) (polynomialCMLFamily 2 p)
    U R A hA
    (fun n y hy => (polynomialCMLFamily_norm_le 2 p n y).trans (hbound n y hy)) x hx z hz
  exact h.congr (fun n => polynomialCMLFamily_diagonal 2 p n x (hp n x) z)

/-- The exact actual sum splits into a finite prefix and its actual tail. -/
public theorem polynomialSeries_split
    (p : ℕ → P → ι → MvPolynomial ι ℂ) (m : ℕ) (x : P) (z : EuclideanSpace ℂ ι)
    (h : Summable (fun n => vectorPolynomialEvaluation (p n x) z)) :
    homogeneousPolynomialSeries p (x, z) =
      (∑ n ∈ Finset.range m, vectorPolynomialEvaluation (p n x) z) +
        homogeneousPolynomialSeries (fun n => p (n + m)) (x, z) :=
  (h.sum_add_tsum_nat_add m).symm

/-- Complex-smooth functions on an open ambient neighborhood give genuine
holomorphic germs along the full center patch. -/
public theorem contDiffOn_holomorphic_near_patch
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (S V : Set P) (hV : IsOpen V) (f : P → F) (hf : ContDiffOn ℂ ∞ f V) :
    ∀ᶠ x in 𝓝ˢ (S ∩ V), ContMDiffAt 𝓘(ℂ, P) 𝓘(ℂ, F) ∞ f x := by
  have hneigh : V ∈ 𝓝ˢ (S ∩ V) :=
    mem_nhdsSet_iff_forall.mpr (fun x hx => hV.mem_nhds hx.2)
  filter_upwards [hneigh] with x hx
  exact (hf.contDiffAt (hV.mem_nhds hx)).contMDiffAt

@[expose] public noncomputable def normalEuclideanBasis :
    Module.Basis ι ℂ (EuclideanSpace ℂ ι) := (EuclideanSpace.basisFun ι ℂ).toBasis

@[simp] public theorem normalEuclideanBasis_repr (z : EuclideanSpace ℂ ι) (i : ι) :
    (normalEuclideanBasis (ι := ι)).repr z i = z i := by
  simp [normalEuclideanBasis]

public theorem euclidean_coordinates_holomorphic_near_patch
    (S V : Set P) (hV : IsOpen V) (f : P → EuclideanSpace ℂ ι)
    (hf : ContDiffOn ℂ ∞ f V) (i : ι) :
    ∀ᶠ x in 𝓝ˢ (S ∩ V), ContMDiffAt 𝓘(ℂ, P) 𝓘(ℂ) ∞
      (fun y => (normalEuclideanBasis (ι := ι)).repr (f y) i) x := by
  simp only [normalEuclideanBasis_repr]
  have hcoord : ContDiffOn ℂ ∞ (fun y => f y i) V :=
    (EuclideanSpace.proj (𝕜 := ℂ) i).contDiff.comp_contDiffOn hf
  exact contDiffOn_holomorphic_near_patch S V hV _ hcoord

/-- A one-chart cover of the full center patch, used to express its actual
finite inverse in the existing ring-cover interface. -/
@[expose] public noncomputable def polynomialJetCover (S V : Set P) : RingCover Unit ι :=
  holomorphicRingCover 𝓘(ℂ, P) (fun _ : Unit => S ∩ V) (fun _ _ => 1)

@[expose] public noncomputable def polynomialJetSystem
    (S V : Set P) (hV : IsOpen V) (f : P → EuclideanSpace ℂ ι)
    (hf : ContDiffOn ℂ ∞ f V) : LocalSystem (polynomialJetCover (ι := ι) S V) :=
  convergentCoordinateSystem 𝓘(ℂ, P) (fun _ : Unit => S ∩ V) (fun _ _ => 1)
    normalEuclideanBasis (fun _ => f)
    (fun _ => euclidean_coordinates_holomorphic_near_patch S V hV f hf)

public theorem polynomialJetSystem_inIdeal
    (S V : Set P) (hV : IsOpen V) (f : P → EuclideanSpace ℂ ι)
    (hf : ContDiffOn ℂ ∞ f V) (hf0 : ∀ x ∈ S ∩ V, f x = 0) :
    InIdeal (polynomialJetCover (ι := ι) S V) (polynomialJetSystem S V hV f hf) := by
  intro j i
  change HolomorphicAlong.ofFun 𝓘(ℂ, P)
    (fun x => normalEuclideanBasis.repr (f x) i)
    (euclidean_coordinates_holomorphic_near_patch S V hV f hf i) ∈
      holomorphicVanishingIdeal 𝓘(ℂ, P) (S ∩ V)
  rw [mem_holomorphicVanishingIdeal]
  intro x hx
  change normalEuclideanBasis.repr (f x) i = 0
  simp [hf0 x hx]

public theorem fullPolynomialCoefficients_holomorphic_near_patch
    (p : ℕ → P → ι → MvPolynomial ι ℂ) (S V U : Set P) (hV : IsOpen V) (hVU : V ⊆ U)
    (hc : ∀ n i a, ContDiffOn ℂ ∞ (fun x => (p n x i).coeff a) U)
    (q : ℕ) (i : ι) (a : ι →₀ ℕ) :
    ∀ᶠ x in 𝓝ˢ (S ∩ V), ContMDiffAt 𝓘(ℂ, P) 𝓘(ℂ) ∞
      (fun y => (fullPolynomialCoefficients p q y i).coeff a) x :=
  contDiffOn_holomorphic_near_patch S V hV _
    ((fullPolynomialCoefficients_contDiffOn p U hc q i a).mono hVU)

@[expose] public noncomputable def polynomialJetPrefix
    (p : ℕ → P → ι → MvPolynomial ι ℂ) (S V U : Set P) (hV : IsOpen V) (hVU : V ⊆ U)
    (hc : ∀ n i a, ContDiffOn ℂ ∞ (fun x => (p n x i).coeff a) U) (ν : ℕ) :
    LocalPolynomial (polynomialJetCover (ι := ι) S V) :=
  convergentPrefixWords 𝓘(ℂ, P) (fun _ : Unit => S ∩ V) (fun _ _ => 1)
    (fun _ q i x => fullPolynomialCoefficients p q x i)
    (fun _ => fullPolynomialCoefficients_holomorphic_near_patch p S V U hV hVU hc) ν

public theorem polynomialJetPrefix_nonlinear
    (p : ℕ → P → ι → MvPolynomial ι ℂ) (S V U : Set P) (hV : IsOpen V) (hVU : V ⊆ U)
    (hc : ∀ n i a, ContDiffOn ℂ ∞ (fun x => (p n x i).coeff a) U) (ν : ℕ) :
    NonlinearPrefix (polynomialJetCover (ι := ι) S V)
      (polynomialJetPrefix p S V U hV hVU hc ν) :=
  convergentPrefixWords_nonlinear 𝓘(ℂ, P) (fun _ : Unit => S ∩ V) (fun _ _ => 1)
    (fun _ q i x => fullPolynomialCoefficients p q x i)
    (fun _ => fullPolynomialCoefficients_holomorphic_near_patch p S V U hV hVU hc) ν

/-- Every finite jet of the same actual solution is the canonical inverse
of the corresponding prefix. The infinite sum is split here, and its
holomorphic tail factor is constructed from the original coefficient
sequence and its Fischer majorant. No residual equation or tail order is
an extra hypothesis. -/
public theorem canonical_jets_of_one_polynomial_solution
    (p : ℕ → P → ι → MvPolynomial ι ℂ)
    (U : Set P) (hU : IsOpen U) (S V : Set P) (hV : IsOpen V) (hVU : V ⊆ U)
    (R : ℝ) (hR : 0 < R) (A : ℕ → ℝ)
    (hA : Summable (fun n => A n * R ^ (n + 2)))
    (hp : ∀ n x, VectorHomogeneous (n + 2) (p n x))
    (hc : ∀ n i a, ContDiffOn ℂ ∞ (fun x => (p n x i).coeff a) U)
    (hbound : ∀ n x, x ∈ U → fischerNorm (n + 2) (p n x) ≤ A n)
    (s u : P → EuclideanSpace ℂ ι)
    (hs : ContDiffOn ℂ ∞ s V) (hu : ContDiffOn ℂ ∞ u V)
    (hs0 : ∀ x ∈ S ∩ V, s x = 0) (hu0 : ∀ x ∈ S ∩ V, u x = 0)
    (heq : ∀ x ∈ V, u x + homogeneousPolynomialSeries p (x, u x) = s x)
    (hur : ∀ x ∈ V, ‖u x‖ < R) :
    ∀ m : ℕ,
      canonicalJetInverse (polynomialJetCover (ι := ι) S V) (m + 1)
        (polynomialJetPrefix p S V U hV hVU hc (m + 1))
        (polynomialJetPrefix_nonlinear p S V U hV hVU hc (m + 1))
        (polynomialJetSystem S V hV s hs) (polynomialJetSystem_inIdeal S V hV s hs hs0) =
          projectSystem (polynomialJetCover (ι := ι) S V) (m + 1)
            (polynomialJetSystem S V hV u hu) := by
  intro m
  have hAt : Summable (fun n => A (n + m) * R ^ (n + (m + 2))) := by
    simpa only [Nat.add_assoc] using (summable_nat_add_iff m).mpr hA
  have hpt : ∀ n x, x ∈ U → VectorHomogeneous (n + (m + 2)) (p (n + m) x) := by
    intro n x _
    simpa only [Nat.add_assoc] using hp (n + m) x
  have hbt : ∀ n x, x ∈ U → fischerNorm (n + (m + 2)) (p (n + m) x) ≤ A (n + m) := by
    intro n x hx
    simpa only [Nat.add_assoc] using hbound (n + m) x hx
  obtain ⟨Ht, hHt, hfact⟩ := exists_holomorphic_polynomial_tail_factor (m + 2)
    (fun n => p (n + m)) U hU R hR (fun n => A (n + m)) hAt hpt
    (fun n => hc (n + m)) hbt
  have hcomp : ContDiffOn ℂ ∞ (fun x => Ht (x, u x)) V :=
    hHt.comp (contDiffOn_id.prodMk hu)
      (fun x hx => ⟨hVU hx, mem_ball_zero_iff.mpr (hur x hx)⟩)
  let H : Unit → ι → P →
      (EuclideanSpace ℂ ι) [×(m + 1 + 1)]→L[ℂ] ℂ :=
    fun _ i x => (EuclideanSpace.proj (𝕜 := ℂ) i).compContinuousMultilinearMap (Ht (x, u x))
  have hH : ∀ j i (w : Fin (m + 1 + 1) → ι), ∀ᶠ x in 𝓝ˢ (S ∩ V),
      ContMDiffAt 𝓘(ℂ, P) 𝓘(ℂ) ∞
        (fun y => H j i y (fun k => normalEuclideanBasis (w k))) x := by
    intro j i w
    apply contDiffOn_holomorphic_near_patch S V hV
    have hev := (ContinuousMultilinearMap.apply ℂ
      (fun _ : Fin (m + 2) => EuclideanSpace ℂ ι) (EuclideanSpace ℂ ι)
      (fun k => normalEuclideanBasis (w k))).contDiff.comp_contDiffOn hcomp
    exact (EuclideanSpace.proj (𝕜 := ℂ) i).contDiff.comp_contDiffOn hev
  have hneigh : V ∈ 𝓝ˢ (S ∩ V) :=
    mem_nhdsSet_iff_forall.mpr (fun x hx => hV.mem_nhds hx.2)
  have heqprefix : ∀ j i, ∀ᶠ x in 𝓝ˢ (S ∩ V),
      normalEuclideanBasis.repr (u x) i +
          (∑ q ∈ Finset.Icc 2 (m + 1),
            MvPolynomial.eval (fun l => normalEuclideanBasis.repr (u x) l)
              (fullPolynomialCoefficients p q x i)) +
          H j i x (fun _ => u x) = s x i := by
    intro j i
    filter_upwards [hneigh] with x hx
    simp only [normalEuclideanBasis_repr]
    rw [fullPolynomial_prefix_sum]
    have hsum := summable_polynomial_evaluations p U R A hA hp hbound
      x (hVU hx) (u x) (hur x hx).le
    have hex := heq x hx
    rw [polynomialSeries_split p m x (u x) hsum,
      hfact x (hVU hx) (u x) (hur x hx).le] at hex
    have hi := congrArg (EuclideanSpace.proj (𝕜 := ℂ) i) hex
    simpa [H, vectorPolynomialEvaluation, add_assoc] using hi
  have hsval : ∀ j i, (polynomialJetSystem S V hV s hs j i).val =
      ((fun x => s x i) : Germ (𝓝ˢ (S ∩ V)) ℂ) := by
    intro j i
    change ((fun x => normalEuclideanBasis.repr (s x) i) : Germ (𝓝ˢ (S ∩ V)) ℂ) = _
    simp only [normalEuclideanBasis_repr]
  exact convergent_completion_has_canonical_jet 𝓘(ℂ, P)
    (fun _ : Unit => S ∩ V) (fun _ _ => 1)
    (fun _ q i x => fullPolynomialCoefficients p q x i)
    (fun _ => fullPolynomialCoefficients_holomorphic_near_patch p S V U hV hVU hc)
    normalEuclideanBasis (fun _ => u)
    (fun _ => euclidean_coordinates_holomorphic_near_patch S V hV u hu)
    (m + 1) H hH (fun _ => hu0)
    (polynomialJetSystem S V hV s hs) (fun _ i x => s x i) hsval
    (fun _ q i x a => fullPolynomialCoefficients_degree p hp q x i a) heqprefix
    (polynomialJetSystem_inIdeal S V hV s hs hs0)

/-- From one normally bounded homogeneous polynomial sequence, construct
one actual holomorphic normalized solution on one open neighborhood and
identify every positive finite jet of that same solution. The center
throughout is the full possibly singular subset `S ∩ V` of the ambient
chart, and its ideal is its vanishing ideal along that subset. -/
public theorem exists_one_holomorphic_solution_with_all_canonical_jets
    [CompleteSpace P]
    (p : ℕ → P → ι → MvPolynomial ι ℂ)
    (U : Set P) (hU : IsOpen U) (S : Set P) (hSU : S ⊆ U)
    (a : P) (ha : a ∈ S)
    (s : P → EuclideanSpace ℂ ι) (hs : ContDiffOn ℂ ∞ s U)
    (hs0 : ∀ x ∈ S, s x = 0)
    (R : ℝ) (hR : 0 < R) (A : ℕ → ℝ)
    (hA : Summable (fun n => A n * R ^ (n + 2)))
    (hp : ∀ n x, VectorHomogeneous (n + 2) (p n x))
    (hc : ∀ n i b, ContDiffOn ℂ ∞ (fun x => (p n x i).coeff b) U)
    (hbound : ∀ n x, x ∈ U → fischerNorm (n + 2) (p n x) ≤ A n) :
    ∃ (V : Set P) (hV : IsOpen V) (hVU : V ⊆ U)
      (u : P → EuclideanSpace ℂ ι)
      (B : P → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
      (hu : ContDiffOn ℂ ∞ u V) (_hB : ContDiffOn ℂ ∞ B V),
      a ∈ V ∧ u a = 0 ∧ B a = 0 ∧
      (∀ x ∈ V, u x + homogeneousPolynomialSeries p (x, u x) = s x) ∧
      (∀ x ∈ V, u x + B x (u x) = s x) ∧
      (∀ x ∈ V, (u x = 0 ↔ s x = 0) ∧ (s x = 0 → B x = 0)) ∧
      HasFDerivAt u (fderiv ℂ s a) a ∧
      ∀ m : ℕ,
        canonicalJetInverse (polynomialJetCover (ι := ι) S V) (m + 1)
          (polynomialJetPrefix p S V U hV hVU hc (m + 1))
          (polynomialJetPrefix_nonlinear p S V U hV hVU hc (m + 1))
          (polynomialJetSystem S V hV s (hs.mono hVU))
          (polynomialJetSystem_inIdeal S V hV s (hs.mono hVU)
            (fun x hx => hs0 x hx.1)) =
              projectSystem (polynomialJetCover (ι := ι) S V) (m + 1)
                (polynomialJetSystem S V hV u hu) := by
  obtain ⟨u, B, huBnear, hua, hBa, heqnear, hfacnear, hzeronear, hdu, _⟩ :=
    exists_holomorphic_polynomial_normalization s a p U hU (hSU ha) hs (hs0 a ha)
      R hR A hA (fun n x _ => hp n x) hc hbound
  have hur : ∀ᶠ x in 𝓝 a, ‖u x‖ < R := by
    have hcont := huBnear.self_of_nhds.1.continuousAt
    have hn : ball (0 : EuclideanSpace ℂ ι) R ∈ 𝓝 (u a) := by
      rw [hua]
      exact ball_mem_nhds 0 hR
    filter_upwards [hcont.tendsto.eventually hn] with x hx
    exact mem_ball_zero_iff.mp hx
  have hgood : ∀ᶠ x in 𝓝 a,
      x ∈ U ∧ ContDiffAt ℂ ∞ u x ∧ ContDiffAt ℂ ∞ B x ∧
      u x + homogeneousPolynomialSeries p (x, u x) = s x ∧
      u x + B x (u x) = s x ∧
      ((u x = 0 ↔ s x = 0) ∧ (s x = 0 → B x = 0)) ∧ ‖u x‖ < R := by
    filter_upwards [hU.mem_nhds (hSU ha), huBnear, heqnear, hfacnear, hzeronear, hur]
      with x hx hux hex hfx hzx hrx
    exact ⟨hx, hux.1, hux.2, hex, hfx, hzx, hrx⟩
  obtain ⟨V, hVgood, hV, haV⟩ := _root_.mem_nhds_iff.mp hgood
  have hVU : V ⊆ U := fun x hx => (hVgood hx).1
  have huV : ContDiffOn ℂ ∞ u V :=
    fun x hx => (hVgood hx).2.1.contDiffWithinAt
  have hBV : ContDiffOn ℂ ∞ B V :=
    fun x hx => (hVgood hx).2.2.1.contDiffWithinAt
  have heqV : ∀ x ∈ V, u x + homogeneousPolynomialSeries p (x, u x) = s x :=
    fun x hx => (hVgood hx).2.2.2.1
  have hfacV : ∀ x ∈ V, u x + B x (u x) = s x :=
    fun x hx => (hVgood hx).2.2.2.2.1
  have hzeroV : ∀ x ∈ V, (u x = 0 ↔ s x = 0) ∧ (s x = 0 → B x = 0) :=
    fun x hx => (hVgood hx).2.2.2.2.2.1
  have hurV : ∀ x ∈ V, ‖u x‖ < R := fun x hx => (hVgood hx).2.2.2.2.2.2
  refine ⟨V, hV, hVU, u, B, huV, hBV, haV, hua, hBa, heqV, hfacV, hzeroV, hdu, ?_⟩
  exact canonical_jets_of_one_polynomial_solution p U hU S V hV hVU R hR A hA hp hc
    hbound s u (hs.mono hVU) huV (fun x hx => hs0 x hx.1)
    (fun x hx => (hzeroV x hx.2).1.mpr (hs0 x hx.1)) heqV hurV

end Ueda

end Component_ConvergentPolynomialJets

/- Component: ManifoldPolynomialRealization.lean -/
section Component_ManifoldPolynomialRealization

/-!
# Actual polynomial normalization on a complex manifold

The ambient space is an arbitrary complex manifold. Its chart model is a
complex Banach space, and it is not assumed that the entire manifold is an
open subset of that model. All equations below use the original coefficient
functions on the manifold.
-/

open scoped Topology Manifold ContDiff
open Set Filter Metric

namespace Ueda

variable {E X F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The actual image of an open ambient set in one manifold chart. -/
@[expose] public def complexChartDomain (a : X) (U : Set X) : Set E :=
  chartAt E a '' ((chartAt E a).source ∩ U)

public theorem complexChartDomain_isOpen (a : X) (U : Set X) (hU : IsOpen U) :
    IsOpen (complexChartDomain (E := E) a U) :=
  (chartAt E a).isOpen_image_source_inter hU

public theorem complexChartDomain_mem (a : X) (U : Set X) (ha : a ∈ U) :
    chartAt E a a ∈ complexChartDomain (E := E) a U :=
  ⟨a, ⟨mem_chart_source E a, ha⟩, rfl⟩

public theorem complexChartDomain_inverse_mem (a : X) (U : Set X)
    {y : E} (hy : y ∈ complexChartDomain (E := E) a U) :
    (chartAt E a).symm y ∈ U := by
  rcases hy with ⟨x, hx, rfl⟩
  simpa only [(chartAt E a).left_inv hx.1] using hx.2

/-- Holomorphic scalar or vector functions become ordinary complex-smooth
functions on the actual open chart image. -/
public theorem contDiffOn_complexChart_pullback (f : X → F) (a : X) (U : Set X)
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f U) :
    ContDiffOn ℂ ∞ (f ∘ (chartAt E a).symm) (complexChartDomain (E := E) a U) := by
  have htarget : complexChartDomain (E := E) a U ⊆ (chartAt E a).target := by
    rintro y ⟨x, hx, rfl⟩
    exact (chartAt E a).map_source hx.1
  exact (hf.comp
    ((contMDiffOn_chart_symm (I := 𝓘(ℂ, E)) (x := a)).mono htarget)
    (fun _ hy => complexChartDomain_inverse_mem a U hy)).contDiffOn

section PolynomialNormalization

variable [CompleteSpace E] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The checked Euclidean implicit construction transports through an
actual manifold chart. The output solves the original full polynomial
series equation, and is holomorphic on a genuine neighborhood. -/
public theorem exists_manifold_polynomial_normalization_at
    (s : X → EuclideanSpace ℂ ι) (a : X)
    (p : ℕ → X → ι → MvPolynomial ι ℂ)
    (U : Set X) (hU : IsOpen U) (ha : a ∈ U)
    (hs : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ s U) (hs0 : s a = 0)
    (R : ℝ) (hR : 0 < R)
    (A : ℕ → ℝ) (hA : Summable (fun n => A n * R ^ (n + 2)))
    (hp : ∀ n x, x ∈ U → VectorHomogeneous (n + 2) (p n x))
    (hc : ∀ n i b, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun x => (p n x i).coeff b) U)
    (hbound : ∀ n x, x ∈ U → fischerNorm (n + 2) (p n x) ≤ A n) :
    ∃ (u : X → EuclideanSpace ℂ ι)
        (B : X → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι),
      (∀ᶠ x in 𝓝 a,
        ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ u x ∧
        ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) ∞ B x) ∧
      u a = 0 ∧ B a = 0 ∧
      (∀ᶠ x in 𝓝 a, u x + homogeneousPolynomialSeries p (x, u x) = s x) ∧
      (∀ᶠ x in 𝓝 a, u x + B x (u x) = s x) ∧
      (∀ᶠ x in 𝓝 a, (u x = 0 ↔ s x = 0) ∧ (s x = 0 → B x = 0)) := by
  let e := chartAt E a
  let p' : ℕ → E → ι → MvPolynomial ι ℂ := fun n y => p n (e.symm y)
  let s' : E → EuclideanSpace ℂ ι := s ∘ e.symm
  have hs' : ContDiffOn ℂ ∞ s' (complexChartDomain (E := E) a U) :=
    contDiffOn_complexChart_pullback s a U hs
  have ha' : e a ∈ complexChartDomain (E := E) a U := complexChartDomain_mem a U ha
  have hs'0 : s' (e a) = 0 := by simpa [s', e] using hs0
  obtain ⟨v, D, hvD, hva, hDa, heq, hfac, hzero, _, _⟩ :=
    exists_holomorphic_polynomial_normalization s' (e a) p'
      (complexChartDomain (E := E) a U) (complexChartDomain_isOpen a U hU) ha'
      hs' hs'0 R hR A hA
      (fun n y hy => hp n (e.symm y) (complexChartDomain_inverse_mem a U hy))
      (fun n i b => contDiffOn_complexChart_pullback (fun x => (p n x i).coeff b) a U
        (hc n i b))
      (fun n y hy => hbound n (e.symm y) (complexChartDomain_inverse_mem a U hy))
  have hecont : Tendsto e (𝓝 a) (𝓝 (e a)) :=
    (e.continuousAt (mem_chart_source E a)).tendsto
  have hsource : ∀ᶠ x in 𝓝 a, x ∈ e.source := e.open_source.mem_nhds (mem_chart_source E a)
  refine ⟨v ∘ e, D ∘ e, ?_, hva, hDa, ?_, ?_, ?_⟩
  · filter_upwards [hsource, hecont.eventually hvD] with x hx hvx
    have he : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ e x :=
      (contMDiffOn_chart (I := 𝓘(ℂ, E)) (x := a)).contMDiffAt (e.open_source.mem_nhds hx)
    exact ⟨hvx.1.contMDiffAt.comp x he, hvx.2.contMDiffAt.comp x he⟩
  · filter_upwards [hsource, hecont.eventually heq] with x hx hex
    simpa [Function.comp_def, s', p', homogeneousPolynomialSeries, e.left_inv hx] using hex
  · filter_upwards [hsource, hecont.eventually hfac] with x hx hfx
    simpa [Function.comp_def, s', e.left_inv hx] using hfx
  · filter_upwards [hsource, hecont.eventually hzero] with x hx hzx
    simpa [Function.comp_def, s', e.left_inv hx] using hzx

end PolynomialNormalization

section ComposedFactors

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- Every retained-slot factor of the actual polynomial series remains
holomorphic after substituting a holomorphic normal vector on the manifold.
This proves regularity of the actual globally defined factor, so its local
chart constructions do not require a separate gluing assumption. -/
public theorem contMDiffOn_polynomial_tail_factor_comp
    (d : ℕ) (p : ℕ → X → α → MvPolynomial ι ℂ)
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    (u : X → EuclideanSpace ℂ ι)
    (hu : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ u V)
    (R : ℝ) (hR : 0 < R) (hur : ∀ x ∈ V, ‖u x‖ < R)
    (A : ℕ → ℝ) (hA : Summable (fun n => A n * R ^ (n + d)))
    (hc : ∀ n i b, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun x => (p n x i).coeff b) U)
    (hbound : ∀ n x, x ∈ U → fischerNorm (n + d) (p n x) ≤ A n) :
    ContMDiffOn 𝓘(ℂ, E)
      𝓘(ℂ, (EuclideanSpace ℂ ι) [×d]→L[ℂ] (EuclideanSpace ℂ α)) ∞
      (fun x => holomorphicTailFactor d (polynomialCMLFamily d p) (x, u x)) V := by
  intro x hx
  let e := chartAt E x
  let p' : ℕ → E → α → MvPolynomial ι ℂ := fun n y => p n (e.symm y)
  have hcc : ∀ n, ContDiffOn ℂ ∞ (polynomialCMLFamily d p' n)
      (complexChartDomain (E := E) x U) := by
    intro n
    apply polynomialCMLFamily_contDiffOn
    intro i b
    exact contDiffOn_complexChart_pullback (fun y => (p n y i).coeff b) x U (hc n i b)
  have hcb : ∀ n y, y ∈ complexChartDomain (E := E) x U →
      ‖polynomialCMLFamily d p' n y‖ ≤ A n := by
    intro n y hy
    exact (polynomialCMLFamily_norm_le d p' n y).trans
      (hbound n (e.symm y) (complexChartDomain_inverse_mem x U hy))
  have hH := (holomorphic_tail_and_factor d (polynomialCMLFamily d p')
    (complexChartDomain (E := E) x U) (complexChartDomain_isOpen x U hU)
    R hR A hA hcc hcb).2
  have hpoint : (e x, u x) ∈ complexChartDomain (E := E) x U ×ˢ ball 0 R :=
    ⟨complexChartDomain_mem x U (hVU hx), mem_ball_zero_iff.mpr (hur x hx)⟩
  have he : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ e x :=
    (contMDiffOn_chart (I := 𝓘(ℂ, E)) (x := x)).contMDiffAt
      (e.open_source.mem_nhds (mem_chart_source E x))
  have hmap : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E × EuclideanSpace ℂ ι) ∞
      (fun y => (e y, u y)) x :=
    (contMDiffAt_prod_module_iff _).mpr ⟨he, hu.contMDiffAt (hV.mem_nhds hx)⟩
  have hlocal := (hH.contDiffAt
    ((complexChartDomain_isOpen x U hU).prod isOpen_ball |>.mem_nhds hpoint)).contMDiffAt.comp x hmap
  apply (hlocal.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [e.open_source.mem_nhds (mem_chart_source E x)] with y hy
  simp only [Function.comp_def, holomorphicTailFactor, tailFactorCoefficient,
    polynomialCMLFamily, p', e.left_inv hy]

/-- The one-slot operator factor also has its actual globally defined
holomorphic representative after substitution. -/
public theorem contMDiffOn_polynomial_operator_factor_comp
    (p : ℕ → X → ι → MvPolynomial ι ℂ)
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    (u : X → EuclideanSpace ℂ ι)
    (hu : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ u V)
    (R : ℝ) (hR : 0 < R) (hur : ∀ x ∈ V, ‖u x‖ < R)
    (A : ℕ → ℝ) (hA : Summable (fun n => A n * R ^ (n + 2)))
    (hc : ∀ n i b, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun x => (p n x i).coeff b) U)
    (hbound : ∀ n x, x ∈ U → fischerNorm (n + 2) (p n x) ≤ A n) :
    ContMDiffOn 𝓘(ℂ, E)
      𝓘(ℂ, EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) ∞
      (fun x => nonlinearOperatorFactor (polynomialCMLFamily 2 p) (x, u x)) V := by
  intro x hx
  let e := chartAt E x
  let p' : ℕ → E → ι → MvPolynomial ι ℂ := fun n y => p n (e.symm y)
  have hcc : ∀ n, ContDiffOn ℂ ∞ (polynomialCMLFamily 2 p' n)
      (complexChartDomain (E := E) x U) := by
    intro n
    apply polynomialCMLFamily_contDiffOn
    intro i b
    exact contDiffOn_complexChart_pullback (fun y => (p n y i).coeff b) x U (hc n i b)
  have hcb : ∀ n y, y ∈ complexChartDomain (E := E) x U →
      ‖polynomialCMLFamily 2 p' n y‖ ≤ A n := by
    intro n y hy
    exact (polynomialCMLFamily_norm_le 2 p' n y).trans
      (hbound n (e.symm y) (complexChartDomain_inverse_mem x U hy))
  have hB := (holomorphic_nonlinear_and_factor (polynomialCMLFamily 2 p')
    (complexChartDomain (E := E) x U) (complexChartDomain_isOpen x U hU)
    R hR A hA hcc hcb).2
  have hpoint : (e x, u x) ∈ complexChartDomain (E := E) x U ×ˢ ball 0 R :=
    ⟨complexChartDomain_mem x U (hVU hx), mem_ball_zero_iff.mpr (hur x hx)⟩
  have he : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ e x :=
    (contMDiffOn_chart (I := 𝓘(ℂ, E)) (x := x)).contMDiffAt
      (e.open_source.mem_nhds (mem_chart_source E x))
  have hmap : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E × EuclideanSpace ℂ ι) ∞
      (fun y => (e y, u y)) x :=
    (contMDiffAt_prod_module_iff _).mpr ⟨he, hu.contMDiffAt (hV.mem_nhds hx)⟩
  have hlocal := (hB.contDiffAt
    ((complexChartDomain_isOpen x U hU).prod isOpen_ball |>.mem_nhds hpoint)).contMDiffAt.comp x hmap
  apply (hlocal.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [e.open_source.mem_nhds (mem_chart_source E x)] with y hy
  simp only [Function.comp_def, nonlinearOperatorFactor, operatorFactorCoefficient,
    polynomialCMLFamily, p', e.left_inv hy]

end ComposedFactors

end Ueda

end Component_ManifoldPolynomialRealization

/- Component: NormalSeriesUniqueness.lean -/
section Component_NormalSeriesUniqueness

/-!
# Uniform uniqueness for normally bounded nonlinear series

A single summable scalar coefficient bound gives a normal ball on which
every corresponding near-identity series is injective. The radius depends
only on the scalar bounds, not on a point of the ambient manifold. This is
the uniqueness needed to glue the actual local implicit solutions.
-/

open scoped Topology ContDiff
open Set Filter Metric

namespace Ueda

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]

/-- A nonlinear homogeneous series has a uniform quadratic bound on the
entire closed majorant ball. -/
public theorem nonlinear_diagonal_series_quadratic_bound
    (c : ∀ n, W [×(n + 2)]→L[ℂ] W)
    (R : ℝ) (hR : 0 < R) (A : ℕ → ℝ)
    (hA : Summable (fun n => A n * R ^ (n + 2)))
    (hc : ∀ n, ‖c n‖ ≤ A n) (z : W) (hz : ‖z‖ ≤ R) :
    ‖∑' n, c n (fun _ => z)‖ ≤ (∑' n, A n * R ^ n) * ‖z‖ ^ 2 := by
  have hs := summable_tail_factor_majorant 2 A R hR hA
  have hb : ∀ n, ‖c n (fun _ => z)‖ ≤ (A n * R ^ n) * ‖z‖ ^ 2 := by
    intro n
    calc
      ‖c n (fun _ => z)‖ ≤ A n * ‖z‖ ^ (n + 2) :=
        multilinear_diagonal_bound (n + 2) (c n) (A n) ‖z‖ (hc n) z le_rfl
      _ = (A n * ‖z‖ ^ n) * ‖z‖ ^ 2 := by rw [pow_add]; ring
      _ ≤ (A n * R ^ n) * ‖z‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz n)
            ((norm_nonneg _).trans (hc n))) (sq_nonneg _)
  have hs' := hs.mul_right (‖z‖ ^ 2)
  have hn : Summable (fun n => ‖c n (fun _ => z)‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) hb hs'
  calc
    ‖∑' n, c n (fun _ => z)‖ ≤ ∑' n, ‖c n (fun _ => z)‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n, (A n * R ^ n) * ‖z‖ ^ 2 := hn.tsum_le_tsum hb hs'
    _ = _ := tsum_mul_right

/-- The actual diagonal sum is holomorphic in the normal variable on the
majorant ball, without any parameter-space assumption. -/
public theorem contDiffOn_nonlinear_diagonal_series
    (c : ∀ n, W [×(n + 2)]→L[ℂ] W)
    (R : ℝ) (A : ℕ → ℝ)
    (hA : Summable (fun n => A n * R ^ (n + 2)))
    (hc : ∀ n, ‖c n‖ ≤ A n) :
    ContDiffOn ℂ ∞ (fun z => ∑' n, c n (fun _ => z)) (ball 0 R) := by
  apply contDiffOn_tsum_of_holomorphic_bound
    (fun n z => c n (fun _ => z)) (ball 0 R) isOpen_ball
    (fun n => A n * R ^ (n + 2)) hA
  · intro n
    exact (c n).contDiff.comp_contDiffOn (contDiffOn_pi.mpr (fun _ => contDiffOn_id))
  · intro n z hz
    exact multilinear_diagonal_bound (n + 2) (c n) (A n) R (hc n) z
      (mem_ball_zero_iff.mp hz).le

/-- One positive radius, chosen from the scalar majorant alone, works for
all possible coefficient families satisfying that bound. -/
public theorem exists_uniform_nonlinear_series_injective_radius
    (R : ℝ) (hR : 0 < R) (A : ℕ → ℝ)
    (hA : Summable (fun n => A n * R ^ (n + 2))) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < R ∧
      ∀ c : ∀ n, W [×(n + 2)]→L[ℂ] W,
        (∀ n, ‖c n‖ ≤ A n) →
        Set.InjOn (fun z : W => z + ∑' n, c n (fun _ => z)) (ball 0 ρ) := by
  let C : ℝ := max (∑' n, A n * R ^ n) 0
  have hC : 0 ≤ C := le_max_right _ _
  let t : ℝ := min (R / 2) (1 / (8 * (C + 1)))
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have htR : t < R := (min_le_left _ _).trans_lt (by linarith)
  have htC : 2 * C * t ≤ 1 / 2 := by
    have htm : t ≤ 1 / (8 * (C + 1)) := min_le_right _ _
    have hh := (le_div_iff₀ (by positivity : 0 < 8 * (C + 1))).mp htm
    nlinarith
  refine ⟨t / 2, by positivity, by linarith, ?_⟩
  intro c hc
  let q : W → W := fun z => ∑' n, c n (fun _ => z)
  have hq : ContDiffOn ℂ ∞ q (ball 0 R) := contDiffOn_nonlinear_diagonal_series c R A hA hc
  have hqt : DifferentiableOn ℂ q (ball 0 t) :=
    (hq.mono (ball_subset_ball htR.le)).differentiableOn (by simp)
  have hqb : ∀ z ∈ ball (0 : W) t, ‖q z‖ ≤ C * t ^ 2 := by
    intro z hz
    have hzt : ‖z‖ ≤ t := (mem_ball_zero_iff.mp hz).le
    calc
      ‖q z‖ ≤ (∑' n, A n * R ^ n) * ‖z‖ ^ 2 :=
        nonlinear_diagonal_series_quadratic_bound c R hR A hA hc z (hzt.trans htR.le)
      _ ≤ C * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      _ ≤ C * t ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hzt 2) hC
  have hder : ∀ z ∈ ball (0 : W) (t / 2), ‖fderiv ℂ q z‖ ≤ 1 / 2 := by
    intro z hz
    calc
      ‖fderiv ℂ q z‖ ≤ (C * t ^ 2) / (t / 2) :=
        norm_fderiv_le_on_half_ball q 0 t (C * t ^ 2) ht hqt hqb z hz
      _ = 2 * C * t := by field_simp
      _ ≤ 1 / 2 := htC
  let : NormedSpace ℝ W := NormedSpace.restrictScalars ℝ ℂ W
  intro u hu v hv huv
  have hd : ∀ z ∈ ball (0 : W) (t / 2), DifferentiableAt ℂ q z := by
    intro z hz
    exact (hqt z ((ball_subset_ball (by linarith)) hz)).differentiableAt
      (isOpen_ball.mem_nhds ((ball_subset_ball (by linarith)) hz))
  have hnorm := (convex_ball (0 : W) (t / 2)).norm_image_sub_le_of_norm_fderiv_le hd hder hu hv
  have heq : u - v = q v - q u := sub_eq_sub_iff_add_eq_add.mpr (huv.trans (add_comm v (q v)))
  have hn : ‖u - v‖ ≤ (1 / 2 : ℝ) * ‖u - v‖ := by
    calc
      ‖u - v‖ = ‖q v - q u‖ := congrArg norm heq
      _ ≤ (1 / 2 : ℝ) * ‖v - u‖ := hnorm
      _ = _ := by rw [norm_sub_rev]
  exact sub_eq_zero.mp (norm_eq_zero.mp (by have := norm_nonneg (u - v); linarith))

end Ueda

end Component_NormalSeriesUniqueness

/- Component: ManifoldPolynomialGluing.lean -/
section Component_ManifoldPolynomialGluing

/-!
# One actual holomorphic normalization near an entire center patch

Uniform uniqueness in the normal variable glues the actual local implicit
solutions across all ambient manifold charts. No compactness, global
Euclidean chart, or analytic-realization field is assumed.
-/

open scoped Topology Manifold ContDiff
open Set Filter Metric

namespace Ueda

variable {E X W : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- Locally holomorphic solutions to a pointwise equation glue wherever a
fixed normal ball gives uniqueness. This is an ordinary gluing theorem for
actual functions; the local solutions and uniqueness are proved separately. -/
public theorem glue_holomorphic_small_solutions
    (Q : X → W → W) (s : X → W) (S U : Set X) (hU : IsOpen U) (hSU : S ⊆ U)
    (ρ : ℝ) (hρ : 0 < ρ)
    (huniq : ∀ x ∈ U, Set.InjOn (Q x) (ball 0 ρ))
    (hloc : ∀ a ∈ S, ∃ v : X → W,
      (∀ᶠ x in 𝓝 a, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, W) ∞ v x) ∧
      v a = 0 ∧ (∀ᶠ x in 𝓝 a, Q x (v x) = s x)) :
    ∃ (V : Set X) (u : X → W),
      IsOpen V ∧ S ⊆ V ∧ V ⊆ U ∧
      ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W) ∞ u V ∧
      (∀ x ∈ V, ‖u x‖ < ρ) ∧ (∀ x ∈ V, Q x (u x) = s x) := by
  classical
  have hloc' : ∀ a : S, ∃ (V : Set X) (v : X → W),
      IsOpen V ∧ (a : X) ∈ V ∧ V ⊆ U ∧
      ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W) ∞ v V ∧
      (∀ x ∈ V, ‖v x‖ < ρ) ∧ (∀ x ∈ V, Q x (v x) = s x) := by
    intro a
    obtain ⟨v, hv, hva, hveq⟩ := hloc a a.property
    have hvr : ∀ᶠ x in 𝓝 (a : X), ‖v x‖ < ρ := by
      have hn : ball (0 : W) ρ ∈ 𝓝 (v a) := by
        rw [hva]
        exact ball_mem_nhds 0 hρ
      filter_upwards [(hv.self_of_nhds.continuousAt).tendsto.eventually hn] with x hx
      exact mem_ball_zero_iff.mp hx
    have hgood : ∀ᶠ x in 𝓝 (a : X), x ∈ U ∧
        ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, W) ∞ v x ∧ ‖v x‖ < ρ ∧ Q x (v x) = s x := by
      filter_upwards [hU.mem_nhds (hSU a.property), hv, hvr, hveq] with x hx hxv hxr hxe
      exact ⟨hx, hxv, hxr, hxe⟩
    obtain ⟨V, hVgood, hV, haV⟩ := _root_.mem_nhds_iff.mp hgood
    exact ⟨V, v, hV, haV, fun x hx => (hVgood hx).1,
      fun x hx => (hVgood hx).2.1.contMDiffWithinAt,
      fun x hx => (hVgood hx).2.2.1, fun x hx => (hVgood hx).2.2.2⟩
  choose V v hV haV hVU hv hvr hveq using hloc'
  let O : Set X := ⋃ a : S, V a
  have hO : IsOpen O := isOpen_iUnion hV
  have hSO : S ⊆ O := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, haV ⟨x, hx⟩⟩
  have hOU : O ⊆ U := by
    rintro x hx
    obtain ⟨a, hxa⟩ := mem_iUnion.mp hx
    exact hVU a hxa
  have hex : ∀ x ∈ O, ∃ z : W, z ∈ ball 0 ρ ∧ Q x z = s x := by
    intro x hx
    obtain ⟨a, hxa⟩ := mem_iUnion.mp hx
    exact ⟨v a x, mem_ball_zero_iff.mpr (hvr a x hxa), hveq a x hxa⟩
  let u : X → W := fun x => if hx : x ∈ O then (hex x hx).choose else 0
  have huval : ∀ x ∈ O, u x ∈ ball 0 ρ ∧ Q x (u x) = s x := by
    intro x hx
    simpa only [u, dite_eq_left hx] using (hex x hx).choose_spec
  have hu_local : ∀ a : S, ∀ x ∈ V a, u x = v a x := by
    intro a x hx
    have hxO : x ∈ O := mem_iUnion.mpr ⟨a, hx⟩
    exact huniq x (hVU a hx) (huval x hxO).1
      (mem_ball_zero_iff.mpr (hvr a x hx)) ((huval x hxO).2.trans (hveq a x hx).symm)
  refine ⟨O, u, hO, hSO, hOU, ?_,
    fun x hx => mem_ball_zero_iff.mp (huval x hx).1, fun x hx => (huval x hx).2⟩
  intro x hx
  obtain ⟨a, hxa⟩ := mem_iUnion.mp hx
  have hvx := (hv a).contMDiffAt ((hV a).mem_nhds hxa)
  apply (hvx.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(hV a).mem_nhds hxa] with y hy
  exact hu_local a y hy

section Polynomial

variable [CompleteSpace E] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A single actual polynomial sequence with uniform summable Fischer
bounds gives one holomorphic normalization on a neighborhood of the entire
possibly singular center. The ambient manifold need not have one global
chart. The operator factor is the actual sum of the curried coefficients. -/
public theorem exists_manifold_polynomial_normalization_near_set
    (s : X → EuclideanSpace ℂ ι) (p : ℕ → X → ι → MvPolynomial ι ℂ)
    (S U : Set X) (hU : IsOpen U) (hSU : S ⊆ U)
    (hs : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ s U)
    (hs0 : ∀ x ∈ S, s x = 0)
    (R : ℝ) (hR : 0 < R) (A : ℕ → ℝ)
    (hA : Summable (fun n => A n * R ^ (n + 2)))
    (hp : ∀ n x, x ∈ U → VectorHomogeneous (n + 2) (p n x))
    (hc : ∀ n i b, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun x => (p n x i).coeff b) U)
    (hbound : ∀ n x, x ∈ U → fischerNorm (n + 2) (p n x) ≤ A n) :
    ∃ (V : Set X) (u : X → EuclideanSpace ℂ ι)
        (B : X → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι),
      IsOpen V ∧ S ⊆ V ∧ V ⊆ U ∧
      ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ u V ∧
      ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) ∞ B V ∧
      (∀ x ∈ V, ‖u x‖ < R) ∧
      (∀ x ∈ V, u x + homogeneousPolynomialSeries p (x, u x) = s x) ∧
      (∀ x ∈ V, u x + B x (u x) = s x) ∧
      (∀ x ∈ V, (u x = 0 ↔ s x = 0) ∧ (s x = 0 → B x = 0)) ∧
      (∀ x ∈ S, u x = 0 ∧ B x = 0) := by
  obtain ⟨ρ, hρ, hρR, hρuniq⟩ :=
    exists_uniform_nonlinear_series_injective_radius (W := EuclideanSpace ℂ ι) R hR A hA
  let Q : X → EuclideanSpace ℂ ι → EuclideanSpace ℂ ι :=
    fun x z => z + homogeneousPolynomialSeries p (x, z)
  have hcb : ∀ n x, x ∈ U → ‖polynomialCMLFamily 2 p n x‖ ≤ A n :=
    fun n x hx => (polynomialContinuousMultilinear_norm_le (n + 2) (p n x)).trans
      (hbound n x hx)
  have hQeq (x : X) (hx : x ∈ U) (z : EuclideanSpace ℂ ι) :
      Q x z = z + ∑' n, polynomialCMLFamily 2 p n x (fun _ => z) := by
    change z + homogeneousPolynomialSeries p (x, z) = _
    congr 1
    simpa only [homogeneousPolynomialSeries, tailSeries, polynomialCMLFamily] using
      polynomialSeries_eq_tailSeries 2 (fun n (_ : ℂ) => p n x) 0
        (fun n => hp n x hx) z
  have hQuniq : ∀ x ∈ U, Set.InjOn (Q x) (ball 0 ρ) := by
    intro x hx u hu v hv huv
    apply hρuniq (fun n => polynomialCMLFamily 2 p n x) (fun n => hcb n x hx) hu hv
    simpa only [hQeq x hx] using huv
  have hlocal : ∀ a ∈ S, ∃ v : X → EuclideanSpace ℂ ι,
      (∀ᶠ x in 𝓝 a, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ v x) ∧
      v a = 0 ∧ (∀ᶠ x in 𝓝 a, Q x (v x) = s x) := by
    intro a ha
    obtain ⟨v, B, hvB, hva, _, heq, _, _⟩ :=
      exists_manifold_polynomial_normalization_at s a p U hU (hSU ha) hs (hs0 a ha)
        R hR A hA hp hc hbound
    exact ⟨v, hvB.mono (fun _ h => h.1), hva, heq⟩
  obtain ⟨V, u, hV, hSV, hVU, hu, hur, heq⟩ :=
    glue_holomorphic_small_solutions Q s S U hU hSU ρ hρ hQuniq hlocal
  have hurR : ∀ x ∈ V, ‖u x‖ < R := fun x hx => (hur x hx).trans hρR
  let B : X → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
    fun x => nonlinearOperatorFactor (polynomialCMLFamily 2 p) (x, u x)
  have hB : ContMDiffOn 𝓘(ℂ, E)
      𝓘(ℂ, EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) ∞ B V :=
    contMDiffOn_polynomial_operator_factor_comp p U V hU hV hVU u hu R hR hurR A hA hc hbound
  have hzero : ∀ x ∈ V, (u x = 0 ↔ s x = 0) ∧ (s x = 0 → B x = 0) := by
    intro x hx
    have hQzero : Q x 0 = 0 := by
      rw [hQeq x (hVU hx)]
      simpa only [zero_add, nonlinearSeries] using nonlinear_series_zero
        (fun n (_ : ℂ) => polynomialCMLFamily 2 p n x) 0
    have hz : u x = 0 ↔ s x = 0 := by
      constructor
      · intro hux
        simpa only [hux, hQzero] using (heq x hx).symm
      · intro hsx
        exact hQuniq x (hVU hx) (mem_ball_zero_iff.mpr (hur x hx)) (mem_ball_self hρ)
          ((heq x hx).trans (hsx.trans hQzero.symm))
    refine ⟨hz, fun hsx => ?_⟩
    simp only [B, hz.mpr hsx]
    exact nonlinear_operator_factor_zero (fun n (_ : ℂ) => polynomialCMLFamily 2 p n x) 0
  refine ⟨V, u, B, hV, hSV, hVU, hu, hB, hurR, heq, ?_, hzero, ?_⟩
  · intro x hx
    have hfactor := nonlinear_series_factorization
      (fun n (_ : ℂ) => polynomialCMLFamily 2 p n x) Set.univ R hR A hA
      (fun n _ _ => hcb n x (hVU hx)) 0 (mem_univ _) (u x) (hurR x hx).le
    have he := heq x hx
    rw [hQeq x (hVU hx)] at he
    change u x + nonlinearSeries (polynomialCMLFamily 2 p) (x, u x) = s x at he
    have hf : nonlinearSeries (polynomialCMLFamily 2 p) (x, u x) = B x (u x) := by
      simpa only [nonlinearSeries, nonlinearOperatorFactor, operatorFactorCoefficient, B] using hfactor
    rwa [hf] at he
  · intro x hx
    exact ⟨(hzero x (hSV hx)).1.mpr (hs0 x hx), (hzero x (hSV hx)).2 (hs0 x hx)⟩

end Polynomial

end Ueda

end Component_ManifoldPolynomialGluing

/- Component: ManifoldPolynomialJets.lean -/
section Component_ManifoldPolynomialJets

/-!
# All finite jets of one actual solution on a complex manifold cover

The cover index and the overlap matrices are arbitrary. The rings are the
actual holomorphic germs along the full center patches, and the ideals are
their actual vanishing ideals. An actual infinite tail is factored and its
order is proved, before passing to the unique finite inverse.
-/

open scoped Topology Manifold ContDiff BigOperators
open Set Filter Metric

namespace Ueda

set_option maxHeartbeats 800000

variable {E X J ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [Fintype ι] [DecidableEq ι]

/-- Holomorphicity on an actual open neighborhood gives a genuine
holomorphic representative near the whole center subset. -/
public theorem contMDiffOn_holomorphic_near_set
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (S V : Set X) (hV : IsOpen V) (hSV : S ⊆ V) (f : X → F)
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f V) :
    ∀ᶠ x in 𝓝ˢ S, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f x := by
  have hneigh : V ∈ 𝓝ˢ S :=
    mem_nhdsSet_iff_forall.mpr (fun x hx => hV.mem_nhds (hSV hx))
  filter_upwards [hneigh] with x hx
  exact hf.contMDiffAt (hV.mem_nhds hx)

public theorem manifold_coordinates_holomorphic_near_set
    (S V : Set X) (hV : IsOpen V) (hSV : S ⊆ V)
    (f : X → EuclideanSpace ℂ ι)
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ f V) (i : ι) :
    ∀ᶠ x in 𝓝ˢ S, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞
      (fun y => normalEuclideanBasis.repr (f y) i) x := by
  simp only [normalEuclideanBasis_repr]
  have hcoord : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun y => f y i) V :=
    (EuclideanSpace.proj (𝕜 := ℂ) i).contMDiff.comp_contMDiffOn hf
  exact contMDiffOn_holomorphic_near_set S V hV hSV _ hcoord

public theorem manifold_full_coefficients_holomorphic_near_set
    (p : ℕ → X → ι → MvPolynomial ι ℂ) (S U : Set X)
    (hU : IsOpen U) (hSU : S ⊆ U)
    (hc : ∀ n i b, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun x => (p n x i).coeff b) U)
    (q : ℕ) (i : ι) (b : ι →₀ ℕ) :
    ∀ᶠ x in 𝓝ˢ S, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞
      (fun y => (fullPolynomialCoefficients p q y i).coeff b) x := by
  apply contMDiffOn_holomorphic_near_set S U hU hSU
  by_cases hq : 2 ≤ q
  · simpa only [fullPolynomialCoefficients, ite_eq_left hq] using hc (q - 2) i b
  · simpa [fullPolynomialCoefficients, hq] using
      (contMDiffOn_const : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun _ : X => (0 : ℂ)) U)

variable (S : J → Set X)
  (T : ∀ j k, Matrix ι ι (HolomorphicAlong 𝓘(ℂ, E) (S j ∩ S k)))

/-- The actual coordinate germs on a possibly multi-chart manifold cover. -/
@[expose] public noncomputable def manifoldPolynomialSystem
    (V : J → Set X) (hV : ∀ j, IsOpen (V j)) (hSV : ∀ j, S j ⊆ V j)
    (f : J → X → EuclideanSpace ℂ ι)
    (hf : ∀ j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ (f j) (V j)) :
    LocalSystem (holomorphicRingCover 𝓘(ℂ, E) S T) :=
  convergentCoordinateSystem 𝓘(ℂ, E) S T normalEuclideanBasis f
    (fun j => manifold_coordinates_holomorphic_near_set (S j) (V j) (hV j) (hSV j) (f j) (hf j))

public theorem manifoldPolynomialSystem_inIdeal
    (V : J → Set X) (hV : ∀ j, IsOpen (V j)) (hSV : ∀ j, S j ⊆ V j)
    (f : J → X → EuclideanSpace ℂ ι)
    (hf : ∀ j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ (f j) (V j))
    (hf0 : ∀ j x, x ∈ S j → f j x = 0) :
    InIdeal (holomorphicRingCover 𝓘(ℂ, E) S T)
      (manifoldPolynomialSystem S T V hV hSV f hf) :=
  convergentCoordinateSystem_inIdeal 𝓘(ℂ, E) S T normalEuclideanBasis f
    (fun j => manifold_coordinates_holomorphic_near_set (S j) (V j) (hV j) (hSV j) (f j) (hf j)) hf0

/-- The finite polynomial prefix, in the exact germ rings used for the
obstruction argument. -/
@[expose] public noncomputable def manifoldPolynomialPrefix
    (p : J → ℕ → X → ι → MvPolynomial ι ℂ)
    (U : J → Set X) (hU : ∀ j, IsOpen (U j)) (hSU : ∀ j, S j ⊆ U j)
    (hc : ∀ j n i b, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun x => (p j n x i).coeff b) (U j))
    (ν : ℕ) : LocalPolynomial (holomorphicRingCover 𝓘(ℂ, E) S T) :=
  convergentPrefixWords 𝓘(ℂ, E) S T (fun j q i x => fullPolynomialCoefficients (p j) q x i)
    (fun j => manifold_full_coefficients_holomorphic_near_set (p j) (S j) (U j) (hU j) (hSU j) (hc j)) ν

public theorem manifoldPolynomialPrefix_nonlinear
    (p : J → ℕ → X → ι → MvPolynomial ι ℂ)
    (U : J → Set X) (hU : ∀ j, IsOpen (U j)) (hSU : ∀ j, S j ⊆ U j)
    (hc : ∀ j n i b, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun x => (p j n x i).coeff b) (U j))
    (ν : ℕ) :
    NonlinearPrefix (holomorphicRingCover 𝓘(ℂ, E) S T)
      (manifoldPolynomialPrefix S T p U hU hSU hc ν) :=
  convergentPrefixWords_nonlinear 𝓘(ℂ, E) S T (fun j q i x => fullPolynomialCoefficients (p j) q x i)
    (fun j => manifold_full_coefficients_holomorphic_near_set (p j) (S j) (U j) (hU j) (hSU j) (hc j)) ν

/-- Every finite inverse jet of the same actual functions agrees with the
canonical prefix inverse on the actual overlap-ring cover. In particular,
this statement retains all the given transition matrices. -/
public theorem manifold_canonical_jets_of_polynomial_solutions
    (p : J → ℕ → X → ι → MvPolynomial ι ℂ)
    (U V : J → Set X) (hU : ∀ j, IsOpen (U j)) (hV : ∀ j, IsOpen (V j))
    (hSV : ∀ j, S j ⊆ V j) (hVU : ∀ j, V j ⊆ U j)
    (R : ℝ) (hR : 0 < R) (A : ℕ → ℝ)
    (hA : Summable (fun n => A n * R ^ (n + 2)))
    (hp : ∀ j n x, VectorHomogeneous (n + 2) (p j n x))
    (hc : ∀ j n i b, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun x => (p j n x i).coeff b) (U j))
    (hbound : ∀ j n x, x ∈ U j → fischerNorm (n + 2) (p j n x) ≤ A n)
    (s u : J → X → EuclideanSpace ℂ ι)
    (hs : ∀ j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ (s j) (V j))
    (hu : ∀ j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ (u j) (V j))
    (hs0 : ∀ j x, x ∈ S j → s j x = 0) (hu0 : ∀ j x, x ∈ S j → u j x = 0)
    (heq : ∀ j x, x ∈ V j → u j x + homogeneousPolynomialSeries (p j) (x, u j x) = s j x)
    (hur : ∀ j x, x ∈ V j → ‖u j x‖ < R) :
    ∀ m : ℕ,
      canonicalJetInverse (holomorphicRingCover 𝓘(ℂ, E) S T) (m + 1)
        (manifoldPolynomialPrefix S T p U hU (fun j => (hSV j).trans (hVU j)) hc (m + 1))
        (manifoldPolynomialPrefix_nonlinear S T p U hU (fun j => (hSV j).trans (hVU j)) hc (m + 1))
        (manifoldPolynomialSystem S T V hV hSV s hs)
        (manifoldPolynomialSystem_inIdeal S T V hV hSV s hs hs0) =
          projectSystem (holomorphicRingCover 𝓘(ℂ, E) S T) (m + 1)
            (manifoldPolynomialSystem S T V hV hSV u hu) := by
  intro m
  have hAt : Summable (fun n => A (n + m) * R ^ (n + (m + 2))) := by
    simpa only [Nat.add_assoc] using (summable_nat_add_iff m).mpr hA
  have hbt : ∀ j n x, x ∈ U j →
      fischerNorm (n + (m + 2)) (p j (n + m) x) ≤ A (n + m) := by
    intro j n x hx
    simpa only [Nat.add_assoc] using hbound j (n + m) x hx
  let Ht (j : J) (x : X) := holomorphicTailFactor (m + 2)
    (polynomialCMLFamily (m + 2) (fun n => p j (n + m))) (x, u j x)
  have hcomp : ∀ j, ContMDiffOn 𝓘(ℂ, E)
      𝓘(ℂ, (EuclideanSpace ℂ ι) [×(m + 2)]→L[ℂ] (EuclideanSpace ℂ ι)) ∞ (Ht j) (V j) := by
    intro j
    exact contMDiffOn_polynomial_tail_factor_comp (m + 2) (fun n => p j (n + m))
      (U j) (V j) (hU j) (hV j) (hVU j) (u j) (hu j) R hR (hur j)
      (fun n => A (n + m)) hAt (fun n => hc j (n + m)) (hbt j)
  let H : J → ι → X → (EuclideanSpace ℂ ι) [×(m + 1 + 1)]→L[ℂ] ℂ :=
    fun j i x => (EuclideanSpace.proj (𝕜 := ℂ) i).compContinuousMultilinearMap (Ht j x)
  have hH : ∀ j i (w : Fin (m + 1 + 1) → ι), ∀ᶠ x in 𝓝ˢ (S j),
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞
        (fun y => H j i y (fun k => normalEuclideanBasis (w k))) x := by
    intro j i w
    apply contMDiffOn_holomorphic_near_set (S j) (V j) (hV j) (hSV j)
    have hev := (ContinuousMultilinearMap.apply ℂ
      (fun _ : Fin (m + 2) => EuclideanSpace ℂ ι) (EuclideanSpace ℂ ι)
      (fun k => normalEuclideanBasis (w k))).contMDiff.comp_contMDiffOn (hcomp j)
    exact (EuclideanSpace.proj (𝕜 := ℂ) i).contMDiff.comp_contMDiffOn hev
  have heqprefix : ∀ j i, ∀ᶠ x in 𝓝ˢ (S j),
      normalEuclideanBasis.repr (u j x) i +
          (∑ q ∈ Finset.Icc 2 (m + 1),
            MvPolynomial.eval (fun l => normalEuclideanBasis.repr (u j x) l)
              (fullPolynomialCoefficients (p j) q x i)) +
          H j i x (fun _ => u j x) = s j x i := by
    intro j i
    have hneigh : V j ∈ 𝓝ˢ (S j) :=
      mem_nhdsSet_iff_forall.mpr (fun x hx => (hV j).mem_nhds (hSV j hx))
    filter_upwards [hneigh] with x hx
    simp only [normalEuclideanBasis_repr]
    have hpref := fullPolynomial_prefix_sum (fun n (_ : ℂ) => p j n x) m 0 i (fun l => u j x l)
    change (∑ q ∈ Finset.Icc 2 (m + 1), MvPolynomial.eval (fun l => u j x l)
      (fullPolynomialCoefficients (p j) q x i)) =
        ∑ n ∈ Finset.range m, MvPolynomial.eval (fun l => u j x l) (p j n x i) at hpref
    rw [hpref]
    have hsum : Summable (fun n => vectorPolynomialEvaluation (p j n x) (u j x)) :=
      summable_polynomial_evaluations (fun n (_ : ℂ) => p j n x) Set.univ R A hA
        (fun n _ => hp j n x) (fun n _ _ => hbound j n x (hVU j hx))
        0 (mem_univ _) (u j x) (hur j x hx).le
    have hsplit := polynomialSeries_split (fun n (_ : ℂ) => p j n x) m 0 (u j x) hsum
    change homogeneousPolynomialSeries (p j) (x, u j x) =
      (∑ n ∈ Finset.range m, vectorPolynomialEvaluation (p j n x) (u j x)) +
      homogeneousPolynomialSeries (fun n => p j (n + m)) (x, u j x) at hsplit
    have hpt : ∀ n, VectorHomogeneous (n + (m + 2)) (p j (n + m) x) := by
      intro n
      simpa only [Nat.add_assoc] using hp j (n + m) x
    have heval := polynomialSeries_eq_tailSeries (m + 2)
      (fun n (_ : ℂ) => p j (n + m) x) 0 hpt (u j x)
    have hfactor := actual_tail_factorization (m + 2)
      (polynomialCMLFamily (m + 2) (fun n (_ : ℂ) => p j (n + m) x)) Set.univ
      R hR (fun n => A (n + m)) hAt
      (fun n _ _ => (polynomialContinuousMultilinear_norm_le
        (n + (m + 2)) (p j (n + m) x)).trans (hbt j n x (hVU j hx)))
      0 (mem_univ _) (u j x) (hur j x hx).le
    have htail : homogeneousPolynomialSeries (fun n => p j (n + m)) (x, u j x) =
        Ht j x (fun _ => u j x) := by
      simpa only [homogeneousPolynomialSeries, tailSeries, holomorphicTailFactor,
        tailFactorCoefficient, polynomialCMLFamily, Ht] using heval.trans hfactor
    have hex := heq j x hx
    rw [hsplit, htail] at hex
    have hi := congrArg (EuclideanSpace.proj (𝕜 := ℂ) i) hex
    simpa [H, vectorPolynomialEvaluation, add_assoc] using hi
  have hsval : ∀ j i, (manifoldPolynomialSystem S T V hV hSV s hs j i).val =
      ((fun x => s j x i) : Germ (𝓝ˢ (S j)) ℂ) := by
    intro j i
    change ((fun x => normalEuclideanBasis.repr (s j x) i) : Germ (𝓝ˢ (S j)) ℂ) = _
    simp only [normalEuclideanBasis_repr]
  have hhom : ∀ j q i x b, b.degree ≠ q →
      (fullPolynomialCoefficients (p j) q x i).coeff b = 0 := by
    intro j q i x b hb
    exact fullPolynomialCoefficients_degree (fun n (_ : ℂ) => p j n x)
      (fun n _ => hp j n x) q 0 i b hb
  exact convergent_completion_has_canonical_jet 𝓘(ℂ, E) S T
    (fun j q i x => fullPolynomialCoefficients (p j) q x i)
    (fun j => manifold_full_coefficients_holomorphic_near_set (p j) (S j) (U j)
      (hU j) ((hSV j).trans (hVU j)) (hc j))
    normalEuclideanBasis u
    (fun j => manifold_coordinates_holomorphic_near_set (S j) (V j) (hV j) (hSV j) (u j) (hu j))
    (m + 1) H hH hu0 (manifoldPolynomialSystem S T V hV hSV s hs)
    (fun j i x => s j x i) hsval hhom heqprefix
    (manifoldPolynomialSystem_inIdeal S T V hV hSV s hs hs0)

/-- Construct a single actual holomorphic system near all full center
patches and identify every finite inverse jet of that same system. The
ambient manifold, cover, and overlap matrices are the original ones. The
only analytic inputs are the actual holomorphic homogeneous coefficient
functions and their summable Fischer bound. -/
public theorem exists_manifold_polynomial_cover_with_all_jets
    [CompleteSpace E]
    (p : J → ℕ → X → ι → MvPolynomial ι ℂ)
    (s : J → X → EuclideanSpace ℂ ι)
    (U : J → Set X) (hU : ∀ j, IsOpen (U j)) (hSU : ∀ j, S j ⊆ U j)
    (hs : ∀ j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ (s j) (U j))
    (hs0 : ∀ j x, x ∈ S j → s j x = 0)
    (R : ℝ) (hR : 0 < R) (A : ℕ → ℝ)
    (hA : Summable (fun n => A n * R ^ (n + 2)))
    (hp : ∀ j n x, VectorHomogeneous (n + 2) (p j n x))
    (hc : ∀ j n i b, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun x => (p j n x i).coeff b) (U j))
    (hbound : ∀ j n x, x ∈ U j → fischerNorm (n + 2) (p j n x) ≤ A n) :
    ∃ (V : J → Set X) (u : J → X → EuclideanSpace ℂ ι)
        (B : J → X → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
        (hV : ∀ j, IsOpen (V j)) (hSV : ∀ j, S j ⊆ V j) (hVU : ∀ j, V j ⊆ U j)
        (hu : ∀ j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ (u j) (V j))
        (_hB : ∀ j, ContMDiffOn 𝓘(ℂ, E)
          𝓘(ℂ, EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) ∞ (B j) (V j)),
      (∀ j x, x ∈ V j → ‖u j x‖ < R) ∧
      (∀ j x, x ∈ V j → u j x + homogeneousPolynomialSeries (p j) (x, u j x) = s j x) ∧
      (∀ j x, x ∈ V j → u j x + B j x (u j x) = s j x) ∧
      (∀ j x, x ∈ V j → (u j x = 0 ↔ s j x = 0) ∧ (s j x = 0 → B j x = 0)) ∧
      (∀ j x, x ∈ S j → u j x = 0 ∧ B j x = 0) ∧
      ∀ m : ℕ,
        canonicalJetInverse (holomorphicRingCover 𝓘(ℂ, E) S T) (m + 1)
          (manifoldPolynomialPrefix S T p U hU (fun j => (hSV j).trans (hVU j)) hc (m + 1))
          (manifoldPolynomialPrefix_nonlinear S T p U hU
            (fun j => (hSV j).trans (hVU j)) hc (m + 1))
          (manifoldPolynomialSystem S T V hV hSV s (fun j => (hs j).mono (hVU j)))
          (manifoldPolynomialSystem_inIdeal S T V hV hSV s
            (fun j => (hs j).mono (hVU j)) hs0) =
              projectSystem (holomorphicRingCover 𝓘(ℂ, E) S T) (m + 1)
                (manifoldPolynomialSystem S T V hV hSV u hu) := by
  classical
  have hex (j : J) := exists_manifold_polynomial_normalization_near_set (s j) (p j)
    (S j) (U j) (hU j) (hSU j) (hs j) (hs0 j) R hR A hA
    (fun n x _ => hp j n x) (hc j) (hbound j)
  choose V u B hV hSV hVU hu hB hur heq hfactor hzero hcenter using hex
  refine ⟨V, u, B, hV, hSV, hVU, hu, hB, hur, heq, hfactor, hzero, hcenter, ?_⟩
  exact manifold_canonical_jets_of_polynomial_solutions S T p U V hU hV hSV hVU
    R hR A hA hp hc hbound s u (fun j => (hs j).mono (hVU j)) hu hs0
    (fun j x hx => (hcenter j x hx).1) heq hur

end Ueda

end Component_ManifoldPolynomialJets

/- Component: HolomorphicFinalGluing.lean -/
section Component_HolomorphicFinalGluing

/-!
# From all finite jets to actual equality on a smaller neighborhood

For final separation only, order is tested against the ambient maximal
ideal at each point.  Membership in powers of the genuine center ideal
implies this weaker order because `I_{Z,x} ⊆ m_x`.  This final predicate
must not be used as a definition of Ueda type.  No identification of powers
of a global section ideal with sections of an ideal-sheaf power is used.

The final shrinking lemma constructs a cover with the original finite
index set and actual equalities of functions on every new overlap.
It may shrink the original patches on the center, as in the manuscript.
-/

open scoped Topology Manifold ContDiff
open Filter Set

namespace Ueda

universe u v

variable {X : Type u} [TopologicalSpace X]
  {E H : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace H] (I : ModelWithCorners ℂ E H) [ChartedSpace H X]

/-- Ambient maximal-ideal order at each center point.  The ideal of germs
vanishing on the singleton `{x}` is `m_x`, not `I_{Z,x}`.  This predicate is
used only for the final Krull argument; the genuine Ueda type uses powers
of the center ideal. -/
@[expose] public def StalkwiseOrder (S : Set X) (d : ℕ)
    (f : HolomorphicAlong I S) : Prop :=
  ∀ (x : X) (hx : x ∈ S),
    holomorphicRestriction I (singleton_subset_iff.mpr hx) f ∈
      holomorphicVanishingIdeal I {x} ^ d

/-- Any genuine local center ideal contained in the ambient maximal ideal
transports its order to the weaker pointwise order needed for separation. -/
public theorem stalkwiseOrder_of_center_ideal_powers {S : Set X} (d : ℕ)
    (f : HolomorphicAlong I S)
    (J : ∀ x : X, Ideal (HolomorphicAlong I {x}))
    (hJ : ∀ x ∈ S, J x ≤ holomorphicVanishingIdeal I {x})
    (hf : ∀ (x : X) (hx : x ∈ S),
      holomorphicRestriction I (singleton_subset_iff.mpr hx) f ∈ J x ^ d) :
    StalkwiseOrder I S d f := by
  intro x hx
  have hp : J x ^ d ≤ holomorphicVanishingIdeal I {x} ^ d := by
    clear hf
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      rw [pow_succ, pow_succ]
      exact Ideal.mul_mono ih (hJ x hx)
  exact hp (hf x hx)

/-- Global ideal-power membership implies the geometric local order.
The converse is deliberately not assumed or silently used. -/
public theorem stalkwiseOrder_of_global_power {S : Set X} (d : ℕ)
    (f : HolomorphicAlong I S) (hf : f ∈ holomorphicVanishingIdeal I S ^ d) :
    StalkwiseOrder I S d f := by
  intro x hx
  exact map_mem_ideal_pow (holomorphicRestriction I (singleton_subset_iff.mpr hx))
    (holomorphicVanishingIdeal I S) (holomorphicVanishingIdeal I {x})
    (holomorphicRestriction_mem_ideal I (singleton_subset_iff.mpr hx)) d hf

/-- Vanishing to every ambient maximal-ideal order suffices for equality
of germs along the whole center, using Noetherianity only at points. -/
public theorem holomorphicAlong_eq_of_stalkwise_all_orders {S : Set X}
    (hnoeth : ∀ x ∈ S, IsNoetherianRing (HolomorphicAlong I {x}))
    (f g : HolomorphicAlong I S)
    (hall : ∀ n : ℕ, StalkwiseOrder I S n (f - g)) : f = g := by
  obtain ⟨f₀, hf, _⟩ := f.property
  obtain ⟨g₀, hg, _⟩ := g.property
  apply Subtype.ext
  rw [← hf, ← hg]
  apply Germ.coe_eq.mpr
  change ∀ᶠ x in 𝓝ˢ S, f₀ x = g₀ x
  rw [eventually_nhdsSet_iff_forall]
  intro x hx
  let := hnoeth x hx
  have hs : ({x} : Set X) ⊆ S := singleton_subset_iff.mpr hx
  let res := holomorphicRestriction I hs
  have hp : res f = res g := by
    apply holomorphicAlong_point_eq_of_all_orders I x
    intro n
    simpa only [map_sub] using hall n x hx
  have hv := congrArg Subtype.val hp
  change restrictFunctionGerm (nhdsSet_mono hs) f.val =
    restrictFunctionGerm (nhdsSet_mono hs) g.val at hv
  rw [← hf, ← hg, restrictFunctionGerm_ofFun, restrictFunctionGerm_ofFun] at hv
  change f₀ =ᶠ[𝓝 x] g₀
  simpa only [nhdsSet_singleton] using Germ.coe_eq.mp hv

variable {J ι : Type u} [Fintype J] [Fintype ι]

/-- Vanishing of all finite discrepancies of this one holomorphic system
gives actual equality of its transition germs.  The coefficient sequence
is not allowed to change with the order in this statement. -/
public theorem holomorphic_system_eq_of_all_orders
    (U : J → Set X)
    (T : ∀ j k, Matrix ι ι (HolomorphicAlong I (U j ∩ U k)))
    (u : LocalSystem (holomorphicRingCover I U T))
    (hnoeth : ∀ j k x, x ∈ U j ∩ U k →
      IsNoetherianRing (HolomorphicAlong I {x}))
    (hall : ∀ n j k i, StalkwiseOrder I (U j ∩ U k) n
      (Discrepancy (holomorphicRingCover I U T) u j k i)) :
    ∀ j k, Discrepancy (holomorphicRingCover I U T) u j k = 0 := by
  intro j k
  funext i
  apply holomorphicAlong_eq_of_stalkwise_all_orders I (hnoeth j k) _ 0
  intro n
  simpa only [holomorphicRingCover, sub_zero] using hall n j k i

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
  [ChartedSpace H X] in
/-- Germwise overlap equalities become simultaneous actual equalities on
a smaller open cover, with the same finite index set. -/
public theorem finite_open_gluing_of_eventual_equalities [T2Space X]
    (Z : Set X) (hZ : IsCompact Z)
    (V : J → Set X) (hV : ∀ j, IsOpen (V j)) (hcover : Z ⊆ ⋃ j, V j)
    (P : J → J → X → Prop)
    (hP : ∀ j k, ∀ᶠ x in 𝓝ˢ (Z ∩ (V j ∩ V k)), P j k x) :
    ∃ V' : J → Set X, (∀ j, IsOpen (V' j)) ∧
      (∀ j, V' j ⊆ V j) ∧ Z ⊆ ⋃ j, V' j ∧
      ∀ j k x, x ∈ V' j ∩ V' k → P j k x := by
  classical
  obtain ⟨L, hL, hLV, hZL⟩ := hZ.finite_compact_cover Finset.univ V
    (fun j _ => hV j) (by simpa only [Finset.mem_univ, iUnion_true] using hcover)
  have hcoverL : Z ⊆ ⋃ j, L j := by
    rw [hZL]
    simp only [Finset.mem_univ, iUnion_true, subset_refl]
  have hLZ : ∀ j, L j ⊆ Z := by
    intro j
    rw [hZL]
    exact subset_iUnion_of_subset j (subset_iUnion_of_subset (Finset.mem_univ j) subset_rfl)
  choose W hWo hZW hWP using
    (fun j k => eventually_nhdsSet_iff_exists.mp (hP j k))
  have hLW : ∀ j k, L j ∩ L k ⊆ W j k := by
    intro j k x hx
    exact hZW j k ⟨hLZ j hx.1, hLV j hx.1, hLV k hx.2⟩
  obtain ⟨V', hVo, _, hVV, hVW, hcover'⟩ :=
    SiegelMajorant.Theorem38.finite_compact_cover_shrink Z L V W
      hcoverL hL hV hLV hWo hLW
  exact ⟨V', hVo, hVV, hcover', fun j k x hx => hWP j k x (hVW j k hx)⟩

/-- A system holomorphic near the original center patches, with germwise
linear overlap identities, is an actual holomorphic system on smaller open
sets covering the center.  The matrices are the given actual functions. -/
public theorem exists_holomorphic_linear_cover [T2Space X]
    (Z : Set X) (hZ : IsCompact Z)
    (V : J → Set X) (hV : ∀ j, IsOpen (V j)) (hcover : Z ⊆ ⋃ j, V j)
    (u : J → X → ι → ℂ) (T : J → J → X → Matrix ι ι ℂ)
    (hu : ∀ j i, ∀ᶠ p in 𝓝ˢ (Z ∩ V j),
      ContMDiffAt I 𝓘(ℂ) ∞ (fun x => u j x i) p)
    (heq : ∀ j k, ∀ᶠ p in 𝓝ˢ (Z ∩ (V j ∩ V k)),
      u j p = (T j k p).mulVec (u k p)) :
    ∃ V' : J → Set X, (∀ j, IsOpen (V' j)) ∧
      (∀ j, V' j ⊆ V j) ∧ Z ⊆ ⋃ j, V' j ∧
      (∀ j i, ContMDiffOn I 𝓘(ℂ) ∞ (fun x => u j x i) (V' j)) ∧
      (∀ j k p, p ∈ V' j ∩ V' k → u j p = (T j k p).mulVec (u k p)) := by
  have hU (j : J) : ∀ᶠ p in 𝓝ˢ (Z ∩ V j),
      ∀ i, ContMDiffAt I 𝓘(ℂ) ∞ (fun x => u j x i) p :=
    Filter.eventually_all.mpr (hu j)
  choose O hOo hZO hOholo using
    (fun j => eventually_nhdsSet_iff_exists.mp (hU j))
  let W : J → Set X := fun j => V j ∩ O j
  have hWo : ∀ j, IsOpen (W j) := fun j => (hV j).inter (hOo j)
  have hcoverW : Z ⊆ ⋃ j, W j := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover hx)
    exact mem_iUnion.mpr ⟨j, hj, hZO j ⟨hx, hj⟩⟩
  have heqW : ∀ j k, ∀ᶠ p in 𝓝ˢ (Z ∩ (W j ∩ W k)),
      u j p = (T j k p).mulVec (u k p) := by
    intro j k
    have hsub : Z ∩ (W j ∩ W k) ⊆ Z ∩ (V j ∩ V k) := by
      intro p hp
      exact ⟨hp.1, hp.2.1.1, hp.2.2.1⟩
    exact (heq j k).filter_mono (nhdsSet_mono hsub)
  obtain ⟨V', hVo, hVW, hcover', heq'⟩ :=
    finite_open_gluing_of_eventual_equalities Z hZ W hWo hcoverW
      (fun j k p => u j p = (T j k p).mulVec (u k p)) heqW
  refine ⟨V', hVo, (fun j => (hVW j).trans inter_subset_left), hcover', ?_, heq'⟩
  intro j i p hp
  exact (hOholo j p ((hVW j hp).2) i).contMDiffWithinAt

end Ueda

end Component_HolomorphicFinalGluing

/- Component: CoefficientTowerRealization.lean -/
section Component_CoefficientTowerRealization

/-!
# Actual realization of a bounded typed ambient coefficient tower

The finite prefix in the correction induction is a literal concatenation
of polynomial words. The analytic construction uses the polynomial sum.
Their evaluations are proved equal here, and uniqueness in the finite
quotient identifies the two canonical inverses. Thus the types of the
constructed finite prefixes become types of the same actual functions.
-/

open scoped Topology Manifold ContDiff BigOperators
open Set Filter Metric

namespace Ueda

open Theorem38

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

section Algebra

variable {J ι A R : Type*} [Fintype ι] [CommRing R]

/-- Evaluating a literal concatenation sums the evaluations of its parts. -/
public theorem polynomialValue_flatten (p : List (List (R × List ι))) (x : ι → R) :
    polynomialValue p.flatten x = (p.map (fun q => polynomialValue q x)).sum := by
  induction p with
  | nil => simp [polynomialValue]
  | cons q p ih => simp only [List.flatten_cons, polynomialValue_append, ih,
      List.map_cons, List.sum_cons]

public theorem coefficientPrefix_eval (C : RingCover J ι)
    (encode : A → LocalPolynomial C) {n : ℕ} (f : Fin n → A)
    (x : LocalSystem C) (j : J) (i : ι) :
    polynomialValue (coefficientPrefix C encode f j i) (x j) =
      ∑ k : Fin n, polynomialValue (encode (f k) j i) (x j) := by
  simp only [coefficientPrefix, polynomialValue_flatten, List.map_ofFn, Fin.sum_ofFn,
    Function.comp_def]

/-- Equality of polynomial evaluation is enough to identify the canonical
finite inverse. Equality of the word lists themselves is not required. -/
public theorem canonicalJetInverse_eq_of_eval_eq (C : RingCover J ι) (N : ℕ)
    (P Q : LocalPolynomial C) (hP : NonlinearPrefix C P) (hQ : NonlinearPrefix C Q)
    (s : LocalSystem C) (hs : InIdeal C s)
    (heval : ∀ x : LocalSystem C, Eval C P x = Eval C Q x) :
    canonicalJetInverse C N P hP s hs = canonicalJetInverse C N Q hQ s hs := by
  obtain ⟨x, hx, hxe, hproj⟩ := exists_original_inverse_mod C N P hP s hs
  have hqe : SolvesInverseMod C N Q x s := by
    change Agree C (N + 1) (x + Eval C Q x) s
    rw [← heval x]
    exact hxe
  exact hproj.symm.trans (canonical_jet_agrees_of_mod C N Q hQ s x hs hx hqe).symm

end Algebra

variable {E X J ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [Fintype ι] [DecidableEq ι]
  (S U : J → Set X) (hU : ∀ j, IsOpen (U j)) (hSU : ∀ j, S j ⊆ U j)
  (T : ∀ j k, Matrix ι ι (HolomorphicAlong 𝓘(ℂ, E) (S j ∩ S k)))

/-- One fixed coefficient carrier for the degree-indexed actual ambient
families, matching the generic bounded coefficient tower. -/
@[expose] public noncomputable def ambientCoefficientEncoding
    (F : Σ q, AmbientPolynomialFamily (ι := ι) 𝓘(ℂ, E) U q) :
    LocalPolynomial (holomorphicRingCover 𝓘(ℂ, E) S T) :=
  F.2.toLocalPolynomial hU hSU T

@[expose] public noncomputable def ambientCoefficientPrefix
    (F : ∀ n, AmbientPolynomialFamily (ι := ι) 𝓘(ℂ, E) U (n + 2)) (n : ℕ) :
    LocalPolynomial (holomorphicRingCover 𝓘(ℂ, E) S T) :=
  coefficientPrefix (holomorphicRingCover 𝓘(ℂ, E) S T)
    (ambientCoefficientEncoding S U hU hSU T)
    (fun k : Fin n => ⟨k.val + 2, F k.val⟩)

public theorem ambientCoefficientPrefix_nonlinear
    (F : ∀ n, AmbientPolynomialFamily (ι := ι) 𝓘(ℂ, E) U (n + 2)) (n : ℕ) :
    NonlinearPrefix (holomorphicRingCover 𝓘(ℂ, E) S T)
      (ambientCoefficientPrefix S U hU hSU T F n) :=
  coefficientPrefix_nonlinear _ _ _
    (fun k => (F k.val).toLocalPolynomial_homogeneous hU hSU T)

/-- The exact ambient coefficients retained by the induction and the
analytic polynomial prefix have the same evaluation in the genuine rings. -/
public theorem ambientCoefficientPrefix_eval_eq
    (F : ∀ n, AmbientPolynomialFamily (ι := ι) 𝓘(ℂ, E) U (n + 2)) (n : ℕ)
    (x : LocalSystem (holomorphicRingCover 𝓘(ℂ, E) S T)) :
    Eval (holomorphicRingCover 𝓘(ℂ, E) S T) (ambientCoefficientPrefix S U hU hSU T F n) x =
      Eval (holomorphicRingCover 𝓘(ℂ, E) S T)
        (manifoldPolynomialPrefix S T (fun j n => (F n).polynomial j) U hU hSU
          (fun j n => (F n).holomorphic j) (n + 1)) x := by
  funext j i
  change polynomialValue (ambientCoefficientPrefix S U hU hSU T F n j i) (x j) = _
  rw [ambientCoefficientPrefix, coefficientPrefix_eval]
  simp only [ambientCoefficientEncoding, AmbientPolynomialFamily.toLocalPolynomial,
    polynomialWords_eval, Eval, manifoldPolynomialPrefix, convergentPrefixWords,
    convergentPrefixPolynomial, MvPolynomial.eval_sum]
  apply Finset.sum_bij (fun (k : Fin n) _ => k.val + 2)
  · intro k _
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro k _ l _ hkl
    apply Fin.ext
    omega
  · intro q hq
    obtain ⟨hq2, hqn⟩ := Finset.mem_Icc.mp hq
    refine ⟨⟨q - 2, by omega⟩, Finset.mem_univ _, ?_⟩
    change q - 2 + 2 = q
    omega
  · intro k _
    congr 1

/-- The tower's finite inverse is the analytic prefix's finite inverse,
proved through evaluation and finite inverse uniqueness. -/
public theorem ambientCoefficientPrefix_canonical_eq
    (F : ∀ n, AmbientPolynomialFamily (ι := ι) 𝓘(ℂ, E) U (n + 2)) (n : ℕ)
    (s : LocalSystem (holomorphicRingCover 𝓘(ℂ, E) S T))
    (hs : InIdeal (holomorphicRingCover 𝓘(ℂ, E) S T) s) :
    canonicalJetInverse (holomorphicRingCover 𝓘(ℂ, E) S T) (n + 1)
      (ambientCoefficientPrefix S U hU hSU T F n)
      (ambientCoefficientPrefix_nonlinear S U hU hSU T F n) s hs =
    canonicalJetInverse (holomorphicRingCover 𝓘(ℂ, E) S T) (n + 1)
      (manifoldPolynomialPrefix S T (fun j n => (F n).polynomial j) U hU hSU
        (fun j n => (F n).holomorphic j) (n + 1))
      (manifoldPolynomialPrefix_nonlinear S T (fun j n => (F n).polynomial j) U hU hSU
        (fun j n => (F n).holomorphic j) (n + 1)) s hs :=
  canonicalJetInverse_eq_of_eval_eq _ _ _ _ _ _ s hs
    (ambientCoefficientPrefix_eval_eq S U hU hSU T F n)

/-- The already constructed bounded, typed ambient coefficient tower has
one actual holomorphic realization with every finite type. This statement
does not assume an analytic realization or any equality of the two prefix
encodings. -/
public theorem exists_actual_system_of_typed_ambient_coefficients
    [CompleteSpace E]
    (F : ∀ n, AmbientPolynomialFamily (ι := ι) 𝓘(ℂ, E) U (n + 2))
    (s : J → X → EuclideanSpace ℂ ι)
    (hs : ∀ j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ (s j) (U j))
    (hs0 : ∀ j x, x ∈ S j → s j x = 0)
    (R : ℝ) (hR : 0 < R) (A : ℕ → ℝ)
    (hA : Summable (fun n => A n * R ^ (n + 2)))
    (hbound : ∀ n, (F n).Bounded (A n))
    (htyped : ∀ n,
      HasType (quotientRingCover (holomorphicRingCover 𝓘(ℂ, E) S T) (n + 1)) (n + 1)
        (canonicalJetInverse (holomorphicRingCover 𝓘(ℂ, E) S T) (n + 1)
          (ambientCoefficientPrefix S U hU hSU T F n)
          (ambientCoefficientPrefix_nonlinear S U hU hSU T F n)
          (manifoldPolynomialSystem S T U hU hSU s hs)
          (manifoldPolynomialSystem_inIdeal S T U hU hSU s hs hs0))) :
    ∃ (V : J → Set X) (u : J → X → EuclideanSpace ℂ ι)
        (B : J → X → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
        (hV : ∀ j, IsOpen (V j)) (hSV : ∀ j, S j ⊆ V j) (hVU : ∀ j, V j ⊆ U j)
        (hu : ∀ j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ (u j) (V j)),
      (∀ j, ContMDiffOn 𝓘(ℂ, E)
        𝓘(ℂ, EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) ∞ (B j) (V j)) ∧
      (∀ j x, x ∈ V j → ‖u j x‖ < R) ∧
      (∀ j x, x ∈ V j → u j x +
        homogeneousPolynomialSeries (fun n => (F n).polynomial j) (x, u j x) = s j x) ∧
      (∀ j x, x ∈ V j → u j x + B j x (u j x) = s j x) ∧
      (∀ j x, x ∈ V j → (u j x = 0 ↔ s j x = 0) ∧ (s j x = 0 → B j x = 0)) ∧
      (∀ j x, x ∈ S j → u j x = 0 ∧ B j x = 0) ∧
      ∀ m, HasType (holomorphicRingCover 𝓘(ℂ, E) S T) (m + 1)
        (manifoldPolynomialSystem S T V hV hSV u hu) := by
  obtain ⟨V, u, B, hV, hSV, hVU, hu, hB, hur, heq, hfac, hzero, hcenter, hjets⟩ :=
    exists_manifold_polynomial_cover_with_all_jets S T
      (fun j n => (F n).polynomial j) s U hU hSU hs hs0 R hR A hA
      (fun j n => (F n).homogeneous j) (fun j n => (F n).holomorphic j)
      (fun j n x hx => hbound n j x hx)
  refine ⟨V, u, B, hV, hSV, hVU, hu, hB, hur, heq, hfac, hzero, hcenter, ?_⟩
  intro m
  have hcanon := (ambientCoefficientPrefix_canonical_eq S U hU hSU T F m
    (manifoldPolynomialSystem S T U hU hSU s hs)
    (manifoldPolynomialSystem_inIdeal S T U hU hSU s hs hs0)).trans (hjets m)
  have ht := htyped m
  rw [hcanon] at ht
  exact (project_hasType_iff (holomorphicRingCover 𝓘(ℂ, E) S T) (m + 1) (m + 1)
    le_rfl (manifoldPolynomialSystem S T V hV hSV u hu)).mp ht

/-- All positive finite types imply exact equality of the overlap germs,
using the actual point-ring Noetherianity only in the final Krull step. -/
public theorem actual_system_eq_of_all_positive_types [Fintype J]
    (u : LocalSystem (holomorphicRingCover 𝓘(ℂ, E) S T))
    (hnoeth : ∀ j k x, x ∈ S j ∩ S k →
      IsNoetherianRing (HolomorphicAlong 𝓘(ℂ, E) {x}))
    (htype : ∀ m, HasType (holomorphicRingCover 𝓘(ℂ, E) S T) (m + 1) u) :
    ∀ j k, Discrepancy (holomorphicRingCover 𝓘(ℂ, E) S T) u j k = 0 := by
  apply holomorphic_system_eq_of_all_orders 𝓘(ℂ, E) S T u hnoeth
  intro n j k i
  apply stalkwiseOrder_of_global_power 𝓘(ℂ, E) n
  exact Ideal.pow_le_pow_right (by omega : n ≤ n + 1 + 1) (htype n j k i)

/-- Taking an actual matrix-vector product commutes with passage to
function germs, including its finite coordinate sum. -/
public theorem functionGerm_mulVec (l : Filter X) (M : X → Matrix ι ι ℂ)
    (v : X → ι → ℂ) (i : ι) :
    (∑ k, ((fun x => M x i k) : Germ l ℂ) * ((fun x => v x k) : Germ l ℂ)) =
      ((fun x => (M x).mulVec (v x) i) : Germ l ℂ) := by
  change (∑ k, (Germ.coeRingHom l) (fun x => M x i k) *
    (Germ.coeRingHom l) (fun x => v x k)) =
      (Germ.coeRingHom l) (fun x => (M x).mulVec (v x) i)
  rw [show (fun x => (M x).mulVec (v x) i) =
      ∑ k, (fun x => M x i k) * (fun x => v x k) by
    funext x
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.mul_apply]]
  simp only [map_sum, map_mul]

/-- Exact overlap-germ identities imply the actual pointwise equations on
a neighborhood of each center overlap, with the same supplied matrices. -/
public theorem actual_overlap_equations_of_germ_zero
    (u : LocalSystem (holomorphicRingCover 𝓘(ℂ, E) S T))
    (ufun : J → X → ι → ℂ)
    (huval : ∀ j i, (u j i).val = ((fun x => ufun j x i) : Germ (𝓝ˢ (S j)) ℂ))
    (Tfun : J → J → X → Matrix ι ι ℂ)
    (hTval : ∀ j k i l, (T j k i l).val =
      ((fun x => Tfun j k x i l) : Germ (𝓝ˢ (S j ∩ S k)) ℂ))
    (hzero : ∀ j k, Discrepancy (holomorphicRingCover 𝓘(ℂ, E) S T) u j k = 0) :
    ∀ j k, ∀ᶠ x in 𝓝ˢ (S j ∩ S k), ufun j x = (Tfun j k x).mulVec (ufun k x) := by
  intro j k
  have heachi (i : ι) : ∀ᶠ x in 𝓝ˢ (S j ∩ S k),
      ufun j x i = (Tfun j k x).mulVec (ufun k x) i := by
    have he := congrFun (hzero j k) i
    change (∑ l, T j k i l * holomorphicRestriction 𝓘(ℂ, E) inter_subset_right (u k l)) -
      holomorphicRestriction 𝓘(ℂ, E) inter_subset_left (u j i) = 0 at he
    have he' := congrArg ((holomorphicAlongSubring 𝓘(ℂ, E) (S j ∩ S k)).subtype)
      (sub_eq_zero.mp he)
    simp only [map_sum, map_mul] at he'
    have hr (l : ι) :
        (holomorphicRestriction 𝓘(ℂ, E) (inter_subset_right : S j ∩ S k ⊆ S k) (u k l)).val =
          ((fun x => ufun k x l) : Germ (𝓝ˢ (S j ∩ S k)) ℂ) := by
      change restrictFunctionGerm _ (u k l).val = _
      rw [huval k l, restrictFunctionGerm_ofFun]
    have hl :
        (holomorphicRestriction 𝓘(ℂ, E) (inter_subset_left : S j ∩ S k ⊆ S j) (u j i)).val =
          ((fun x => ufun j x i) : Germ (𝓝ˢ (S j ∩ S k)) ℂ) := by
      change restrictFunctionGerm _ (u j i).val = _
      rw [huval j i, restrictFunctionGerm_ofFun]
    change (∑ l, (T j k i l).val *
      (holomorphicRestriction 𝓘(ℂ, E) inter_subset_right (u k l)).val) =
        (holomorphicRestriction 𝓘(ℂ, E) inter_subset_left (u j i)).val at he'
    simp only [hTval, hr, hl] at he'
    rw [functionGerm_mulVec] at he'
    exact (Germ.coe_eq.mp he').symm
  filter_upwards [Filter.eventually_all.mpr heachi] with x hx
  funext i
  exact hx i

/-- Conditional endpoint for a proved ambient coefficient tower: the
actual normalized functions satisfy the prescribed linear transition
equations on a finite open cover of the compact center. The assumptions
are the tower's actual coefficients, their bounds and finite types, plus
Noetherianity of the actual holomorphic point rings. This is not yet a
theorem deriving that tower from all geometric hypotheses of Theorem 3.8. -/
public theorem exists_linear_cover_of_typed_ambient_coefficients
    [CompleteSpace E] [T2Space X] [Fintype J]
    (Z : Set X) (hZ : IsCompact Z) (hcover : Z ⊆ ⋃ j, U j)
    (hZS : ∀ j, Z ∩ U j ⊆ S j)
    (F : ∀ n, AmbientPolynomialFamily (ι := ι) 𝓘(ℂ, E) U (n + 2))
    (s : J → X → EuclideanSpace ℂ ι)
    (hs : ∀ j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ (s j) (U j))
    (hs0 : ∀ j x, x ∈ S j → s j x = 0)
    (R : ℝ) (hR : 0 < R) (A : ℕ → ℝ)
    (hA : Summable (fun n => A n * R ^ (n + 2)))
    (hbound : ∀ n, (F n).Bounded (A n))
    (htyped : ∀ n,
      HasType (quotientRingCover (holomorphicRingCover 𝓘(ℂ, E) S T) (n + 1)) (n + 1)
        (canonicalJetInverse (holomorphicRingCover 𝓘(ℂ, E) S T) (n + 1)
          (ambientCoefficientPrefix S U hU hSU T F n)
          (ambientCoefficientPrefix_nonlinear S U hU hSU T F n)
          (manifoldPolynomialSystem S T U hU hSU s hs)
          (manifoldPolynomialSystem_inIdeal S T U hU hSU s hs hs0)))
    (hnoeth : ∀ j k x, x ∈ S j ∩ S k →
      IsNoetherianRing (HolomorphicAlong 𝓘(ℂ, E) {x}))
    (Tfun : J → J → X → Matrix ι ι ℂ)
    (hTval : ∀ j k i l, (T j k i l).val =
      ((fun x => Tfun j k x i l) : Germ (𝓝ˢ (S j ∩ S k)) ℂ)) :
    ∃ (V : J → Set X) (u : J → X → EuclideanSpace ℂ ι)
        (B : J → X → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι),
      (∀ j, IsOpen (V j)) ∧ (∀ j, V j ⊆ U j) ∧ Z ⊆ ⋃ j, V j ∧
      (∀ j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ (u j) (V j)) ∧
      (∀ j, ContMDiffOn 𝓘(ℂ, E)
        𝓘(ℂ, EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) ∞ (B j) (V j)) ∧
      (∀ j x, x ∈ V j → ‖u j x‖ < R) ∧
      (∀ j x, x ∈ V j → u j x +
        homogeneousPolynomialSeries (fun n => (F n).polynomial j) (x, u j x) = s j x) ∧
      (∀ j x, x ∈ V j → u j x + B j x (u j x) = s j x) ∧
      (∀ j x, x ∈ V j → (u j x = 0 ↔ s j x = 0) ∧ (s j x = 0 → B j x = 0)) ∧
      ∀ j k x, x ∈ V j ∩ V k →
        (fun i => u j x i) = (Tfun j k x).mulVec (fun i => u k x i) := by
  obtain ⟨V₀, u, B, hV₀, hSV₀, hV₀U, hu, hB, hur, heq, hfac, hzero, _, htypes⟩ :=
    exists_actual_system_of_typed_ambient_coefficients S U hU hSU T F s hs hs0
      R hR A hA hbound htyped
  have hcover₀ : Z ⊆ ⋃ j, V₀ j := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover hx)
    exact mem_iUnion.mpr ⟨j, hSV₀ j (hZS j ⟨hx, hj⟩)⟩
  let ug := manifoldPolynomialSystem S T V₀ hV₀ hSV₀ u hu
  have hgzero := actual_system_eq_of_all_positive_types S T ug hnoeth htypes
  have huval : ∀ j i, (ug j i).val =
      ((fun x => u j x i) : Germ (𝓝ˢ (S j)) ℂ) := by
    intro j i
    change ((fun x => normalEuclideanBasis.repr (u j x) i) : Germ (𝓝ˢ (S j)) ℂ) = _
    simp only [normalEuclideanBasis_repr]
  have heqnear := actual_overlap_equations_of_germ_zero S T ug
    (fun j x i => u j x i) huval Tfun hTval hgzero
  have hsmall (j : J) : Z ∩ V₀ j ⊆ S j :=
    fun x hx => hZS j ⟨hx.1, hV₀U j hx.2⟩
  have hUnear : ∀ j i, ∀ᶠ x in 𝓝ˢ (Z ∩ V₀ j),
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun y => u j y i) x := by
    intro j i
    have h := manifold_coordinates_holomorphic_near_set
      (S j) (V₀ j) (hV₀ j) (hSV₀ j) (u j) (hu j) i
    simp only [normalEuclideanBasis_repr] at h
    exact h.filter_mono (nhdsSet_mono (hsmall j))
  have hEnear : ∀ j k, ∀ᶠ x in 𝓝ˢ (Z ∩ (V₀ j ∩ V₀ k)),
      (fun i => u j x i) = (Tfun j k x).mulVec (fun i => u k x i) := by
    intro j k
    have hsub : Z ∩ (V₀ j ∩ V₀ k) ⊆ S j ∩ S k :=
      fun x hx => ⟨hsmall j ⟨hx.1, hx.2.1⟩, hsmall k ⟨hx.1, hx.2.2⟩⟩
    exact (heqnear j k).filter_mono (nhdsSet_mono hsub)
  obtain ⟨V, hV, hVV₀, hcoverV, _, hlinear⟩ :=
    exists_holomorphic_linear_cover 𝓘(ℂ, E) Z hZ V₀ hV₀ hcover₀
      (fun j x i => u j x i) Tfun hUnear hEnear
  exact ⟨V, u, B, hV, fun j => (hVV₀ j).trans (hV₀U j), hcoverV,
    fun j => (hu j).mono (hVV₀ j), fun j => (hB j).mono (hVV₀ j),
    fun j x hx => hur j x (hVV₀ j hx), fun j x hx => heq j x (hVV₀ j hx),
    fun j x hx => hfac j x (hVV₀ j hx), fun j x hx => hzero j x (hVV₀ j hx), hlinear⟩

end Ueda

end Component_CoefficientTowerRealization

/- Component: FixedSectionAnalyticBridge.lean -/
section Component_FixedSectionAnalyticBridge

/-!
# From the fixed section coefficient tower to actual analytic equations

Fixed-domain sections restrict forward to germs along the center patches.
This sends powers of the section ideal into powers of the vanishing ideal;
no converse from stalkwise to global ideal powers is used.  Finite inverse
uniqueness compares a typed finite representative with the one actual
convergent solution.  The overlap types are then read in the genuine
center point ideals and used only for final Krull separation.
-/

open scoped Topology Manifold ContDiff BigOperators
open Set Filter Metric

namespace Ueda

open Theorem38

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

noncomputable section

variable {E X J ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [Fintype ι] [DecidableEq ι]

/-- Forming the actual coefficient polynomial commutes with restriction.
The equality is proved coefficientwise, independently of support lists. -/
public theorem homogeneousGermPolynomial_restrict
    {S V : Set X} (hSV : S ⊆ V) (q : ℕ) (P : X → MvPolynomial ι ℂ)
    (hP : ∀ d, ∀ᶠ x in 𝓝ˢ V,
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun p => (P p).coeff d) x)
    (hPS : ∀ d, ∀ᶠ x in 𝓝ˢ S,
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun p => (P p).coeff d) x) :
    MvPolynomial.map (holomorphicRestriction 𝓘(ℂ, E) hSV)
      (homogeneousGermPolynomial 𝓘(ℂ, E) q P hP) =
        homogeneousGermPolynomial 𝓘(ℂ, E) q P hPS := by
  ext d
  simp only [MvPolynomial.coeff_map, homogeneousGermPolynomial_coeff]
  split_ifs
  · rfl
  · exact map_zero _

variable (Z : Set X) (U : J → Set X) (hU : ∀ j, IsOpen (U j))
  (T : ∀ j k, StalkOverlapPoints Z U j k → Matrix ι ι ℂ)

@[expose] public def sectionCoefficientEncoding
    (F : Σ q, AmbientPolynomialFamily (ι := ι) 𝓘(ℂ, E) U q) :
    LocalPolynomial (fixedSectionStalkCover 𝓘(ℂ, E) Z U hU T) :=
  F.2.toSectionPolynomial Z hU T

@[expose] public def sectionCoefficientPrefix
    (F : ∀ n, AmbientPolynomialFamily (ι := ι) 𝓘(ℂ, E) U (n + 2)) (n : ℕ) :
    LocalPolynomial (fixedSectionStalkCover 𝓘(ℂ, E) Z U hU T) :=
  coefficientPrefix (fixedSectionStalkCover 𝓘(ℂ, E) Z U hU T)
    (sectionCoefficientEncoding Z U hU T)
    (fun k : Fin n => ⟨k.val + 2, F k.val⟩)

public theorem sectionCoefficientPrefix_nonlinear
    (F : ∀ n, AmbientPolynomialFamily (ι := ι) 𝓘(ℂ, E) U (n + 2)) (n : ℕ) :
    NonlinearPrefix (fixedSectionStalkCover 𝓘(ℂ, E) Z U hU T)
      (sectionCoefficientPrefix Z U hU T F n) :=
  coefficientPrefix_nonlinear _ _ _
    (fun k => (F k.val).toSectionPolynomial_homogeneous Z hU T)

/-- Restrict fixed sections to the entire center patch.  This map is used
for local inverse comparison, without assigning it a Ueda type. -/
@[expose] public def restrictSectionSystem
    (x : LocalSystem (fixedSectionStalkCover 𝓘(ℂ, E) Z U hU T))
    (Tg : ∀ j k, Matrix ι ι
      (HolomorphicAlong 𝓘(ℂ, E) ((Z ∩ U j) ∩ (Z ∩ U k)))) :
    LocalSystem (holomorphicRingCover 𝓘(ℂ, E) (fun j => Z ∩ U j) Tg) :=
  fun j i => holomorphicRestriction 𝓘(ℂ, E) inter_subset_right (x j i)

public theorem restrictSectionSystem_inIdeal
    (x : LocalSystem (fixedSectionStalkCover 𝓘(ℂ, E) Z U hU T))
    (hx : InIdeal (fixedSectionStalkCover 𝓘(ℂ, E) Z U hU T) x)
    (Tg : ∀ j k, Matrix ι ι
      (HolomorphicAlong 𝓘(ℂ, E) ((Z ∩ U j) ∩ (Z ∩ U k)))) :
    InIdeal (holomorphicRingCover 𝓘(ℂ, E) (fun j => Z ∩ U j) Tg)
      (restrictSectionSystem Z U hU T x Tg) :=
  hx

/-- Restriction identifies the tower's literal concatenated prefix with
the actual ambient coefficients over the center-patch germ ring. -/
public theorem sectionCoefficientPrefix_restrict_eval
    (F : ∀ n, AmbientPolynomialFamily (ι := ι) 𝓘(ℂ, E) U (n + 2)) (n : ℕ)
    (x : LocalSystem (fixedSectionStalkCover 𝓘(ℂ, E) Z U hU T))
    (Tg : ∀ j k, Matrix ι ι
      (HolomorphicAlong 𝓘(ℂ, E) ((Z ∩ U j) ∩ (Z ∩ U k)))) (j : J) (i : ι) :
    holomorphicRestriction 𝓘(ℂ, E) (inter_subset_right : Z ∩ U j ⊆ U j)
      (polynomialValue (sectionCoefficientPrefix Z U hU T F n j i) (x j)) =
    polynomialValue
      (ambientCoefficientPrefix (fun j => Z ∩ U j) U hU
        (fun _ => inter_subset_right) Tg F n j i)
      (restrictSectionSystem Z U hU T x Tg j) := by
  rw [sectionCoefficientPrefix, coefficientPrefix_eval,
    ambientCoefficientPrefix, coefficientPrefix_eval, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [sectionCoefficientEncoding, AmbientPolynomialFamily.toSectionPolynomial,
    ambientCoefficientEncoding, AmbientPolynomialFamily.toLocalPolynomial,
    polynomialWords_eval]
  let ψ := holomorphicRestriction 𝓘(ℂ, E) (inter_subset_right : Z ∩ U j ⊆ U j)
  have he := MvPolynomial.map_eval ψ (x j : ι → HolomorphicAlong 𝓘(ℂ, E) (U j))
    (homogeneousGermPolynomial 𝓘(ℂ, E) (k.val + 2)
      (fun z => (F k.val).polynomial j z i)
      (fun d => contMDiffOn_near_subset 𝓘(ℂ, E) (hU j) (Subset.refl (U j)) _
        ((F k.val).holomorphic j i d)))
  rw [homogeneousGermPolynomial_restrict inter_subset_right _ _ _
    (fun d => contMDiffOn_near_subset 𝓘(ℂ, E) (hU j) inter_subset_right _
      ((F k.val).holomorphic j i d))] at he
  exact he

/-- Forward restriction preserves the residual order in the actual ideals.
There is no assertion that arbitrary stalkwise orders lift globally. -/
public theorem sectionCoefficientPrefix_restrict_solution
    (F : ∀ n, AmbientPolynomialFamily (ι := ι) 𝓘(ℂ, E) U (n + 2)) (n N : ℕ)
    (x s : LocalSystem (fixedSectionStalkCover 𝓘(ℂ, E) Z U hU T))
    (he : SolvesInverseMod (fixedSectionStalkCover 𝓘(ℂ, E) Z U hU T) N
      (sectionCoefficientPrefix Z U hU T F n) x s)
    (Tg : ∀ j k, Matrix ι ι
      (HolomorphicAlong 𝓘(ℂ, E) ((Z ∩ U j) ∩ (Z ∩ U k)))) :
    SolvesInverseMod (holomorphicRingCover 𝓘(ℂ, E) (fun j => Z ∩ U j) Tg) N
      (ambientCoefficientPrefix (fun j => Z ∩ U j) U hU
        (fun _ => inter_subset_right) Tg F n)
      (restrictSectionSystem Z U hU T x Tg) (restrictSectionSystem Z U hU T s Tg) := by
  intro j i
  have hmap := map_mem_ideal_pow
    (holomorphicRestriction 𝓘(ℂ, E) (inter_subset_right : Z ∩ U j ⊆ U j))
    (sectionCenterIdeal 𝓘(ℂ, E) Z (U j))
    (holomorphicVanishingIdeal 𝓘(ℂ, E) (Z ∩ U j))
    (fun _ hf => hf) (N + 1) (he j i)
  simp only [map_sub, map_add, Eval, Pi.add_apply] at hmap
  rw [sectionCoefficientPrefix_restrict_eval Z U hU T F n x Tg j i] at hmap
  exact hmap

/-- The original defining functions as sections on their fixed domains. -/
@[expose] public def sectionPolynomialSystem
    (s : J → X → EuclideanSpace ℂ ι)
    (hs : ∀ j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ (s j) (U j)) :
    LocalSystem (fixedSectionStalkCover 𝓘(ℂ, E) Z U hU T) := fun j i =>
  HolomorphicAlong.ofFun 𝓘(ℂ, E) (fun x => normalEuclideanBasis.repr (s j x) i)
    (manifold_coordinates_holomorphic_near_set (U j) (U j) (hU j) (Subset.refl _)
      (s j) (hs j) i)

public theorem sectionPolynomialSystem_inIdeal
    (s : J → X → EuclideanSpace ℂ ι)
    (hs : ∀ j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ (s j) (U j))
    (hs0 : ∀ j x, x ∈ Z ∩ U j → s j x = 0) :
    InIdeal (fixedSectionStalkCover 𝓘(ℂ, E) Z U hU T)
      (sectionPolynomialSystem Z U hU T s hs) := by
  intro j i
  change sectionPolynomialSystem Z U hU T s hs j i ∈
    sectionCenterIdeal 𝓘(ℂ, E) Z (U j)
  rw [mem_sectionCenterIdeal]
  intro x hx
  change normalEuclideanBasis.repr (s j x) i = 0
  simp [hs0 j x hx]

public theorem sectionPolynomialSystem_restrict
    (s : J → X → EuclideanSpace ℂ ι)
    (hs : ∀ j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ (s j) (U j))
    (Tg : ∀ j k, Matrix ι ι
      (HolomorphicAlong 𝓘(ℂ, E) ((Z ∩ U j) ∩ (Z ∩ U k)))) :
    restrictSectionSystem Z U hU T (sectionPolynomialSystem Z U hU T s hs) Tg =
      manifoldPolynomialSystem (fun j => Z ∩ U j) Tg U hU
        (fun _ => inter_subset_right) s hs := by
  rfl

/-- A typed finite representative and the actual analytic inverse agree
after forward restriction, by the unique inverse in the finite quotient. -/
public theorem exists_typed_section_representative_agrees
    (F : ∀ n, AmbientPolynomialFamily (ι := ι) 𝓘(ℂ, E) U (n + 2)) (n : ℕ)
    (s : LocalSystem (fixedSectionStalkCover 𝓘(ℂ, E) Z U hU T))
    (hs : InIdeal (fixedSectionStalkCover 𝓘(ℂ, E) Z U hU T) s)
    (Tg : ∀ j k, Matrix ι ι
      (HolomorphicAlong 𝓘(ℂ, E) ((Z ∩ U j) ∩ (Z ∩ U k))))
    (u : LocalSystem (holomorphicRingCover 𝓘(ℂ, E) (fun j => Z ∩ U j) Tg))
    (hjet : canonicalJetInverse
      (holomorphicRingCover 𝓘(ℂ, E) (fun j => Z ∩ U j) Tg) (n + 1)
      (ambientCoefficientPrefix (fun j => Z ∩ U j) U hU
        (fun _ => inter_subset_right) Tg F n)
      (ambientCoefficientPrefix_nonlinear (fun j => Z ∩ U j) U hU
        (fun _ => inter_subset_right) Tg F n)
      (restrictSectionSystem Z U hU T s Tg)
      (restrictSectionSystem_inIdeal Z U hU T s hs Tg) =
        projectSystem (holomorphicRingCover 𝓘(ℂ, E) (fun j => Z ∩ U j) Tg) (n + 1) u)
    (ht : HasType (quotientRingCover (fixedSectionStalkCover 𝓘(ℂ, E) Z U hU T) (n + 1))
      (n + 1) (canonicalJetInverse (fixedSectionStalkCover 𝓘(ℂ, E) Z U hU T) (n + 1)
        (sectionCoefficientPrefix Z U hU T F n)
        (sectionCoefficientPrefix_nonlinear Z U hU T F n) s hs)) :
    ∃ x : LocalSystem (fixedSectionStalkCover 𝓘(ℂ, E) Z U hU T),
      InIdeal (fixedSectionStalkCover 𝓘(ℂ, E) Z U hU T) x ∧
      HasType (fixedSectionStalkCover 𝓘(ℂ, E) Z U hU T) (n + 1) x ∧
      Agree (holomorphicRingCover 𝓘(ℂ, E) (fun j => Z ∩ U j) Tg) (n + 2)
        (restrictSectionSystem Z U hU T x Tg) u := by
  obtain ⟨x, hx, he, htx, _⟩ := exists_typed_original_inverse_mod
    (fixedSectionStalkCover 𝓘(ℂ, E) Z U hU T) (n + 1) (n + 1) (n + 1)
    le_rfl le_rfl (sectionCoefficientPrefix Z U hU T F n)
    (sectionCoefficientPrefix_nonlinear Z U hU T F n) s hs ht
  have hxe := sectionCoefficientPrefix_restrict_solution Z U hU T F n (n + 1) x s he Tg
  have hcan := canonical_jet_agrees_of_mod
    (holomorphicRingCover 𝓘(ℂ, E) (fun j => Z ∩ U j) Tg) (n + 1)
    (ambientCoefficientPrefix (fun j => Z ∩ U j) U hU (fun _ => inter_subset_right) Tg F n)
    (ambientCoefficientPrefix_nonlinear (fun j => Z ∩ U j) U hU
      (fun _ => inter_subset_right) Tg F n)
    (restrictSectionSystem Z U hU T s Tg) (restrictSectionSystem Z U hU T x Tg)
    (restrictSectionSystem_inIdeal Z U hU T s hs Tg)
    (restrictSectionSystem_inIdeal Z U hU T x hx Tg) hxe
  refine ⟨x, hx, htx, ?_⟩
  intro j i
  exact Ideal.Quotient.eq.mp (congrFun (congrFun (hcan.symm.trans hjet) j) i)

/-- A genuine center-stalk type and a forward-restricted inverse
congruence give the pointwise maximal-ideal order needed for separation.
This weaker final order is not used as the definition of Ueda type. -/
public theorem point_discrepancy_mem_of_typed_approximation
    (n : ℕ)
    (x : LocalSystem (fixedSectionStalkCover 𝓘(ℂ, E) Z U hU T))
    (ht : HasType (fixedSectionStalkCover 𝓘(ℂ, E) Z U hU T) (n + 1) x)
    (Tg : ∀ j k, Matrix ι ι
      (HolomorphicAlong 𝓘(ℂ, E) ((Z ∩ U j) ∩ (Z ∩ U k))))
    (u : LocalSystem (holomorphicRingCover 𝓘(ℂ, E) (fun j => Z ∩ U j) Tg))
    (hag : Agree (holomorphicRingCover 𝓘(ℂ, E) (fun j => Z ∩ U j) Tg) (n + 2)
      (restrictSectionSystem Z U hU T x Tg) u)
    (j k : J) (p : StalkOverlapPoints Z U j k) (i : ι) :
    (∑ l, holomorphicConstant 𝓘(ℂ, E) ({(p : X)} : Set X) (T j k p i l) *
      holomorphicRestriction 𝓘(ℂ, E)
        (singleton_subset_iff.mpr (show (p : X) ∈ Z ∩ U k from
          ⟨p.property.1, p.property.2.2⟩)) (u k l)) -
      holomorphicRestriction 𝓘(ℂ, E)
        (singleton_subset_iff.mpr (show (p : X) ∈ Z ∩ U j from
          ⟨p.property.1, p.property.2.1⟩)) (u j i) ∈
      holomorphicVanishingIdeal 𝓘(ℂ, E) ({(p : X)} : Set X) ^ (n + 2) := by
  let K := holomorphicVanishingIdeal 𝓘(ℂ, E) ({(p : X)} : Set X) ^ (n + 2)
  let π := Ideal.Quotient.mk K
  have hpt (a : J) (ha : (p : X) ∈ Z ∩ U a) (l : ι) :
      π (sectionPointRestriction 𝓘(ℂ, E) (U a) (p : X) ha.2 (x a l)) =
        π (holomorphicRestriction 𝓘(ℂ, E) (singleton_subset_iff.mpr ha) (u a l)) := by
    apply Ideal.Quotient.eq.mpr
    have h := stalkwiseOrder_of_global_power 𝓘(ℂ, E) (n + 2) _ (hag a l) (p : X) ha
    simpa only [restrictSectionSystem, map_sub, holomorphicRestriction_trans,
      sectionPointRestriction] using h
  have hmap := map_mem_ideal_pow
    (Pi.evalRingHom (fun p : StalkOverlapPoints Z U j k =>
      HolomorphicAlong 𝓘(ℂ, E) ({(p : X)} : Set X)) p)
    ((fixedSectionStalkCover 𝓘(ℂ, E) Z U hU T).overlapIdeal j k)
    (holomorphicVanishingIdeal 𝓘(ℂ, E) ({(p : X)} : Set X))
    (fun f hf => centerStalkIdeal_le_maximal 𝓘(ℂ, E) Z (p : X) p.property.1 (hf p))
    (n + 2) (ht j k i)
  change Discrepancy (fixedSectionStalkCover 𝓘(ℂ, E) Z U hU T) x j k i p ∈ K at hmap
  change ((∑ l, fun q : StalkOverlapPoints Z U j k =>
    holomorphicConstant 𝓘(ℂ, E) ({(q : X)} : Set X) (T j k q i l) *
      sectionPointRestriction 𝓘(ℂ, E) (U k) (q : X) q.property.2.2 (x k l)) p -
      sectionPointRestriction 𝓘(ℂ, E) (U j) (p : X) p.property.2.1 (x j i)) ∈ K at hmap
  rw [Finset.sum_apply] at hmap
  have hzero := Ideal.Quotient.eq_zero_iff_mem.mpr hmap
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π _ = 0
  change π ((∑ l,
      holomorphicConstant 𝓘(ℂ, E) ({(p : X)} : Set X) (T j k p i l) *
      sectionPointRestriction 𝓘(ℂ, E) (U k) (p : X) p.property.2.2 (x k l)) -
      sectionPointRestriction 𝓘(ℂ, E) (U j) (p : X) p.property.2.1 (x j i)) = 0 at hzero
  simp only [map_sub, map_sum, map_mul] at hzero ⊢
  simpa only [hpt k ⟨p.property.1, p.property.2.2⟩,
    hpt j ⟨p.property.1, p.property.2.1⟩] using hzero

/-- The actual point germs satisfy the prescribed constant transition.
Each finite approximation is in the fixed section model, and Krull is
applied only in the actual ambient point local ring. -/
public theorem point_germ_equations_of_typed_section_approximations
    (Tg : ∀ j k, Matrix ι ι
      (HolomorphicAlong 𝓘(ℂ, E) ((Z ∩ U j) ∩ (Z ∩ U k))))
    (u : LocalSystem (holomorphicRingCover 𝓘(ℂ, E) (fun j => Z ∩ U j) Tg))
    (hnoeth : ∀ p ∈ Z, IsNoetherianRing (HolomorphicAlong 𝓘(ℂ, E) ({p} : Set X)))
    (happrox : ∀ n, ∃ x : LocalSystem (fixedSectionStalkCover 𝓘(ℂ, E) Z U hU T),
      HasType (fixedSectionStalkCover 𝓘(ℂ, E) Z U hU T) (n + 1) x ∧
      Agree (holomorphicRingCover 𝓘(ℂ, E) (fun j => Z ∩ U j) Tg) (n + 2)
        (restrictSectionSystem Z U hU T x Tg) u) :
    ∀ (j k : J) (p : StalkOverlapPoints Z U j k) (i : ι),
      (∑ l, holomorphicConstant 𝓘(ℂ, E) ({(p : X)} : Set X) (T j k p i l) *
        holomorphicRestriction 𝓘(ℂ, E)
          (singleton_subset_iff.mpr (show (p : X) ∈ Z ∩ U k from
            ⟨p.property.1, p.property.2.2⟩)) (u k l)) -
        holomorphicRestriction 𝓘(ℂ, E)
          (singleton_subset_iff.mpr (show (p : X) ∈ Z ∩ U j from
            ⟨p.property.1, p.property.2.1⟩)) (u j i) = 0 := by
  intro j k p i
  letI := hnoeth (p : X) p.property.1
  apply holomorphicAlong_point_eq_of_all_orders 𝓘(ℂ, E) (p : X)
  intro n
  obtain ⟨x, ht, ha⟩ := happrox n
  have h := point_discrepancy_mem_of_typed_approximation Z U hU T n x ht Tg u ha j k p i
  simpa only [sub_zero] using
    Ideal.pow_le_pow_right (I := holomorphicVanishingIdeal 𝓘(ℂ, E) ({(p : X)} : Set X))
      (by omega : n ≤ n + 2) h

/-- Point-germ equality gives an actual constant-matrix equation on a
neighborhood of each center-overlap point.  No extension of the matrix
function away from the center is an input. -/
public theorem actual_point_equations_of_typed_section_approximations
    (Tg : ∀ j k, Matrix ι ι
      (HolomorphicAlong 𝓘(ℂ, E) ((Z ∩ U j) ∩ (Z ∩ U k))))
    (u : LocalSystem (holomorphicRingCover 𝓘(ℂ, E) (fun j => Z ∩ U j) Tg))
    (ufun : J → X → ι → ℂ)
    (huval : ∀ j i, (u j i).val =
      ((fun x => ufun j x i) : Germ (𝓝ˢ (Z ∩ U j)) ℂ))
    (hnoeth : ∀ p ∈ Z, IsNoetherianRing (HolomorphicAlong 𝓘(ℂ, E) ({p} : Set X)))
    (happrox : ∀ n, ∃ x : LocalSystem (fixedSectionStalkCover 𝓘(ℂ, E) Z U hU T),
      HasType (fixedSectionStalkCover 𝓘(ℂ, E) Z U hU T) (n + 1) x ∧
      Agree (holomorphicRingCover 𝓘(ℂ, E) (fun j => Z ∩ U j) Tg) (n + 2)
        (restrictSectionSystem Z U hU T x Tg) u) :
    ∀ (j k : J) (p : StalkOverlapPoints Z U j k),
      ∀ᶠ x in 𝓝 (p : X), ufun j x = (T j k p).mulVec (ufun k x) := by
  have hg := point_germ_equations_of_typed_section_approximations Z U hU T Tg u hnoeth happrox
  intro j k p
  have heachi (i : ι) : ∀ᶠ x in 𝓝 (p : X),
      ufun j x i = (T j k p).mulVec (ufun k x) i := by
    have he := congrArg ((holomorphicAlongSubring 𝓘(ℂ, E) ({(p : X)} : Set X)).subtype)
      (sub_eq_zero.mp (hg j k p i))
    simp only [map_sum, map_mul] at he
    have hr (a : J) (ha : (p : X) ∈ Z ∩ U a) (l : ι) :
        (holomorphicRestriction 𝓘(ℂ, E) (singleton_subset_iff.mpr ha) (u a l)).val =
          ((fun x => ufun a x l) : Germ (𝓝ˢ ({(p : X)} : Set X)) ℂ) := by
      change restrictFunctionGerm _ (u a l).val = _
      rw [huval a l, restrictFunctionGerm_ofFun]
    change (∑ l, ((fun _ : X => T j k p i l) : Germ (𝓝ˢ ({(p : X)} : Set X)) ℂ) *
        (holomorphicRestriction 𝓘(ℂ, E)
          (singleton_subset_iff.mpr (show (p : X) ∈ Z ∩ U k from
            ⟨p.property.1, p.property.2.2⟩)) (u k l)).val) =
        (holomorphicRestriction 𝓘(ℂ, E)
          (singleton_subset_iff.mpr (show (p : X) ∈ Z ∩ U j from
            ⟨p.property.1, p.property.2.1⟩)) (u j i)).val at he
    simp only [hr k ⟨p.property.1, p.property.2.2⟩,
      hr j ⟨p.property.1, p.property.2.1⟩] at he
    rw [functionGerm_mulVec] at he
    simpa only [Filter.EventuallyEq, nhdsSet_singleton] using (Germ.coe_eq.mp he).symm
  filter_upwards [Filter.eventually_all.mpr heachi] with x hx
  funext i
  exact hx i

/-- The analytic endpoint for a bounded typed coefficient tower in the
fixed-section/product-stalk model.  It constructs one actual normalized
system on neighborhoods of the entire center patches.  The same functions
satisfy the original constant transition at every center-overlap point.

The hypotheses retain the actual bounded coefficient functions, their
proved canonical finite types, and Noetherianity of the actual ambient
holomorphic point rings.  No analytic realization, finite-jet agreement,
stalk-to-global ideal-power converse, or extension of T is assumed. -/
public theorem exists_normalized_system_of_typed_section_coefficients
    [CompleteSpace E]
    (F : ∀ n, AmbientPolynomialFamily (ι := ι) 𝓘(ℂ, E) U (n + 2))
    (s : J → X → EuclideanSpace ℂ ι)
    (hs : ∀ j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ (s j) (U j))
    (hs0 : ∀ j x, x ∈ Z ∩ U j → s j x = 0)
    (R : ℝ) (hR : 0 < R) (A : ℕ → ℝ)
    (hA : Summable (fun n => A n * R ^ (n + 2)))
    (hbound : ∀ n, (F n).Bounded (A n))
    (htyped : ∀ n,
      HasType (quotientRingCover (fixedSectionStalkCover 𝓘(ℂ, E) Z U hU T) (n + 1)) (n + 1)
        (canonicalJetInverse (fixedSectionStalkCover 𝓘(ℂ, E) Z U hU T) (n + 1)
          (sectionCoefficientPrefix Z U hU T F n)
          (sectionCoefficientPrefix_nonlinear Z U hU T F n)
          (sectionPolynomialSystem Z U hU T s hs)
          (sectionPolynomialSystem_inIdeal Z U hU T s hs hs0)))
    (hnoeth : ∀ p ∈ Z, IsNoetherianRing (HolomorphicAlong 𝓘(ℂ, E) ({p} : Set X))) :
    ∃ (V : J → Set X) (u : J → X → EuclideanSpace ℂ ι)
        (B : J → X → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι),
      (∀ j, IsOpen (V j)) ∧ (∀ j, Z ∩ U j ⊆ V j) ∧ (∀ j, V j ⊆ U j) ∧
      (∀ j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ (u j) (V j)) ∧
      (∀ j, ContMDiffOn 𝓘(ℂ, E)
        𝓘(ℂ, EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) ∞ (B j) (V j)) ∧
      (∀ j x, x ∈ V j → ‖u j x‖ < R) ∧
      (∀ j x, x ∈ V j → u j x +
        homogeneousPolynomialSeries (fun n => (F n).polynomial j) (x, u j x) = s j x) ∧
      (∀ j x, x ∈ V j → u j x + B j x (u j x) = s j x) ∧
      (∀ j x, x ∈ V j → (u j x = 0 ↔ s j x = 0) ∧ (s j x = 0 → B j x = 0)) ∧
      (∀ j x, x ∈ Z ∩ U j → u j x = 0 ∧ B j x = 0) ∧
      ∀ (j k : J) (p : StalkOverlapPoints Z U j k),
        ∀ᶠ x in 𝓝 (p : X), (fun i => u j x i) = (T j k p).mulVec (fun i => u k x i) := by
  let S : J → Set X := fun j => Z ∩ U j
  -- These matrices are irrelevant to the chartwise inverse construction;
  -- the actual transition T is used only in the product point-stalk type.
  let Tg : ∀ j k, Matrix ι ι (HolomorphicAlong 𝓘(ℂ, E) (S j ∩ S k)) := fun _ _ => 0
  obtain ⟨V, u, B, hV, hSV, hVU, hu, hB, hur, heq, hfac, hzero, hcenter, hjets⟩ :=
    exists_manifold_polynomial_cover_with_all_jets S Tg
      (fun j n => (F n).polynomial j) s U hU (fun _ => inter_subset_right) hs hs0
      R hR A hA (fun j n => (F n).homogeneous j) (fun j n => (F n).holomorphic j)
      (fun j n x hx => hbound n j x hx)
  let ug := manifoldPolynomialSystem S Tg V hV hSV u hu
  let sg := sectionPolynomialSystem Z U hU T s hs
  have hsg := sectionPolynomialSystem_inIdeal Z U hU T s hs hs0
  have happrox : ∀ n, ∃ x : LocalSystem (fixedSectionStalkCover 𝓘(ℂ, E) Z U hU T),
      HasType (fixedSectionStalkCover 𝓘(ℂ, E) Z U hU T) (n + 1) x ∧
      Agree (holomorphicRingCover 𝓘(ℂ, E) S Tg) (n + 2)
        (restrictSectionSystem Z U hU T x Tg) ug := by
    intro n
    have hc := (ambientCoefficientPrefix_canonical_eq S U hU (fun _ => inter_subset_right)
      Tg F n (restrictSectionSystem Z U hU T sg Tg)
      (restrictSectionSystem_inIdeal Z U hU T sg hsg Tg)).trans (hjets n)
    obtain ⟨x, _, ht, hag⟩ := exists_typed_section_representative_agrees Z U hU T F n
      sg hsg Tg ug hc (htyped n)
    exact ⟨x, ht, hag⟩
  have huval : ∀ j i, (ug j i).val =
      ((fun x => u j x i) : Germ (𝓝ˢ (Z ∩ U j)) ℂ) := by
    intro j i
    change ((fun x => normalEuclideanBasis.repr (u j x) i) : Germ (𝓝ˢ (Z ∩ U j)) ℂ) = _
    simp only [normalEuclideanBasis_repr]
  exact ⟨V, u, B, hV, hSV, hVU, hu, hB, hur, heq, hfac, hzero, hcenter,
    actual_point_equations_of_typed_section_approximations Z U hU T Tg ug
      (fun j x i => u j x i) huval hnoeth happrox⟩

end

end Ueda

end Component_FixedSectionAnalyticBridge

/- Component: AnalyticDefiningIdeal.lean -/
section Component_AnalyticDefiningIdeal

/-!
# The actual normalized functions retain the center ideal and frame

The analytic factorization is converted to a matrix equation in the actual
holomorphic point ring.  Both the normal coordinates and every matrix
entry vanish on the whole center near the point.  Applying the proved
near-identity matrix lemma therefore preserves the genuine center ideal
and the conormal frame, not merely the pointwise zero locus.
-/

open scoped Topology Manifold ContDiff BigOperators
open Set Filter Metric

namespace Ueda

open Theorem38

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

noncomputable section

variable {E X J ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [Fintype ι] [DecidableEq ι]

/-- Actual coordinate point germs of a holomorphic normal-valued map. -/
@[expose] public def manifoldPointCoordinates
    (V : Set X) (hV : IsOpen V) (f : X → EuclideanSpace ℂ ι)
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ f V)
    (p : X) (hp : p ∈ V) : ι → HolomorphicAlong 𝓘(ℂ, E) ({p} : Set X) := fun i =>
  HolomorphicAlong.ofFun 𝓘(ℂ, E) (fun x => normalEuclideanBasis.repr (f x) i)
    (manifold_coordinates_holomorphic_near_set ({p} : Set X) V hV
      (singleton_subset_iff.mpr hp) f hf i)

@[simp] public theorem manifoldPointCoordinates_val
    (V : Set X) (hV : IsOpen V) (f : X → EuclideanSpace ℂ ι)
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ f V)
    (p : X) (hp : p ∈ V) (i : ι) :
    (manifoldPointCoordinates V hV f hf p hp i).val =
      ((fun x => f x i) : Germ (𝓝ˢ ({p} : Set X)) ℂ) := by
  simp only [manifoldPointCoordinates, HolomorphicAlong.ofFun, normalEuclideanBasis_repr]

/-- Holomorphic scalar entries of the actual operator-valued factor. -/
public theorem contMDiffOn_operator_entry
    (V : Set X)
    (B : X → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (hB : ContMDiffOn 𝓘(ℂ, E)
      𝓘(ℂ, EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) ∞ B V) (i l : ι) :
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun x => B x (normalEuclideanBasis l) i) V :=
  (EuclideanSpace.proj (𝕜 := ℂ) i).contMDiff.comp_contMDiffOn
    (hB.clm_apply contMDiffOn_const)

@[expose] public def manifoldPointOperatorMatrix
    (V : Set X) (hV : IsOpen V)
    (B : X → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (hB : ContMDiffOn 𝓘(ℂ, E)
      𝓘(ℂ, EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) ∞ B V)
    (p : X) (hp : p ∈ V) : Matrix ι ι (HolomorphicAlong 𝓘(ℂ, E) ({p} : Set X)) :=
  fun i l => HolomorphicAlong.ofFun 𝓘(ℂ, E) (fun x => B x (normalEuclideanBasis l) i)
    (contMDiffOn_holomorphic_near_set ({p} : Set X) V hV (singleton_subset_iff.mpr hp) _
      (contMDiffOn_operator_entry V B hB i l))

public theorem normal_operator_matrix_mulVec
    (B : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (v : EuclideanSpace ℂ ι) (i : ι) :
    (∑ l, B (normalEuclideanBasis l) i * v l) = B v i := by
  have h := congrFun (LinearMap.toMatrix_mulVec_repr
    normalEuclideanBasis normalEuclideanBasis B.toLinearMap v) i
  simpa only [LinearMap.toMatrix_apply, Matrix.mulVec_apply_eq_sum,
    normalEuclideanBasis_repr, ContinuousLinearMap.coe_coe] using h

public theorem manifoldPointOperatorMatrix_mulVec_val
    (V : Set X) (hV : IsOpen V)
    (u : X → EuclideanSpace ℂ ι)
    (hu : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ u V)
    (B : X → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (hB : ContMDiffOn 𝓘(ℂ, E)
      𝓘(ℂ, EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) ∞ B V)
    (p : X) (hp : p ∈ V) (i : ι) :
    ((manifoldPointOperatorMatrix V hV B hB p hp).mulVec
      (manifoldPointCoordinates V hV u hu p hp) i).val =
        ((fun x => B x (u x) i) : Germ (𝓝ˢ ({p} : Set X)) ℂ) := by
  change (holomorphicAlongSubring 𝓘(ℂ, E) ({p} : Set X)).subtype
    ((manifoldPointOperatorMatrix V hV B hB p hp).mulVec
      (manifoldPointCoordinates V hV u hu p hp) i) = _
  simp only [Matrix.mulVec_apply_eq_sum, map_sum, map_mul]
  change (∑ l, ((fun x => B x (normalEuclideanBasis l) i) : Germ (𝓝ˢ ({p} : Set X)) ℂ) *
      (manifoldPointCoordinates V hV u hu p hp l).val) = _
  simp only [manifoldPointCoordinates_val]
  rw [functionGerm_mulVec (𝓝ˢ ({p} : Set X))
    (fun x i l => B x (normalEuclideanBasis l) i) (fun x l => u x l) i]
  congr 1
  funext x
  exact normal_operator_matrix_mulVec (B x) (u x) i

/-- The analytic identity is the actual near-identity matrix identity in
the point ring. -/
public theorem manifoldPointCoordinates_factorization
    (V : Set X) (hV : IsOpen V) (s u : X → EuclideanSpace ℂ ι)
    (hs : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ s V)
    (hu : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ u V)
    (B : X → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (hB : ContMDiffOn 𝓘(ℂ, E)
      𝓘(ℂ, EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) ∞ B V)
    (hfac : ∀ x ∈ V, u x + B x (u x) = s x) (p : X) (hp : p ∈ V) :
    manifoldPointCoordinates V hV s hs p hp =
      (1 + manifoldPointOperatorMatrix V hV B hB p hp).mulVec
        (manifoldPointCoordinates V hV u hu p hp) := by
  rw [Matrix.add_mulVec, Matrix.one_mulVec]
  funext i
  apply Subtype.ext
  change (manifoldPointCoordinates V hV s hs p hp i).val =
    (manifoldPointCoordinates V hV u hu p hp i).val +
      ((manifoldPointOperatorMatrix V hV B hB p hp).mulVec
        (manifoldPointCoordinates V hV u hu p hp) i).val
  rw [manifoldPointCoordinates_val, manifoldPointCoordinates_val,
    manifoldPointOperatorMatrix_mulVec_val]
  change ((fun x => s x i) : Germ (𝓝ˢ ({p} : Set X)) ℂ) =
    ((fun x => u x i + B x (u x) i) : Germ (𝓝ˢ ({p} : Set X)) ℂ)
  apply Germ.coe_eq.mpr
  have hneigh : V ∈ 𝓝ˢ ({p} : Set X) := by simpa only [nhdsSet_singleton] using hV.mem_nhds hp
  filter_upwards [hneigh] with x hx
  exact (congrArg (fun v : EuclideanSpace ℂ ι => v i) (hfac x hx)).symm

/-- The proper center ideal is used in both the generation statement and
the first-order framing statement.  Whole-center vanishing supplies its
membership conditions directly. -/
public theorem analytic_normalization_preserves_center_stalk
    (Z V : Set X) (hV : IsOpen V) (s u : X → EuclideanSpace ℂ ι)
    (hs : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ s V)
    (hu : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ u V)
    (B : X → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (hB : ContMDiffOn 𝓘(ℂ, E)
      𝓘(ℂ, EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) ∞ B V)
    (hfac : ∀ x ∈ V, u x + B x (u x) = s x)
    (hu0 : ∀ x ∈ Z ∩ V, u x = 0) (hB0 : ∀ x ∈ Z ∩ V, B x = 0)
    (p : X) (hp : p ∈ Z ∩ V)
    (hgen : Ideal.span (Set.range (manifoldPointCoordinates V hV s hs p hp.2)) =
      centerStalkIdeal 𝓘(ℂ, E) Z p) :
    Ideal.span (Set.range (manifoldPointCoordinates V hV u hu p hp.2)) =
      centerStalkIdeal 𝓘(ℂ, E) Z p ∧
      ∀ i, manifoldPointCoordinates V hV u hu p hp.2 i -
        manifoldPointCoordinates V hV s hs p hp.2 i ∈ centerStalkIdeal 𝓘(ℂ, E) Z p ^ 2 := by
  have hneigh : V ∈ 𝓝[Z] p := nhdsWithin_le_nhds (hV.mem_nhds hp.2)
  have huJ (i : ι) : manifoldPointCoordinates V hV u hu p hp.2 i ∈
      centerStalkIdeal 𝓘(ℂ, E) Z p := by
    rw [mem_centerStalkIdeal_representative 𝓘(ℂ, E) Z p _
      (fun x => u x i) (manifoldPointCoordinates_val V hV u hu p hp.2 i).symm]
    filter_upwards [hneigh, self_mem_nhdsWithin] with x hxV hxZ
    simp [hu0 x ⟨hxZ, hxV⟩]
  have hBJ (i l : ι) : manifoldPointOperatorMatrix V hV B hB p hp.2 i l ∈
      centerStalkIdeal 𝓘(ℂ, E) Z p := by
    rw [mem_centerStalkIdeal_representative 𝓘(ℂ, E) Z p _
      (fun x => B x (normalEuclideanBasis l) i) rfl]
    filter_upwards [hneigh, self_mem_nhdsWithin] with x hxV hxZ
    simp [hB0 x ⟨hxZ, hxV⟩]
  exact holomorphic_normalization_preserves_defining_ideal 𝓘(ℂ, E) p
    (centerStalkIdeal 𝓘(ℂ, E) Z p)
    (ne_top_of_le_ne_top (holomorphicVanishingIdeal_point_ne_top 𝓘(ℂ, E) p)
      (centerStalkIdeal_le_maximal 𝓘(ℂ, E) Z p hp.1))
    (manifoldPointCoordinates V hV s hs p hp.2)
    (manifoldPointCoordinates V hV u hu p hp.2)
    (manifoldPointOperatorMatrix V hV B hB p hp.2)
    (manifoldPointCoordinates_factorization V hV s u hs hu B hB hfac p hp.2)
    hgen huJ hBJ

/-- The section-ring source and the actual point coordinates have the
same point germs.  This connects Condition I's fixed section generators
to the analytic defining-ideal statement. -/
public theorem manifoldPointCoordinates_sectionPolynomialSystem
    (Z : Set X) (U : J → Set X) (hU : ∀ j, IsOpen (U j))
    (T : ∀ j k, StalkOverlapPoints Z U j k → Matrix ι ι ℂ)
    (s : J → X → EuclideanSpace ℂ ι)
    (hs : ∀ j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ (s j) (U j))
    (j : J) (p : X) (hp : p ∈ U j) :
    manifoldPointCoordinates (U j) (hU j) (s j) (hs j) p hp =
      fun i => sectionPointRestriction 𝓘(ℂ, E) (U j) p hp
        (sectionPolynomialSystem Z U hU T s hs j i) := by
  rfl

/-- A bounded typed fixed-section coefficient tower produces actual
defining functions of the same center, with the same first-order frame,
and the prescribed local constant linear transitions.

The generation hypothesis is Condition I for the original functions; it
is not a hypothesis that the new functions already generate the ideal.
Generation and the square-ideal congruence are proved from the constructed
analytic near-identity factorization. -/
public theorem exists_defining_system_of_typed_section_coefficients
    [CompleteSpace E]
    (Z : Set X) (U : J → Set X) (hU : ∀ j, IsOpen (U j))
    (T : ∀ j k, StalkOverlapPoints Z U j k → Matrix ι ι ℂ)
    (F : ∀ n, AmbientPolynomialFamily (ι := ι) 𝓘(ℂ, E) U (n + 2))
    (s : J → X → EuclideanSpace ℂ ι)
    (hs : ∀ j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ (s j) (U j))
    (hs0 : ∀ j x, x ∈ Z ∩ U j → s j x = 0)
    (hgen : ∀ (j : J) (p : X) (hp : p ∈ Z ∩ U j),
      Ideal.span (Set.range (manifoldPointCoordinates (U j) (hU j) (s j) (hs j) p hp.2)) =
        centerStalkIdeal 𝓘(ℂ, E) Z p)
    (R : ℝ) (hR : 0 < R) (A : ℕ → ℝ)
    (hA : Summable (fun n => A n * R ^ (n + 2)))
    (hbound : ∀ n, (F n).Bounded (A n))
    (htyped : ∀ n,
      HasType (quotientRingCover (fixedSectionStalkCover 𝓘(ℂ, E) Z U hU T) (n + 1)) (n + 1)
        (canonicalJetInverse (fixedSectionStalkCover 𝓘(ℂ, E) Z U hU T) (n + 1)
          (sectionCoefficientPrefix Z U hU T F n)
          (sectionCoefficientPrefix_nonlinear Z U hU T F n)
          (sectionPolynomialSystem Z U hU T s hs)
          (sectionPolynomialSystem_inIdeal Z U hU T s hs hs0)))
    (hnoeth : ∀ p ∈ Z, IsNoetherianRing (HolomorphicAlong 𝓘(ℂ, E) ({p} : Set X))) :
    ∃ (V : J → Set X) (u : J → X → EuclideanSpace ℂ ι)
        (B : J → X → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
        (hV : ∀ j, IsOpen (V j)) (hZV : ∀ j, Z ∩ U j ⊆ V j)
        (_hVU : ∀ j, V j ⊆ U j)
        (hu : ∀ j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ (u j) (V j))
        (_hB : ∀ j, ContMDiffOn 𝓘(ℂ, E)
          𝓘(ℂ, EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) ∞ (B j) (V j)),
      (∀ j x, x ∈ V j → ‖u j x‖ < R) ∧
      (∀ j x, x ∈ V j → u j x +
        homogeneousPolynomialSeries (fun n => (F n).polynomial j) (x, u j x) = s j x) ∧
      (∀ j x, x ∈ V j → u j x + B j x (u j x) = s j x) ∧
      (∀ j x, x ∈ V j → (u j x = 0 ↔ s j x = 0) ∧ (s j x = 0 → B j x = 0)) ∧
      (∀ j x, x ∈ Z ∩ U j → u j x = 0 ∧ B j x = 0) ∧
      (∀ (j : J) (p : X) (hp : p ∈ Z ∩ U j),
        Ideal.span (Set.range (manifoldPointCoordinates (V j) (hV j) (u j) (hu j) p (hZV j hp))) =
          centerStalkIdeal 𝓘(ℂ, E) Z p ∧
        ∀ i, manifoldPointCoordinates (V j) (hV j) (u j) (hu j) p (hZV j hp) i -
          manifoldPointCoordinates (U j) (hU j) (s j) (hs j) p hp.2 i ∈
            centerStalkIdeal 𝓘(ℂ, E) Z p ^ 2) ∧
      ∀ (j k : J) (p : StalkOverlapPoints Z U j k),
        ∀ᶠ x in 𝓝 (p : X), (fun i => u j x i) = (T j k p).mulVec (fun i => u k x i) := by
  obtain ⟨V, u, B, hV, hZV, hVU, hu, hB, hur, heq, hfac, hzero, hcenter, hlinear⟩ :=
    exists_normalized_system_of_typed_section_coefficients Z U hU T F s hs hs0
      R hR A hA hbound htyped hnoeth
  refine ⟨V, u, B, hV, hZV, hVU, hu, hB, hur, heq, hfac, hzero, hcenter, ?_, hlinear⟩
  intro j p hp
  exact analytic_normalization_preserves_center_stalk Z (V j) (hV j) (s j) (u j)
    ((hs j).mono (hVU j)) (hu j) (B j) (hB j) (hfac j)
    (fun x hx => (hcenter j x ⟨hx.1, hVU j hx.2⟩).1)
    (fun x hx => (hcenter j x ⟨hx.1, hVU j hx.2⟩).2)
    p ⟨hp.1, hZV j hp⟩ (hgen j p hp)

end

end Ueda

end Component_AnalyticDefiningIdeal

/- Component: InverseDiscrepancy.lean -/
section Component_InverseDiscrepancy

/-!
# Discrepancy computed from the actual inverse equations

The error from replacing the target argument xR by T⁻¹ xL is proved to
belong to I^(m+2), using the current type-m relation and degree ≥ 2 of the
nonlinear prefix.  Thus this file supplies the algebraic input for the
manuscript's Htrans minus Hbase formula.  It contains no assumed discrepancy
formula and no analytic coefficient estimate.
-/

namespace Ueda

open Theorem38

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

public theorem matrix_mulVec_mem_ideal (I : Ideal R) (T : Matrix ι ι R)
    (x : ι → R) (hx : ∀ i, x i ∈ I) : ∀ i, T.mulVec x i ∈ I := by
  intro i
  rw [Matrix.mulVec_apply_eq_sum]
  exact I.sum_mem fun j _ => I.mul_mem_left _ (hx j)

/-- Transporting a type relation by an actual inverse frame matrix keeps
its ideal order. -/
public theorem inverse_transport_order (I : Ideal R) (T S : Matrix ι ι R)
    (hST : S * T = 1) (xL xR : ι → R) (k : ℕ)
    (ht : ∀ i, T.mulVec xR i - xL i ∈ I ^ k) :
    ∀ i, xR i - S.mulVec xL i ∈ I ^ k := by
  have h := matrix_mulVec_mem_ideal (I ^ k) S (T.mulVec xR - xL) ht
  have he : S.mulVec (T.mulVec xR - xL) = xR - S.mulVec xL := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hST, Matrix.one_mulVec]
  rw [he] at h
  exact h

/-- The identity before any higher-order terms are discarded. -/
public theorem inverse_discrepancy_identity
    (T : Matrix ι ι R) (PL PR : ι → List (R × List ι))
    (xL xR sL sR : ι → R)
    (hL : ∀ i, xL i + polynomialValue (PL i) xL = sL i)
    (hR : ∀ i, xR i + polynomialValue (PR i) xR = sR i) :
    ∀ i, T.mulVec xR i - xL i =
      (T.mulVec sR i - sL i) + polynomialValue (PL i) xL -
        T.mulVec (fun j => polynomialValue (PR j) xR) i := by
  have hsL : sL = xL + fun i => polynomialValue (PL i) xL := by
    funext i
    exact (hL i).symm
  have hsR : sR = xR + fun i => polynomialValue (PR i) xR := by
    funext i
    exact (hR i).symm
  intro i
  rw [hsL, hsR, Matrix.mulVec_add]
  simp only [Pi.add_apply]
  ring

/-- A degree-d prefix changes under inverse-frame substitution only in
order k+d−1.  Coefficients are arbitrary elements of the overlap ring, so
this also handles their actual transverse/base dependence. -/
public theorem inverse_frame_substitution_order
    (I : Ideal R) (T S : Matrix ι ι R) (hST : S * T = 1)
    (PR : ι → List (R × List ι)) (d : ℕ)
    (hPR : ∀ i t, t ∈ PR i → d ≤ t.2.length)
    (xL xR : ι → R) (hxL : ∀ i, xL i ∈ I) (hxR : ∀ i, xR i ∈ I)
    (k : ℕ) (hk : 1 ≤ k)
    (ht : ∀ i, T.mulVec xR i - xL i ∈ I ^ k) :
    ∀ i, T.mulVec (fun j => polynomialValue (PR j) xR) i -
      T.mulVec (fun j => polynomialValue (PR j) (S.mulVec xL)) i ∈ I ^ (k + d - 1) := by
  have harg := inverse_transport_order I T S hST xL xR k ht
  have hsx := matrix_mulVec_mem_ideal I S xL hxL
  have hpoly : ∀ i, polynomialValue (PR i) xR -
      polynomialValue (PR i) (S.mulVec xL) ∈ I ^ (k + d - 1) := by
    intro i
    exact polynomialValue_sub_mem_order I (PR i) d (hPR i)
      xR (S.mulVec xL) hxR hsx k hk harg
  have h := matrix_mulVec_mem_ideal (I ^ (k + d - 1)) T
    ((fun j => polynomialValue (PR j) xR) -
      fun j => polynomialValue (PR j) (S.mulVec xL)) hpoly
  rw [Matrix.mulVec_sub] at h
  exact h

/-- The principal discrepancy formula used in Lemma 3.7, directly from
the two inverse equations.  The displayed replacement of xR by T⁻¹ xL is
proved modulo I^(m+2), including its sign. -/
public theorem discrepancy_from_inverse_equations
    (I : Ideal R) (T S : Matrix ι ι R) (hST : S * T = 1)
    (PL PR : ι → List (R × List ι)) (hPR : ∀ i, HasNoLowTerms (PR i))
    (xL xR sL sR : ι → R)
    (hxL : ∀ i, xL i ∈ I) (hxR : ∀ i, xR i ∈ I)
    (hL : ∀ i, xL i + polynomialValue (PL i) xL = sL i)
    (hR : ∀ i, xR i + polynomialValue (PR i) xR = sR i)
    (m : ℕ) (ht : ∀ i, T.mulVec xR i - xL i ∈ I ^ (m + 1)) :
    ∀ i, (T.mulVec xR i - xL i) -
      ((T.mulVec sR i - sL i) + polynomialValue (PL i) xL -
        T.mulVec (fun j => polynomialValue (PR j) (S.mulVec xL)) i) ∈ I ^ (m + 2) := by
  intro i
  have hsub := inverse_frame_substitution_order I T S hST PR 2 hPR
    xL xR hxL hxR (m + 1) (by omega) ht i
  have he : m + 1 + 2 - 1 = m + 2 := by omega
  rw [he] at hsub
  have hid := inverse_discrepancy_identity T PL PR xL xR sL sR hL hR i
  rw [hid]
  convert (I ^ (m + 2)).neg_mem hsub using 1 <;> ring

/-- The same result as an equality in the actual finite quotient. -/
public theorem discrepancy_from_inverse_equations_quotient
    (I : Ideal R) (T S : Matrix ι ι R) (hST : S * T = 1)
    (PL PR : ι → List (R × List ι)) (hPR : ∀ i, HasNoLowTerms (PR i))
    (xL xR sL sR : ι → R)
    (hxL : ∀ i, xL i ∈ I) (hxR : ∀ i, xR i ∈ I)
    (hL : ∀ i, xL i + polynomialValue (PL i) xL = sL i)
    (hR : ∀ i, xR i + polynomialValue (PR i) xR = sR i)
    (m : ℕ) (ht : ∀ i, T.mulVec xR i - xL i ∈ I ^ (m + 1)) :
    ∀ i, Ideal.Quotient.mk (I ^ (m + 2)) (T.mulVec xR i - xL i) =
      Ideal.Quotient.mk (I ^ (m + 2))
        ((T.mulVec sR i - sL i) + polynomialValue (PL i) xL -
          T.mulVec (fun j => polynomialValue (PR j) (S.mulVec xL)) i) := by
  intro i
  exact Ideal.Quotient.eq.mpr
    (discrepancy_from_inverse_equations I T S hST PL PR hPR xL xR sL sR hxL hxR hL hR m ht i)

end Ueda

end Component_InverseDiscrepancy

/- Component: FischerComposition.lean -/
section Component_FischerComposition

/-!
# Concrete polynomial contractions with identity slots retained

An untouched input slot remains an index of the output tensor.  A nonlinear
slot is contracted with the canonical coefficient tensor of its substituted
polynomial.  These operations are identified with actual multivariate
polynomial multiplication and substitution, so their norm estimates do not
assume a composition inequality.
-/

namespace Ueda

open scoped BigOperators

noncomputable section

variable {ι α κ : Type*} [Fintype ι] [DecidableEq ι]

public theorem sum_append_words {M : Type*} [AddCommMonoid M] (q n : ℕ)
    (f : (Fin (q + n) → ι) → M) :
    (∑ v, f v) = ∑ u : Fin q → ι, ∑ w : Fin n → ι, f (Fin.append u w) := by
  rw [← (Fin.appendEquiv q n).sum_comp f, Fintype.sum_prod_type]
  rfl

public theorem wordExponent_append (q n : ℕ) (u : Fin q → ι) (v : Fin n → ι) :
    wordExponent (Fin.append u v) = wordExponent u + wordExponent v := by
  simp [wordExponent, Fin.sum_univ_add]

/-- Contract the nonlinear slots, while retaining `q` original identity slots. -/
@[expose] public def contractWordTensor [Fintype κ] (q n : ℕ)
    (a : α → (Fin q → ι) → κ → ℂ) (b : κ → (Fin n → ι) → ℂ)
    (o : α) (v : Fin (q + n) → ι) : ℂ :=
  ∑ k, a o (fun l => v (Fin.castAdd n l)) k * b k (fun l => v (Fin.natAdd q l))

/-- The actual polynomial obtained by inserting the vector polynomial `B`
in the contracted slots and leaving the other variables as variables. -/
@[expose] public def retainedContractionPolynomial [Fintype κ] (q : ℕ)
    (a : α → (Fin q → ι) → κ → ℂ) (B : κ → MvPolynomial ι ℂ)
    (o : α) : MvPolynomial ι ℂ :=
  ∑ u : Fin q → ι, ∑ k : κ,
    MvPolynomial.C (a o u k) * MvPolynomial.monomial (wordExponent u) 1 * B k

/-- The contracted tensor represents precisely the polynomial contraction. -/
public theorem tensorPolynomial_contractWordTensor [Fintype κ] (q n : ℕ)
    (a : α → (Fin q → ι) → κ → ℂ) (b : κ → (Fin n → ι) → ℂ) (o : α) :
    tensorPolynomial (q + n) (contractWordTensor q n a b o) =
      retainedContractionPolynomial q a (fun k => tensorPolynomial n (b k)) o := by
  unfold tensorPolynomial
  rw [sum_append_words]
  simp only [contractWordTensor, Fin.append_left, Fin.append_right,
    wordExponent_append, map_sum]
  unfold retainedContractionPolynomial
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mul_sum, MvPolynomial.C_mul_monomial, mul_one,
    MvPolynomial.monomial_mul_monomial]

/-- Contraction cannot increase energy by more than the product of energies.
The number of retained identity slots does not appear as an extra factor. -/
public theorem contractWordTensor_energy_le [Fintype α] [Fintype κ] (q n : ℕ)
    (a : α → (Fin q → ι) → κ → ℂ) (b : κ → (Fin n → ι) → ℂ) :
    (∑ o, ∑ v : Fin (q + n) → ι, ‖contractWordTensor q n a b o v‖ ^ 2) ≤
      (∑ o, ∑ u : Fin q → ι, ∑ k, ‖a o u k‖ ^ 2) *
        (∑ k, ∑ v : Fin n → ι, ‖b k v‖ ^ 2) := by
  simp_rw [sum_append_words, contractWordTensor, Fin.append_left, Fin.append_right]
  have h := Theorem38.tensor_contraction_energy_le
    (fun ou : α × (Fin q → ι) => a ou.1 ou.2) b
  simpa only [Fintype.sum_prod_type] using h

/-- Concrete Fischer energy estimate for contraction with a homogeneous polynomial. -/
public theorem retainedContractionPolynomial_energy_le [Fintype α] [Fintype κ]
    (q n : ℕ) (a : α → (Fin q → ι) → κ → ℂ) (B : κ → MvPolynomial ι ℂ)
    (hB : VectorHomogeneous n B) :
    fischerEnergy (q + n) (retainedContractionPolynomial q a B) ≤
      (∑ o, ∑ u : Fin q → ι, ∑ k, ‖a o u k‖ ^ 2) * fischerEnergy n B := by
  have heq (o : α) :
      tensorPolynomial (q + n) (contractWordTensor q n a (polynomialTensor n B) o) =
        retainedContractionPolynomial q a B o := by
    rw [tensorPolynomial_contractWordTensor]
    congr 1
    funext k
    exact tensorPolynomial_polynomialTensor n B hB k
  rw [← funext heq]
  calc
    _ ≤ ∑ o, ∑ v : Fin (q + n) → ι,
        ‖contractWordTensor q n a (polynomialTensor n B) o v‖ ^ 2 :=
      tensorPolynomial_energy_le _ _
    _ ≤ (∑ o, ∑ u : Fin q → ι, ∑ k, ‖a o u k‖ ^ 2) *
        (∑ k, ∑ v : Fin n → ι, ‖polynomialTensor n B k v‖ ^ 2) :=
      contractWordTensor_energy_le q n a (polynomialTensor n B)
    _ = _ := by rw [polynomialTensor_energy]

/-- Norm version: retained identity variables cost exactly one. -/
public theorem retainedContractionPolynomial_norm_le [Fintype α] [Fintype κ]
    (q n : ℕ) (a : α → (Fin q → ι) → κ → ℂ) (B : κ → MvPolynomial ι ℂ)
    (hB : VectorHomogeneous n B) :
    fischerNorm (q + n) (retainedContractionPolynomial q a B) ≤
      Real.sqrt (∑ o, ∑ u : Fin q → ι, ∑ k, ‖a o u k‖ ^ 2) * fischerNorm n B := by
  calc
    _ ≤ Real.sqrt ((∑ o, ∑ u : Fin q → ι, ∑ k, ‖a o u k‖ ^ 2) *
        fischerEnergy n B) :=
      Real.sqrt_le_sqrt (retainedContractionPolynomial_energy_le q n a B hB)
    _ = _ := by
      rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      rfl

/-- Ordered tensor polynomials with any finite set of input slots. -/
@[expose] public def slotTensorPolynomial {σ : Type*} [Fintype σ] [DecidableEq σ]
    (a : (σ → ι) → ℂ) : MvPolynomial ι ℂ :=
  ∑ v, MvPolynomial.monomial (∑ k, Finsupp.single (v k) 1) (a v)

@[expose] public def slotWordEquiv (σ : Type*) [Fintype σ] [DecidableEq σ] :
    (Fin (Fintype.card σ) → ι) ≃ (σ → ι) :=
  Equiv.arrowCongr (Fintype.equivFin σ).symm (Equiv.refl ι)

public theorem slotWordEquiv_exponent (σ : Type*) [Fintype σ] [DecidableEq σ]
    (v : Fin (Fintype.card σ) → ι) :
    (∑ k : σ, Finsupp.single (slotWordEquiv σ v k) 1) = wordExponent v := by
  exact (Fintype.equivFin σ).sum_comp (fun i => Finsupp.single (v i) 1)

public theorem slotTensorPolynomial_eq {σ : Type*} [Fintype σ] [DecidableEq σ]
    (a : (σ → ι) → ℂ) :
    slotTensorPolynomial a =
      tensorPolynomial (Fintype.card σ) (fun v => a (slotWordEquiv σ v)) := by
  unfold slotTensorPolynomial tensorPolynomial
  rw [← (slotWordEquiv (ι := ι) σ).sum_comp]
  simp_rw [slotWordEquiv_exponent]

/-- The Fischer norm estimate is independent of the ordering of the input slots. -/
public theorem slotTensorPolynomial_energy_le {σ : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    (a : α → (σ → ι) → ℂ) :
    fischerEnergy (Fintype.card σ) (fun o => slotTensorPolynomial (a o)) ≤
      ∑ o, ∑ v : σ → ι, ‖a o v‖ ^ 2 := by
  simp_rw [slotTensorPolynomial_eq]
  have h := tensorPolynomial_energy_le (Fintype.card σ)
    (fun o v => a o (slotWordEquiv σ v))
  have he (o : α) : (∑ v : Fin (Fintype.card σ) → ι, ‖a o (slotWordEquiv σ v)‖ ^ 2) =
      ∑ v : σ → ι, ‖a o v‖ ^ 2 :=
    (slotWordEquiv (ι := ι) σ).sum_comp (fun v => ‖a o v‖ ^ 2)
  simpa only [he] using h

/-- Reindex slot words grouped into finitely many blocks. -/
public theorem sum_sigma_words {σ : Type*} [Fintype σ] [DecidableEq σ] (d : σ → ℕ)
    {M : Type*} [AddCommMonoid M] (f : ((k : σ) × Fin (d k) → ι) → M) :
    (∑ v, f v) = ∑ v : (k : σ) → Fin (d k) → ι, f (Sigma.uncurry v) := by
  exact ((Equiv.piCurry (fun (k : σ) (_ : Fin (d k)) => ι)).symm.sum_comp f).symm

/-- The tensor of a product, with one independent block for each factor. -/
@[expose] public def productSlotTensor {σ : Type*} [Fintype σ] [DecidableEq σ]
    (d : σ → ℕ) (b : (k : σ) → κ → (Fin (d k) → ι) → ℂ)
    (v : σ → κ) (w : (k : σ) × Fin (d k) → ι) : ℂ :=
  ∏ k, b k (v k) (fun l => w ⟨k, l⟩)

/-- The energy of a pure block tensor is the product of the factor energies. -/
public theorem productSlotTensor_energy {σ : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype κ] (d : σ → ℕ) (b : (k : σ) → κ → (Fin (d k) → ι) → ℂ) :
    (∑ v : σ → κ, ∑ w : (k : σ) × Fin (d k) → ι,
      ‖productSlotTensor d b v w‖ ^ 2) =
      ∏ k, ∑ j : κ, ∑ w : Fin (d k) → ι, ‖b k j w‖ ^ 2 := by
  simp_rw [productSlotTensor, norm_prod, ← Finset.prod_pow, sum_sigma_words, Sigma.uncurry]
  calc
    _ = ∑ v : σ → κ, ∏ k, ∑ w : Fin (d k) → ι, ‖b k (v k) w‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro v hv
      exact (Fintype.prod_sum (fun k (w : Fin (d k) → ι) => ‖b k (v k) w‖ ^ 2)).symm
    _ = _ := (Fintype.prod_sum (fun k j => ∑ w : Fin (d k) → ι, ‖b k j w‖ ^ 2)).symm

/-- Multiplication of actual polynomials agrees with the block-tensor operation. -/
public theorem slotTensorPolynomial_productSlotTensor {σ : Type*}
    [Fintype σ] [DecidableEq σ] (d : σ → ℕ)
    (b : (k : σ) → κ → (Fin (d k) → ι) → ℂ) (v : σ → κ) :
    slotTensorPolynomial (productSlotTensor d b v) =
      ∏ k, tensorPolynomial (d k) (b k (v k)) := by
  unfold slotTensorPolynomial
  rw [sum_sigma_words]
  simp only [productSlotTensor, Sigma.uncurry, Fintype.sum_sigma]
  simp_rw [MvPolynomial.monomial_sum_prod]
  exact (Fintype.prod_sum (fun k w =>
    MvPolynomial.monomial (wordExponent w) (b k (v k) w))).symm

/-- The Fischer energy of a vector of products is bounded by the product
of the individual Fischer energies.  All dimensions are retained exactly. -/
public theorem fischerEnergy_product_le {σ : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype κ] (d : σ → ℕ) (B : σ → κ → MvPolynomial ι ℂ)
    (hB : ∀ k, VectorHomogeneous (d k) (B k)) :
    fischerEnergy (∑ k, d k) (fun v : σ → κ => ∏ k, B k (v k)) ≤
      ∏ k, fischerEnergy (d k) (B k) := by
  let b : (k : σ) → κ → (Fin (d k) → ι) → ℂ :=
    fun k => polynomialTensor (d k) (B k)
  have heq (v : σ → κ) : slotTensorPolynomial (productSlotTensor d b v) =
      ∏ k, B k (v k) := by
    rw [slotTensorPolynomial_productSlotTensor]
    apply Finset.prod_congr rfl
    intro k hk
    exact tensorPolynomial_polynomialTensor (d k) (B k) (hB k) (v k)
  have h := slotTensorPolynomial_energy_le (productSlotTensor d b)
  simp only [Fintype.card_sigma, Fintype.card_fin] at h
  rw [productSlotTensor_energy] at h
  simpa only [heq, b, polynomialTensor_energy] using h

public theorem vectorHomogeneous_tensorPolynomial (q : ℕ)
    (a : α → (Fin q → ι) → ℂ) :
    VectorHomogeneous q (fun o => tensorPolynomial q (a o)) := by
  intro o d hd
  by_contra hdegree
  apply hd
  rw [coeff_tensorPolynomial]
  apply Finset.sum_eq_zero
  intro v hv
  exfalso
  apply hdegree
  have he : wordExponent v = d := (Finset.mem_filter.mp hv).2
  rw [← he]
  exact wordExponent_degree v

public theorem vectorHomogeneous_slotTensorPolynomial {σ : Type*}
    [Fintype σ] [DecidableEq σ] (a : α → (σ → ι) → ℂ) :
    VectorHomogeneous (Fintype.card σ) (fun o => slotTensorPolynomial (a o)) := by
  simp_rw [slotTensorPolynomial_eq]
  exact vectorHomogeneous_tensorPolynomial _ _

public theorem vectorHomogeneous_product {σ : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype κ] (d : σ → ℕ) (B : σ → κ → MvPolynomial ι ℂ)
    (hB : ∀ k, VectorHomogeneous (d k) (B k)) :
    VectorHomogeneous (∑ k, d k) (fun v : σ → κ => ∏ k, B k (v k)) := by
  let b : (k : σ) → κ → (Fin (d k) → ι) → ℂ :=
    fun k => polynomialTensor (d k) (B k)
  have heq (v : σ → κ) : slotTensorPolynomial (productSlotTensor d b v) =
      ∏ k, B k (v k) := by
    rw [slotTensorPolynomial_productSlotTensor]
    apply Finset.prod_congr rfl
    intro k hk
    exact tensorPolynomial_polynomialTensor (d k) (B k) (hB k) (v k)
  have h := vectorHomogeneous_slotTensorPolynomial (productSlotTensor d b)
  simpa only [Fintype.card_sigma, Fintype.card_fin, heq] using h

private theorem sqrt_finite_prod {β : Type*} (s : Finset β) (a : β → ℝ)
    (ha : ∀ i, 0 ≤ a i) :
    Real.sqrt (∏ i ∈ s, a i) = ∏ i ∈ s, Real.sqrt (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Real.sqrt_mul (ha i), ih]

public theorem fischerNorm_product_le {σ : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype κ] (d : σ → ℕ) (B : σ → κ → MvPolynomial ι ℂ)
    (hB : ∀ k, VectorHomogeneous (d k) (B k)) :
    fischerNorm (∑ k, d k) (fun v : σ → κ => ∏ k, B k (v k)) ≤
      ∏ k, fischerNorm (d k) (B k) := by
  calc
    _ ≤ Real.sqrt (∏ k, fischerEnergy (d k) (B k)) :=
      Real.sqrt_le_sqrt (fischerEnergy_product_le d B hB)
    _ = _ := sqrt_finite_prod _ _ (fun k => fischerEnergy_nonneg _ _)

/-- Simultaneous substitution in all nonlinear slots, retaining every identity
slot.  The input tensor is concrete and the result is an actual polynomial. -/
public theorem retained_block_substitution_norm_le {σ : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype α] [Fintype κ]
    (q : ℕ) (d : σ → ℕ)
    (a : α → (Fin q → ι) → (σ → κ) → ℂ)
    (B : σ → κ → MvPolynomial ι ℂ)
    (hB : ∀ k, VectorHomogeneous (d k) (B k)) :
    fischerNorm (q + ∑ k, d k)
      (retainedContractionPolynomial q a (fun v => ∏ k, B k (v k))) ≤
      Real.sqrt (∑ o, ∑ u : Fin q → ι, ∑ v : σ → κ, ‖a o u v‖ ^ 2) *
        ∏ k, fischerNorm (d k) (B k) := by
  exact (retainedContractionPolynomial_norm_le q (∑ k, d k) a _
    (vectorHomogeneous_product d B hB)).trans
      (mul_le_mul_of_nonneg_left (fischerNorm_product_le d B hB) (Real.sqrt_nonneg _))

/-- In particular, the outer tensor can be the canonical tensor of an actual
homogeneous polynomial.  The bound uses its exact Fischer norm and never
the Hilbert--Schmidt norm `sqrt r` of the identity map. -/
public theorem homogeneous_retained_substitution_norm_le [Fintype α]
    (q m : ℕ) (d : Fin m → ℕ) (P : α → MvPolynomial ι ℂ)
    (B : Fin m → ι → MvPolynomial ι ℂ)
    (hB : ∀ k, VectorHomogeneous (d k) (B k)) :
    fischerNorm (q + ∑ k, d k)
      (retainedContractionPolynomial q
        (fun o u v => polynomialTensor (q + m) P o (Fin.append u v))
        (fun v => ∏ k, B k (v k))) ≤
      fischerNorm (q + m) P * ∏ k, fischerNorm (d k) (B k) := by
  have h := retained_block_substitution_norm_le q d
    (fun o u v => polynomialTensor (q + m) P o (Fin.append u v)) B hB
  have he : (∑ o, ∑ u : Fin q → ι, ∑ v : Fin m → ι,
      ‖polynomialTensor (q + m) P o (Fin.append u v)‖ ^ 2) =
      fischerEnergy (q + m) P := by
    calc
      _ = ∑ o, ∑ v : Fin (q + m) → ι, ‖polynomialTensor (q + m) P o v‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro o ho
        exact (sum_append_words q m (fun v => ‖polynomialTensor (q + m) P o v‖ ^ 2)).symm
      _ = _ := polynomialTensor_energy _ _
  simpa only [he, fischerNorm] using h

/-- The retained-variable contraction with an arbitrary finite set of slots. -/
@[expose] public def retainedSlotPolynomial {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] (a : α → (ρ → ι) → κ → ℂ) (B : κ → MvPolynomial ι ℂ)
    (o : α) : MvPolynomial ι ℂ :=
  ∑ u : ρ → ι, ∑ k,
    MvPolynomial.C (a o u k) * MvPolynomial.monomial
      (∑ l : ρ, Finsupp.single (u l) 1) 1 * B k

public theorem retainedSlotPolynomial_eq {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] (a : α → (ρ → ι) → κ → ℂ) (B : κ → MvPolynomial ι ℂ) (o : α) :
    retainedSlotPolynomial a B o = retainedContractionPolynomial (Fintype.card ρ)
      (fun o u k => a o (slotWordEquiv ρ u) k) B o := by
  unfold retainedSlotPolynomial retainedContractionPolynomial
  rw [← (slotWordEquiv (ι := ι) ρ).sum_comp]
  simp_rw [slotWordEquiv_exponent]

public theorem retained_slot_block_norm_le {ρ σ : Type*}
    [Fintype ρ] [DecidableEq ρ] [Fintype σ] [DecidableEq σ] [Fintype α] [Fintype κ]
    (d : σ → ℕ) (a : α → (ρ → ι) → (σ → κ) → ℂ)
    (B : σ → κ → MvPolynomial ι ℂ)
    (hB : ∀ k, VectorHomogeneous (d k) (B k)) :
    fischerNorm (Fintype.card ρ + ∑ k, d k)
      (retainedSlotPolynomial a (fun v => ∏ k, B k (v k))) ≤
      Real.sqrt (∑ o, ∑ u : ρ → ι, ∑ v : σ → κ, ‖a o u v‖ ^ 2) *
        ∏ k, fischerNorm (d k) (B k) := by
  change fischerNorm _ (fun o =>
    retainedSlotPolynomial a (fun v => ∏ k, B k (v k)) o) ≤ _
  simp_rw [retainedSlotPolynomial_eq]
  have h := retained_block_substitution_norm_le (Fintype.card ρ) d
    (fun o u v => a o (slotWordEquiv ρ u) v) B hB
  have he (o : α) :
      (∑ u : Fin (Fintype.card ρ) → ι, ∑ v : σ → κ,
        ‖a o (slotWordEquiv ρ u) v‖ ^ 2) =
      ∑ u : ρ → ι, ∑ v : σ → κ, ‖a o u v‖ ^ 2 :=
    (slotWordEquiv (ι := ι) ρ).sum_comp (fun u => ∑ v : σ → κ, ‖a o u v‖ ^ 2)
  simpa only [he] using h

/-- A single term in the multilinear expansion of `P(X + H)`, with an
arbitrary set of identity slots. -/
@[expose] public def substitutionPattern (m : ℕ) (p : Fin m → Prop) [DecidablePred p]
    (P : α → MvPolynomial ι ℂ) (B : Fin m → ι → MvPolynomial ι ℂ)
    (o : α) : MvPolynomial ι ℂ :=
  ∑ v : Fin m → ι, MvPolynomial.C (polynomialTensor m P o v) *
    ∏ k, if p k then MvPolynomial.X (v k) else B k (v k)

public theorem substitutionPattern_eq_retained (m : ℕ) (p : Fin m → Prop)
    [DecidablePred p] (P : α → MvPolynomial ι ℂ)
    (B : Fin m → ι → MvPolynomial ι ℂ) (o : α) :
    substitutionPattern m p P B o =
      retainedSlotPolynomial
        (fun o u v => polynomialTensor m P o
          ((Equiv.piEquivPiSubtypeProd p (fun _ => ι)).symm (u, v)))
        (fun v => ∏ k : {k : Fin m // ¬ p k}, B k (v k)) o := by
  let e := Equiv.piEquivPiSubtypeProd p (fun _ => ι)
  have hprod (u : {k : Fin m // p k} → ι) (v : {k : Fin m // ¬ p k} → ι) :
      (∏ k : Fin m, if p k then MvPolynomial.X (e.symm (u, v) k)
        else B k (e.symm (u, v) k)) =
      MvPolynomial.monomial (∑ k, Finsupp.single (u k) 1) 1 *
        ∏ k : {k : Fin m // ¬ p k}, B k (v k) := by
    rw [← Fintype.prod_subtype_mul_prod_subtype p]
    rw [MvPolynomial.monomial_sum_one]
    apply congrArg₂ (fun x y : MvPolynomial ι ℂ => x * y)
    · apply Finset.prod_congr rfl
      intro k hk
      simp [e, Equiv.piEquivPiSubtypeProd, k.property, MvPolynomial.X]
    · apply Finset.prod_congr rfl
      intro k hk
      simp [e, Equiv.piEquivPiSubtypeProd, k.property]
  unfold substitutionPattern retainedSlotPolynomial
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  rw [hprod]
  exact (mul_assoc _ _ _).symm

/-- The estimate for every identity/nonlinear slot pattern, in its original
slot order.  No ordering assumption and no identity-map norm factor occurs. -/
public theorem substitutionPattern_norm_le [Fintype α]
    (m : ℕ) (p : Fin m → Prop) [DecidablePred p] (d : Fin m → ℕ)
    (P : α → MvPolynomial ι ℂ) (B : Fin m → ι → MvPolynomial ι ℂ)
    (hB : ∀ k, ¬ p k → VectorHomogeneous (d k) (B k)) :
    fischerNorm (Fintype.card {k : Fin m // p k} +
      ∑ k : {k : Fin m // ¬ p k}, d k) (substitutionPattern m p P B) ≤
      fischerNorm m P * ∏ k : {k : Fin m // ¬ p k}, fischerNorm (d k) (B k) := by
  let e := Equiv.piEquivPiSubtypeProd p (fun _ => ι)
  change fischerNorm _ (fun o => substitutionPattern m p P B o) ≤ _
  simp_rw [substitutionPattern_eq_retained]
  have h := retained_slot_block_norm_le (fun k : {k : Fin m // ¬ p k} => d k)
    (fun o u v => polynomialTensor m P o (e.symm (u, v)))
    (fun k : {k : Fin m // ¬ p k} => B k)
    (fun k => hB k k.property)
  have he (o : α) :
      (∑ u : {k : Fin m // p k} → ι, ∑ v : {k : Fin m // ¬ p k} → ι,
        ‖polynomialTensor m P o (e.symm (u, v))‖ ^ 2) =
      ∑ w : Fin m → ι, ‖polynomialTensor m P o w‖ ^ 2 := by
    simpa only [Fintype.sum_prod_type] using
      e.symm.sum_comp (fun w => ‖polynomialTensor m P o w‖ ^ 2)
  simpa only [he, polynomialTensor_energy, fischerNorm] using h

public theorem retainedContractionPolynomial_homogeneous [Fintype κ]
    (q n : ℕ) (a : α → (Fin q → ι) → κ → ℂ)
    (B : κ → MvPolynomial ι ℂ) (hB : VectorHomogeneous n B) :
    VectorHomogeneous (q + n) (retainedContractionPolynomial q a B) := by
  have heq (o : α) :
      tensorPolynomial (q + n) (contractWordTensor q n a (polynomialTensor n B) o) =
        retainedContractionPolynomial q a B o := by
    rw [tensorPolynomial_contractWordTensor]
    congr 1
    funext k
    exact tensorPolynomial_polynomialTensor n B hB k
  rw [← funext heq]
  exact vectorHomogeneous_tensorPolynomial _ _

public theorem retainedSlotPolynomial_homogeneous {ρ : Type*}
    [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    (n : ℕ) (a : α → (ρ → ι) → κ → ℂ)
    (B : κ → MvPolynomial ι ℂ) (hB : VectorHomogeneous n B) :
    VectorHomogeneous (Fintype.card ρ + n) (retainedSlotPolynomial a B) := by
  change VectorHomogeneous _ (fun o => retainedSlotPolynomial a B o)
  simp_rw [retainedSlotPolynomial_eq]
  exact retainedContractionPolynomial_homogeneous _ _ _ _ hB

public theorem substitutionPattern_homogeneous
    (m : ℕ) (p : Fin m → Prop) [DecidablePred p] (d : Fin m → ℕ)
    (P : α → MvPolynomial ι ℂ) (B : Fin m → ι → MvPolynomial ι ℂ)
    (hB : ∀ k, ¬ p k → VectorHomogeneous (d k) (B k)) :
    VectorHomogeneous (Fintype.card {k : Fin m // p k} +
      ∑ k : {k : Fin m // ¬ p k}, d k) (substitutionPattern m p P B) := by
  change VectorHomogeneous _ (fun o => substitutionPattern m p P B o)
  simp_rw [substitutionPattern_eq_retained]
  apply retainedSlotPolynomial_homogeneous
  exact vectorHomogeneous_product _ _ (fun k => hB k k.property)

/-- A homogeneous polynomial contributes zero Fischer norm in every other degree. -/
public theorem fischerNorm_eq_zero_of_homogeneous [Fintype α]
    {q n : ℕ} (P : α → MvPolynomial ι ℂ) (hP : VectorHomogeneous q P) (hqn : q ≠ n) :
    fischerNorm n P = 0 := by
  have he : fischerEnergy n P = 0 := by
    unfold fischerEnergy
    apply Finset.sum_eq_zero
    intro o ho
    apply Finset.sum_eq_zero
    intro d hd
    have hc : (P o).coeff d = 0 := by
      by_contra hne
      exact hqn ((hP o d hne).symm.trans ((mem_homogeneousIndices n d).1 hd))
    simp [hc]
  simp [fischerNorm, he]

/-- A term of a finite multilinear expansion of a polynomial substitution. -/
@[expose] public def orderedSubstitution [Fintype κ] (m : ℕ)
    (P : α → MvPolynomial ι ℂ) (F : κ → ι → MvPolynomial ι ℂ)
    (c : Fin m → κ) (o : α) : MvPolynomial ι ℂ :=
  ∑ v : Fin m → ι, MvPolynomial.C (polynomialTensor m P o v) *
    ∏ k, F (c k) (v k)

/-- Actual multivariate polynomial composition expands into its finite ordered terms. -/
public theorem polynomial_composition_expansion [Fintype κ] [DecidableEq κ]
    (m : ℕ) (P : α → MvPolynomial ι ℂ) (hP : VectorHomogeneous m P)
    (F : κ → ι → MvPolynomial ι ℂ) (o : α) :
    MvPolynomial.eval₂Hom MvPolynomial.C (fun i => ∑ j, F j i) (P o) =
      ∑ c : Fin m → κ, orderedSubstitution m P F c o := by
  rw [← tensorPolynomial_polynomialTensor m P hP o]
  simp only [tensorPolynomial, map_sum]
  have hX (i : ι) : MvPolynomial.eval₂Hom MvPolynomial.C (fun j => ∑ k, F k j)
      (MvPolynomial.monomial (Finsupp.single i 1) 1) = ∑ k, F k i := by
    simpa only [MvPolynomial.X] using
      MvPolynomial.eval₂Hom_X' MvPolynomial.C (fun j => ∑ k, F k j) i
  have hterm (v : Fin m → ι) :
      MvPolynomial.eval₂Hom MvPolynomial.C (fun i => ∑ j, F j i)
        (MvPolynomial.monomial (wordExponent v) (polynomialTensor m P o v)) =
      ∑ c : Fin m → κ, MvPolynomial.C (polynomialTensor m P o v) *
        ∏ k, F (c k) (v k) := by
    simp only [wordExponent, MvPolynomial.monomial_sum_index, map_mul, map_prod,
      MvPolynomial.eval₂Hom_C, hX]
    change MvPolynomial.C (polynomialTensor m P o v) *
      (∏ k, ∑ j : κ, F j (v k)) = _
    rw [Fintype.prod_sum, Finset.mul_sum]
  simp_rw [hterm]
  exact Finset.sum_comm

/-- A product of monomials records precisely the sum of degrees and product of coefficients. -/
public theorem powerSeries_prod_monomials {β : Type*} (s : Finset β)
    (d : β → ℕ) (b : β → ℝ) :
    (∏ k ∈ s, PowerSeries.monomial (d k) (b k)) =
      PowerSeries.monomial (∑ k ∈ s, d k) (∏ k ∈ s, b k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk, Finset.prod_insert hk, ih,
      PowerSeries.monomial_mul_monomial]

/-- Finite ordered choices compute exactly the scalar coefficient in a power. -/
public theorem powerSeries_coeff_sum_monomials_pow [Fintype κ] [DecidableEq κ]
    (m n : ℕ) (d : κ → ℕ) (b : κ → ℝ) :
    PowerSeries.coeff n ((∑ j : κ, PowerSeries.monomial (d j) (b j)) ^ m) =
      ∑ c : Fin m → κ, if (∑ k, d (c k)) = n then ∏ k, b (c k) else 0 := by
  have hexp : ((∑ j : κ, PowerSeries.monomial (d j) (b j)) ^ m) =
      ∑ c : Fin m → κ, ∏ k, PowerSeries.monomial (d (c k)) (b (c k)) := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      Fintype.prod_sum (fun (_ : Fin m) j => PowerSeries.monomial (d j) (b j))
  rw [hexp, map_sum]
  apply Finset.sum_congr rfl
  intro c hc
  rw [powerSeries_prod_monomials, PowerSeries.coeff_monomial]
  simp only [eq_comm]

/-- `none` denotes the identity summand, and `some k` the `k`th nonlinear polynomial. -/
@[expose] public def alternativePolynomial (H : κ → ι → MvPolynomial ι ℂ) :
    Option κ → ι → MvPolynomial ι ℂ
  | none, i => MvPolynomial.X i
  | some k, i => H k i

@[expose] public def alternativeDegree (d : κ → ℕ) : Option κ → ℕ
  | none => 1
  | some k => d k

@[expose] public def alternativeBound (b : κ → ℝ) : Option κ → ℝ
  | none => 1
  | some k => b k

@[simp] public theorem alternativePolynomial_some (H : κ → ι → MvPolynomial ι ℂ) (k : κ) :
    alternativePolynomial H (some k) = H k := rfl

@[simp] public theorem alternativePolynomial_none (H : κ → ι → MvPolynomial ι ℂ) :
    alternativePolynomial H none = (fun i => MvPolynomial.X i) := rfl

public theorem orderedSubstitution_eq_pattern [Fintype κ] [DecidableEq κ]
    (m : ℕ) (P : α → MvPolynomial ι ℂ) (H : κ → ι → MvPolynomial ι ℂ)
    (c : Fin m → Option κ) :
    orderedSubstitution m P (alternativePolynomial H) c =
      substitutionPattern m (fun k => c k = none) P
        (fun k => alternativePolynomial H (c k)) := by
  funext o
  unfold orderedSubstitution substitutionPattern
  apply Finset.sum_congr rfl
  intro v hv
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  cases hc : c k <;> simp [hc, alternativePolynomial]

public theorem alternative_pattern_degree [Fintype κ] [DecidableEq κ]
    (m : ℕ) (d : κ → ℕ) (c : Fin m → Option κ) :
    Fintype.card {k : Fin m // c k = none} +
      ∑ k : {k : Fin m // c k ≠ none}, alternativeDegree d (c k) =
      ∑ k, alternativeDegree d (c k) := by
  have he : (∑ k : {k : Fin m // c k = none}, alternativeDegree d (c k)) =
      Fintype.card {k : Fin m // c k = none} := by
    calc
      _ = ∑ _ : {k : Fin m // c k = none}, 1 := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [k.property]
        rfl
      _ = _ := by simp
  rw [← he]
  exact Fintype.sum_subtype_add_sum_subtype (fun k => c k = none)
    (fun k => alternativeDegree d (c k))

public theorem alternative_pattern_bound [Fintype κ] [DecidableEq κ]
    (m : ℕ) (b : κ → ℝ) (c : Fin m → Option κ) :
    (∏ k : {k : Fin m // c k ≠ none}, alternativeBound b (c k)) =
      ∏ k, alternativeBound b (c k) := by
  have he : (∏ k : {k : Fin m // c k = none}, alternativeBound b (c k)) = 1 := by
    apply Finset.prod_eq_one
    intro k hk
    rw [k.property]
    rfl
  have h := Fintype.prod_subtype_mul_prod_subtype (fun k => c k = none)
    (fun k => alternativeBound b (c k))
  simpa only [he, one_mul] using h

public theorem ordered_alternative_homogeneous [Fintype κ] [DecidableEq κ]
    (m : ℕ) (d : κ → ℕ) (P : α → MvPolynomial ι ℂ)
    (H : κ → ι → MvPolynomial ι ℂ)
    (hH : ∀ k, VectorHomogeneous (d k) (H k)) (c : Fin m → Option κ) :
    VectorHomogeneous (∑ k, alternativeDegree d (c k))
      (orderedSubstitution m P (alternativePolynomial H) c) := by
  rw [orderedSubstitution_eq_pattern, ← alternative_pattern_degree m d c]
  apply substitutionPattern_homogeneous m (fun k => c k = none)
    (fun k => alternativeDegree d (c k)) P (fun k => alternativePolynomial H (c k))
  intro k hk
  cases hc : c k with
  | none => exact (hk hc).elim
  | some j => simpa only [hc, alternativeDegree, alternativePolynomial_some] using hH j

public theorem ordered_alternative_norm_le [Fintype α] [Fintype κ] [DecidableEq κ]
    (m : ℕ) (d : κ → ℕ) (b : κ → ℝ) (P : α → MvPolynomial ι ℂ)
    (H : κ → ι → MvPolynomial ι ℂ)
    (hH : ∀ k, VectorHomogeneous (d k) (H k))
    (hb : ∀ k, fischerNorm (d k) (H k) ≤ b k) (c : Fin m → Option κ) :
    fischerNorm (∑ k, alternativeDegree d (c k))
      (orderedSubstitution m P (alternativePolynomial H) c) ≤
      fischerNorm m P * ∏ k, alternativeBound b (c k) := by
  rw [orderedSubstitution_eq_pattern, ← alternative_pattern_degree m d c]
  have hhom (k : Fin m) (hk : c k ≠ none) :
      VectorHomogeneous (alternativeDegree d (c k)) (alternativePolynomial H (c k)) := by
    cases hc : c k with
    | none => exact (hk hc).elim
    | some j => simpa only [hc, alternativeDegree, alternativePolynomial_some] using hH j
  have h := substitutionPattern_norm_le m (fun k => c k = none)
    (fun k => alternativeDegree d (c k)) P (fun k => alternativePolynomial H (c k)) hhom
  have hp :
      (∏ k : {k : Fin m // c k ≠ none},
        fischerNorm (alternativeDegree d (c k)) (alternativePolynomial H (c k))) ≤
      ∏ k, alternativeBound b (c k) := by
    rw [← alternative_pattern_bound m b c]
    apply Finset.prod_le_prod₀
    · intro k hk
      exact Real.sqrt_nonneg _
    · intro k hk
      cases hc : c k with
      | none => exact (k.property hc).elim
      | some j => simpa only [hc, alternativeDegree, alternativePolynomial_some,
          alternativeBound] using hb j
  exact h.trans (mul_le_mul_of_nonneg_left hp (show 0 ≤ fischerNorm m P from Real.sqrt_nonneg _))

/-- Finite form of the Fischer composition estimate (Lemma 2.13).

The left side is the exact degree-`n` Fischer norm of actual multivariate
polynomial composition.  The right side is the exact scalar coefficient.
The identity linear term has coefficient one, in every dimension.
-/
public theorem fischer_composition_coefficient_le [Fintype α] [Fintype κ] [DecidableEq κ]
    (m n : ℕ) (d : κ → ℕ) (b : κ → ℝ)
    (P : α → MvPolynomial ι ℂ) (hP : VectorHomogeneous m P)
    (H : κ → ι → MvPolynomial ι ℂ)
    (hH : ∀ k, VectorHomogeneous (d k) (H k))
    (hb : ∀ k, fischerNorm (d k) (H k) ≤ b k) :
    fischerNorm n (fun o => MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i => MvPolynomial.X i + ∑ k, H k i) (P o)) ≤
      fischerNorm m P * PowerSeries.coeff n
        ((PowerSeries.X + ∑ k, PowerSeries.monomial (d k) (b k)) ^ m) := by
  have hchoice (i : ι) : (∑ j : Option κ, alternativePolynomial H j i) =
      MvPolynomial.X i + ∑ k, H k i := by
    simp [Fintype.sum_option, alternativePolynomial]
  have hscalar : (∑ j : Option κ,
      PowerSeries.monomial (alternativeDegree d j) (alternativeBound b j)) =
      PowerSeries.X + ∑ k, PowerSeries.monomial (d k) (b k) := by
    simp [Fintype.sum_option, alternativeDegree, alternativeBound, PowerSeries.X_eq]
  have hexp (o : α) := polynomial_composition_expansion m P hP (alternativePolynomial H) o
  simp only [hchoice] at hexp
  simp_rw [hexp]
  apply (fischerNorm_sum_le n Finset.univ
    (fun c => orderedSubstitution m P (alternativePolynomial H) c)).trans
  rw [← hscalar, powerSeries_coeff_sum_monomials_pow, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c hc
  by_cases hn : (∑ k, alternativeDegree d (c k)) = n
  · rw [ite_eq_left hn, ← hn]
    exact ordered_alternative_norm_le m d b P H hH hb c
  · rw [ite_eq_right hn, mul_zero]
    exact (fischerNorm_eq_zero_of_homogeneous _
      (ordered_alternative_homogeneous m d P H hH c) hn).le


/-- Reattach a block of untouched input variables to a polynomial-valued
coefficient tensor.  This is the actual multiplication occurring in `Hbase`. -/
@[expose] public def reattachPolynomial (q : ℕ)
    (Q : α × (Fin q → ι) → MvPolynomial ι ℂ) (o : α) : MvPolynomial ι ℂ :=
  ∑ u : Fin q → ι, MvPolynomial.monomial (wordExponent u) 1 * Q (o, u)

/-- Concatenate the untouched and substituted input tensor blocks. -/
@[expose] public def blockWordTensor (q n : ℕ)
    (a : α → (Fin q → ι) → (Fin n → ι) → ℂ)
    (o : α) (v : Fin (q + n) → ι) : ℂ :=
  a o (fun l => v (Fin.castAdd n l)) (fun l => v (Fin.natAdd q l))

public theorem tensorPolynomial_blockWordTensor (q n : ℕ)
    (a : α → (Fin q → ι) → (Fin n → ι) → ℂ) (o : α) :
    tensorPolynomial (q + n) (blockWordTensor q n a o) =
      reattachPolynomial q (fun ou => tensorPolynomial n (a ou.1 ou.2)) o := by
  unfold tensorPolynomial
  rw [sum_append_words]
  simp only [blockWordTensor, Fin.append_left, Fin.append_right,
    wordExponent_append, reattachPolynomial, Finset.mul_sum,
    MvPolynomial.monomial_mul_monomial, one_mul]

public theorem blockWordTensor_energy [Fintype α] (q n : ℕ)
    (a : α → (Fin q → ι) → (Fin n → ι) → ℂ) :
    (∑ o, ∑ v : Fin (q + n) → ι, ‖blockWordTensor q n a o v‖ ^ 2) =
      ∑ ou : α × (Fin q → ι), ∑ v : Fin n → ι, ‖a ou.1 ou.2 v‖ ^ 2 := by
  simp only [sum_append_words, blockWordTensor, Fin.append_left, Fin.append_right,
    Fintype.sum_prod_type]

public theorem coeff_reattach_degree_component (q n : ℕ)
    (Q : α × (Fin q → ι) → MvPolynomial ι ℂ) (o : α) (d : ι →₀ ℕ)
    (hd : d.degree = q + n) :
    (reattachPolynomial q (fun ou => tensorPolynomial n (polynomialTensor n Q ou)) o).coeff d =
      (reattachPolynomial q Q o).coeff d := by
  simp only [reattachPolynomial, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [MvPolynomial.coeff_monomial_mul', MvPolynomial.coeff_monomial_mul']
  by_cases hle : wordExponent u ≤ d
  · rw [ite_eq_left hle, ite_eq_left hle, one_mul, one_mul,
      coeff_tensorPolynomial_polynomialTensor]
    have he : wordExponent u + (d - wordExponent u) = d := add_tsub_cancel_of_le hle
    have hh := congrArg Finsupp.degree he
    simp only [map_add, wordExponent_degree] at hh
    have hdn : (d - wordExponent u).degree = n := by omega
    rw [ite_eq_left hdn]
  · rw [ite_eq_right hle, ite_eq_right hle]

/-- Reattaching an untouched variable block costs no additional Fischer norm.
The polynomial `Q` may have arbitrary degrees: only its degree-`n` component
contributes to degree `q+n` after the reattachment. -/
public theorem reattachPolynomial_norm_le [Fintype α] (q n : ℕ)
    (Q : α × (Fin q → ι) → MvPolynomial ι ℂ) :
    fischerNorm (q + n) (reattachPolynomial q Q) ≤ fischerNorm n Q := by
  have he : fischerEnergy (q + n) (reattachPolynomial q Q) =
      fischerEnergy (q + n) (fun o => tensorPolynomial (q + n)
        (blockWordTensor q n (fun o u => polynomialTensor n Q (o, u)) o)) := by
    simp only [fischerEnergy, tensorPolynomial_blockWordTensor]
    apply Finset.sum_congr rfl
    intro o ho
    apply Finset.sum_congr rfl
    intro d hd
    rw [coeff_reattach_degree_component q n Q o d
      ((mem_homogeneousIndices (q + n) d).1 hd)]
  unfold fischerNorm
  rw [he]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ o, ∑ v : Fin (q + n) → ι,
        ‖blockWordTensor q n (fun o u => polynomialTensor n Q (o, u)) o v‖ ^ 2 :=
      tensorPolynomial_energy_le _ _
    _ = fischerEnergy n Q := by
      rw [blockWordTensor_energy, polynomialTensor_energy]

/-- Mixed-block form of Lemma 2.13: compose only the `w` variables, while a
separate degree-`q` block of original variables remains untouched.  The root
norm is the Hilbert tensor-product norm of the two coefficient blocks. -/
public theorem fischer_mixed_composition_coefficient_le
    [Fintype α] [Fintype κ] [DecidableEq κ]
    (q m n : ℕ) (d : κ → ℕ) (b : κ → ℝ)
    (P : α × (Fin q → ι) → MvPolynomial ι ℂ)
    (hP : VectorHomogeneous m P)
    (H : κ → ι → MvPolynomial ι ℂ)
    (hH : ∀ k, VectorHomogeneous (d k) (H k))
    (hb : ∀ k, fischerNorm (d k) (H k) ≤ b k) :
    fischerNorm (q + n) (reattachPolynomial q (fun ou =>
      MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => MvPolynomial.X i + ∑ k, H k i) (P ou))) ≤
      fischerNorm m P * PowerSeries.coeff n
        ((PowerSeries.X + ∑ k, PowerSeries.monomial (d k) (b k)) ^ m) := by
  exact (reattachPolynomial_norm_le q n _).trans
    (fischer_composition_coefficient_le m n d b P hP H hH hb)

end

end Ueda

end Component_FischerComposition

/- Component: MajorantCoefficientBounds.lean -/
section Component_MajorantCoefficientBounds

/-!
# The two scalar discrepancy majorants

This module proves the coefficientwise calculation in the induction for
Theorem 3.8. The base-coordinate variation is retained: it is bounded by
`(A - X) * (C R * A) / (1 - C R * A)`, not discarded. The sum of this
majorant and the transition majorant is bounded by the Siegel majorant
with numerator constant `M * R^2 + R`.

All objects here are actual real formal power series. The geometric
identification of the discrepancy and its Fischer--Cauchy bounds is a
separate obligation, not an implicit assumption of a claimed geometric
linearization theorem.
-/

@[expose] public section

namespace Ueda

open scoped BigOperators
open SiegelMajorant

def CoeffNonnegative (A : PowerSeries ℝ) : Prop :=
  ∀ n : ℕ, 0 ≤ PowerSeries.coeff n A

def CoeffLE (A B : PowerSeries ℝ) : Prop :=
  ∀ n : ℕ, PowerSeries.coeff n A ≤ PowerSeries.coeff n B

theorem coeffNonnegative_one : CoeffNonnegative (1 : PowerSeries ℝ) := by
  intro n
  rw [PowerSeries.coeff_one]
  split <;> norm_num

theorem coeffNonnegative_X : CoeffNonnegative (PowerSeries.X : PowerSeries ℝ) := by
  intro n
  rw [PowerSeries.coeff_X]
  split <;> norm_num

/-- The scalar polynomial attached to a finite family of corrections. -/
noncomputable def finiteScalarCorrection {κ : Type*} [Fintype κ]
    (d : κ → ℕ) (b : κ → ℝ) : PowerSeries ℝ :=
  PowerSeries.X + ∑ k, PowerSeries.monomial (d k) (b k)

theorem finiteScalarCorrection_nonnegative {κ : Type*} [Fintype κ]
    (d : κ → ℕ) (b : κ → ℝ) (hb : ∀ k, 0 ≤ b k) :
    CoeffNonnegative (finiteScalarCorrection d b) := by
  intro n
  rw [finiteScalarCorrection, map_add, map_sum]
  apply add_nonneg (coeffNonnegative_X n)
  apply Finset.sum_nonneg
  intro k hk
  rw [PowerSeries.coeff_monomial]
  split
  · exact hb k
  · exact le_rfl

theorem finiteScalarCorrection_zero {κ : Type*} [Fintype κ]
    (d : κ → ℕ) (b : κ → ℝ) (hd : ∀ k, 0 < d k) :
    PowerSeries.coeff 0 (finiteScalarCorrection d b) = 0 := by
  simp only [finiteScalarCorrection, map_add, map_sum, PowerSeries.coeff_X, zero_ne_one,
    ite_false, zero_add]
  apply Finset.sum_eq_zero
  intro k hk
  simp only [PowerSeries.coeff_monomial]
  have hd' := hd k
  exact if_neg (by omega)

theorem coeffNonnegative_mul {A B : PowerSeries ℝ}
    (hA : CoeffNonnegative A) (hB : CoeffNonnegative B) :
    CoeffNonnegative (A * B) := by
  intro n
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun ij _ => mul_nonneg (hA ij.1) (hB ij.2)

theorem coeffNonnegative_pow {A : PowerSeries ℝ}
    (hA : CoeffNonnegative A) (k : ℕ) : CoeffNonnegative (A ^ k) := by
  induction k with
  | zero => simpa using coeffNonnegative_one
  | succ k ih => simpa only [pow_succ] using coeffNonnegative_mul ih hA

theorem coeffNonnegative_C_mul {A : PowerSeries ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hA : CoeffNonnegative A) :
    CoeffNonnegative (PowerSeries.C R * A) := by
  intro n
  rw [PowerSeries.coeff_C_mul]
  exact mul_nonneg hR (hA n)

theorem coeffLE_mul_right {A B C : PowerSeries ℝ}
    (hAB : CoeffLE A B) (hC : CoeffNonnegative C) :
    CoeffLE (A * C) (B * C) := by
  intro n
  simp only [PowerSeries.coeff_mul]
  exact Finset.sum_le_sum fun ij _ => mul_le_mul_of_nonneg_right (hAB ij.1) (hC ij.2)

theorem coeffLE_mul_left {A B C : PowerSeries ℝ}
    (hAB : CoeffLE A B) (hC : CoeffNonnegative C) :
    CoeffLE (C * A) (C * B) := by
  simpa only [mul_comm C] using coeffLE_mul_right hAB hC

theorem coeffLE_sub_X (A : PowerSeries ℝ) :
    CoeffLE (A - PowerSeries.X) A := by
  intro n
  rw [map_sub]
  exact sub_le_self _ (coeffNonnegative_X n)

theorem coeffNonnegative_sub_X {A : PowerSeries ℝ}
    (hA : CoeffNonnegative A) (hA1 : PowerSeries.coeff 1 A = 1) :
    CoeffNonnegative (A - PowerSeries.X) := by
  intro n
  rw [map_sub, PowerSeries.coeff_X]
  by_cases hn : n = 1
  · subst n
    simp [hA1]
  · simpa [hn] using hA n

theorem coeffNonnegative_geometric {A : PowerSeries ℝ} {R : ℝ}
    (hA0 : PowerSeries.coeff 0 A = 0) (hA : CoeffNonnegative A)
    (hR : 0 ≤ R) :
    CoeffNonnegative ((1 - PowerSeries.C R * A)⁻¹) := by
  have h0 : PowerSeries.coeff 0 (PowerSeries.C R * A) = 0 := by
    rw [PowerSeries.coeff_C_mul, hA0, mul_zero]
  intro n
  rw [formal_inverse_geometric_coeff _ h0]
  exact Finset.sum_nonneg fun k _ =>
    coeffNonnegative_pow (coeffNonnegative_C_mul hR hA) k n

noncomputable def transitionMajorant (M R : ℝ) (A : PowerSeries ℝ) : PowerSeries ℝ :=
  PowerSeries.C (M * R ^ 2) * (A ^ 2 * (1 - PowerSeries.C R * A)⁻¹)

noncomputable def baseVariationMajorant (R : ℝ) (A : PowerSeries ℝ) : PowerSeries ℝ :=
  (A - PowerSeries.X) * (PowerSeries.C R * A) * (1 - PowerSeries.C R * A)⁻¹

noncomputable def combinedMajorant (M R : ℝ) (A : PowerSeries ℝ) : PowerSeries ℝ :=
  PowerSeries.C (M * R ^ 2 + R) * (A ^ 2 * (1 - PowerSeries.C R * A)⁻¹)

theorem baseVariationMajorant_le {A : PowerSeries ℝ} {R : ℝ}
    (hA0 : PowerSeries.coeff 0 A = 0) (hA : CoeffNonnegative A)
    (hR : 0 ≤ R) :
    CoeffLE (baseVariationMajorant R A)
      (PowerSeries.C R * (A ^ 2 * (1 - PowerSeries.C R * A)⁻¹)) := by
  have h := coeffLE_mul_right
    (coeffLE_mul_right (coeffLE_sub_X A) (coeffNonnegative_C_mul hR hA))
    (coeffNonnegative_geometric hA0 hA hR)
  have hid : A * (PowerSeries.C R * A) * (1 - PowerSeries.C R * A)⁻¹ =
      PowerSeries.C R * (A ^ 2 * (1 - PowerSeries.C R * A)⁻¹) := by ring
  simpa only [baseVariationMajorant, hid] using h

/-- The two error contributions add with numerator `M * R^2 + R`. -/
theorem transition_add_base_le {A : PowerSeries ℝ} (M : ℝ) {R : ℝ}
    (hA0 : PowerSeries.coeff 0 A = 0) (hA : CoeffNonnegative A)
    (hR : 0 ≤ R) :
    CoeffLE (transitionMajorant M R A + baseVariationMajorant R A)
      (combinedMajorant M R A) := by
  have h := baseVariationMajorant_le hA0 hA hR
  intro n
  rw [map_add]
  calc
    PowerSeries.coeff n (transitionMajorant M R A) +
        PowerSeries.coeff n (baseVariationMajorant R A) ≤
        PowerSeries.coeff n (transitionMajorant M R A) +
          PowerSeries.coeff n (PowerSeries.C R *
            (A ^ 2 * (1 - PowerSeries.C R * A)⁻¹)) := add_le_add (le_refl _) (h n)
    _ = PowerSeries.coeff n (combinedMajorant M R A) := by
      rw [← map_add]
      congr 1
      simp only [transitionMajorant, combinedMajorant, map_add]
      ring

/-- If the two concrete coefficient contributions have their Cauchy bounds,
their difference has the combined bound. No individual cocycle condition
is required or asserted for either contribution. -/
theorem discrepancy_norm_le_combined
    {E : Type*} [SeminormedAddCommGroup E]
    {A : PowerSeries ℝ} (M : ℝ) {R : ℝ}
    (hA0 : PowerSeries.coeff 0 A = 0) (hA : CoeffNonnegative A)
    (hR : 0 ≤ R) (n : ℕ) (trans base : E)
    (ht : ‖trans‖ ≤ PowerSeries.coeff n (transitionMajorant M R A))
    (hb : ‖base‖ ≤ PowerSeries.coeff n (baseVariationMajorant R A)) :
    ‖trans - base‖ ≤ PowerSeries.coeff n (combinedMajorant M R A) := by
  calc
    ‖trans - base‖ ≤ ‖trans‖ + ‖base‖ := norm_sub_le _ _
    _ ≤ PowerSeries.coeff n (transitionMajorant M R A) +
        PowerSeries.coeff n (baseVariationMajorant R A) := add_le_add ht hb
    _ ≤ PowerSeries.coeff n (combinedMajorant M R A) := by
      simpa only [map_add] using transition_add_base_le M hA0 hA hR n

theorem combinedMajorant_coeff (A : PowerSeries ℝ)
    (hA0 : PowerSeries.coeff 0 A = 0) (M R : ℝ) (n : ℕ) :
    PowerSeries.coeff n (combinedMajorant M R A) =
      weightedCoefficientSum (M * R ^ 2 + R) R (fun j => PowerSeries.coeff j A) n :=
  formal_weighted_coeff A hA0 (M * R ^ 2 + R) R n

/-- The degree-n combined bound depends only on coefficients below n. -/
theorem combinedMajorant_coeff_congr (A B : PowerSeries ℝ)
    (hA0 : PowerSeries.coeff 0 A = 0) (hB0 : PowerSeries.coeff 0 B = 0)
    (M R : ℝ) (n : ℕ)
    (h : ∀ j < n, PowerSeries.coeff j A = PowerSeries.coeff j B) :
    PowerSeries.coeff n (combinedMajorant M R A) =
      PowerSeries.coeff n (combinedMajorant M R B) := by
  rw [combinedMajorant_coeff A hA0, combinedMajorant_coeff B hB0]
  exact weightedCoefficientSum_congr _ _ _ _ n h

/-- The scalar recurrence is matched to the actual degree index used by
the geometric correction: a degree n correction costs the divisor e(n-1). -/
theorem discrepancy_norm_le_scalar
    {E : Type*} [SeminormedAddCommGroup E]
    (e : ℕ → ℝ) (M R : ℝ)
    (he : ∀ n, 0 < n → 0 < e n) (hM : 0 < M) (hR : 0 < R)
    (n : ℕ) (hn : 2 ≤ n) (trans base : E)
    (ht : ‖trans‖ ≤ PowerSeries.coeff n
      (transitionMajorant M R (formalMajorantSolution e (M * R ^ 2 + R) R)))
    (hb : ‖base‖ ≤ PowerSeries.coeff n
      (baseVariationMajorant R (formalMajorantSolution e (M * R ^ 2 + R) R))) :
    ‖trans - base‖ ≤ e (n - 1) * majorantSolutionSequence e (M * R ^ 2 + R) R n := by
  have hM₀ : 0 < M * R ^ 2 + R := by positivity
  have h0 : PowerSeries.coeff 0 (formalMajorantSolution e (M * R ^ 2 + R) R) = 0 := by
    rw [formalMajorantSolution_coeff, majorantSolutionSequence_zero]
  have hpos : CoeffNonnegative (formalMajorantSolution e (M * R ^ 2 + R) R) := by
    intro j
    rw [formalMajorantSolution_coeff]
    exact Theorem38.scalar_coeff_nonneg e _ R he hM₀.le hR.le j
  have h := discrepancy_norm_le_combined M h0 hpos hR.le n trans base ht hb
  rw [combinedMajorant_coeff _ h0] at h
  simp_rw [formalMajorantSolution_coeff] at h
  simpa only [majorantSolutionSequence_eq e _ R he n hn] using h

end Ueda

end

end Component_MajorantCoefficientBounds

/- Component: CoefficientDiscrepancy.lean -/
section Component_CoefficientDiscrepancy

/-!
# Actual coefficient discrepancies and the transition majorant

The transition estimate is proved for actual finite Taylor polynomials
composed with the actual finite nonlinear correction.  Its only analytic
inputs are the bounds on the original homogeneous Taylor coefficients.
Lower-degree source and frozen target polynomials are removed only after
extracting the specified degree.  The base-variation term is retained.
-/

namespace Ueda

open scoped BigOperators
open SiegelMajorant

noncomputable section

variable {ι α κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype α] [Fintype κ] [DecidableEq κ]

/-- The exact Fischer norm of the homogeneous component depends only on
coefficients of that degree. -/
public theorem fischerNorm_congr_degree (n : ℕ)
    (P Q : α → MvPolynomial ι ℂ)
    (h : ∀ o d, d.degree = n → (P o).coeff d = (Q o).coeff d) :
    fischerNorm n P = fischerNorm n Q := by
  apply congrArg Real.sqrt
  unfold fischerEnergy
  apply Finset.sum_congr rfl
  intro o ho
  apply Finset.sum_congr rfl
  intro d hd
  rw [h o d ((mem_homogeneousIndices n d).mp hd)]

public theorem polynomialTensorL2_sub (n : ℕ) (P Q : α → MvPolynomial ι ℂ) :
    polynomialTensorL2 n (fun o => P o - Q o) =
      polynomialTensorL2 n P - polynomialTensorL2 n Q := by
  ext ov
  simp [polynomialTensorL2, polynomialTensor, sub_div]

public theorem fischerNorm_sub_le (n : ℕ) (P Q : α → MvPolynomial ι ℂ) :
    fischerNorm n (fun o => P o - Q o) ≤ fischerNorm n P + fischerNorm n Q := by
  simpa only [← norm_polynomialTensorL2, polynomialTensorL2_sub] using
    norm_sub_le (polynomialTensorL2 n P) (polynomialTensorL2 n Q)

/-- At the next degree the source prefix and frozen target prefix
contribute zero.  Their removal leaves exactly transition minus variation. -/
public theorem discrepancy_degree_identity (n : ℕ)
    (trans source target frozen : α → MvPolynomial ι ℂ)
    (hs : ∀ o d, d.degree = n → (source o).coeff d = 0)
    (hf : ∀ o d, d.degree = n → (frozen o).coeff d = 0) :
    fischerNorm n (fun o => trans o + source o - target o) =
      fischerNorm n (fun o => trans o - (target o - frozen o)) := by
  apply fischerNorm_congr_degree
  intro o d hd
  simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_add,
    hs o d hd, hf o d hd, add_zero, sub_zero]

/-- A finite prefix of homogeneous lower-degree polynomials has no
coefficient in the next degree. -/
public theorem lower_homogeneous_sum_coeff_zero (n : ℕ) (d : κ → ℕ)
    (P : κ → α → MvPolynomial ι ℂ)
    (hP : ∀ k, VectorHomogeneous (d k) (P k)) (hd : ∀ k, d k < n)
    (o : α) (a : ι →₀ ℕ) (ha : a.degree = n) :
    (∑ k, P k o).coeff a = 0 := by
  rw [MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro k hk
  by_contra hne
  have heq := hP k o a hne
  have hlt := hd k
  omega

/-- The truncated transition Taylor polynomial after the inverse-prefix
substitution.  Terms above the extracted degree cause no difficulty. -/
@[expose] public def transitionSubstitution (N : ℕ)
    (P : ℕ → α → MvPolynomial ι ℂ)
    (H : κ → ι → MvPolynomial ι ℂ) : α → MvPolynomial ι ℂ :=
  fun o => ∑ m ∈ Finset.range (N + 1),
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i => MvPolynomial.X i + ∑ k, H k i) (P m o)

/-- Actual finite-dimensional Fischer--composition estimate for the
transition term.  The hypotheses `hTaylor` are the ordinary Cauchy bounds
on degree-(m+2) Taylor pieces, before any nonlinear substitution. -/
public theorem transitionSubstitution_bound
    (N : ℕ) (d : κ → ℕ) (b : κ → ℝ) (hd : ∀ k, 0 < d k)
    (P : ℕ → α → MvPolynomial ι ℂ)
    (hP : ∀ m, VectorHomogeneous (m + 2) (P m))
    (H : κ → ι → MvPolynomial ι ℂ)
    (hH : ∀ k, VectorHomogeneous (d k) (H k))
    (hb : ∀ k, fischerNorm (d k) (H k) ≤ b k)
    (M R : ℝ) (hTaylor : ∀ m, fischerNorm (m + 2) (P m) ≤ M * R ^ (m + 2)) :
    fischerNorm N (transitionSubstitution N P H) ≤
      PowerSeries.coeff N (transitionMajorant M R (finiteScalarCorrection d b)) := by
  have hb0 : ∀ k, 0 ≤ b k := fun k => (Real.sqrt_nonneg _).trans (hb k)
  have hnon := finiteScalarCorrection_nonnegative d b hb0
  have hzero := finiteScalarCorrection_zero d b hd
  calc
    fischerNorm N (transitionSubstitution N P H) ≤
        ∑ m ∈ Finset.range (N + 1),
          fischerNorm N (fun o => MvPolynomial.eval₂Hom MvPolynomial.C
            (fun i => MvPolynomial.X i + ∑ k, H k i) (P m o)) :=
      fischerNorm_sum_le N _ _
    _ ≤ ∑ m ∈ Finset.range (N + 1),
        (M * R ^ (m + 2)) * PowerSeries.coeff N ((finiteScalarCorrection d b) ^ (m + 2)) := by
      apply Finset.sum_le_sum
      intro m hm
      exact (fischer_composition_coefficient_le (m + 2) N d b (P m) (hP m) H hH hb).trans
        (mul_le_mul_of_nonneg_right (hTaylor m)
          (coeffNonnegative_pow hnon (m + 2) N))
    _ = PowerSeries.coeff N (transitionMajorant M R (finiteScalarCorrection d b)) := by
      rw [transitionMajorant, PowerSeries.coeff_C_mul,
        formal_nonlinear_geometric_coeff _ hzero, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      rw [pow_add]
      ring

/-- The full discrepancy coefficient is bounded by the sum of the two
actual contributions.  Neither summand is asserted to be a cocycle. -/
public theorem discrepancy_fischer_bound (n : ℕ)
    (trans source target frozen : α → MvPolynomial ι ℂ)
    (hs : ∀ o d, d.degree = n → (source o).coeff d = 0)
    (hf : ∀ o d, d.degree = n → (frozen o).coeff d = 0)
    (transitionBound baseBound : ℝ) (ht : fischerNorm n trans ≤ transitionBound)
    (hb : fischerNorm n (fun o => target o - frozen o) ≤ baseBound) :
    fischerNorm n (fun o => trans o + source o - target o) ≤ transitionBound + baseBound := by
  rw [discrepancy_degree_identity n trans source target frozen hs hf]
  exact (fischerNorm_sub_le n trans (fun o => target o - frozen o)).trans
    (add_le_add ht hb)

end

end Ueda

end Component_CoefficientDiscrepancy

/- Component: BaseVariationBound.lean -/
section Component_BaseVariationBound

/-!
# The actual finite base-coordinate variation and its Fischer majorant

The arrays in this module are Taylor coefficients before composition.  A
degree-`d k` block of original variables is left untouched while a positive
degree Taylor block is composed with the current polynomial inverse prefix.
The resulting polynomial, not an abstract discrepancy with an assumed bound,
is estimated by `(A - X) * (C R * A) / (1 - C R * A)`.

The only analytic input to the final estimate is a bound on each original
Taylor coefficient array.  Identifying these arrays with holomorphic base
coordinate changes, and establishing their Cauchy estimates, are separate
geometric obligations.
-/

@[expose] public section

namespace Ueda

open scoped BigOperators
open SiegelMajorant

noncomputable section

/-- The positive, rather than constant, part of a formal geometric series. -/
theorem positive_geometric_coeff (A : PowerSeries ℝ)
    (hA0 : PowerSeries.coeff 0 A = 0) (R : ℝ) (n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.C R * A) *
      (1 - PowerSeries.C R * A)⁻¹) =
      ∑ m ∈ Finset.range (n + 1),
        R ^ (m + 1) * PowerSeries.coeff n (A ^ (m + 1)) := by
  let B : PowerSeries ℝ := PowerSeries.C R * A
  have hB : PowerSeries.coeff 0 B = 0 := by
    dsimp only [B]
    rw [PowerSeries.coeff_C_mul, hA0, mul_zero]
  have hstep : B * (1 - B)⁻¹ = B + B * (B * (1 - B)⁻¹) := by
    calc
      B * (1 - B)⁻¹ = B * (1 + B * (1 - B)⁻¹) :=
        congrArg (fun z : PowerSeries ℝ => B * z)
          (formal_one_sub_inverse_step B hB)
      _ = B + B * (B * (1 - B)⁻¹) := by ring
  change PowerSeries.coeff n (B * (1 - B)⁻¹) = _
  rw [formal_geometric_truncation_coeff B B (B * (1 - B)⁻¹) hB hstep n]
  apply Finset.sum_congr rfl
  intro m hm
  rw [← pow_succ]
  dsimp only [B]
  rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul]

/-- A monomial shifts coefficients by exactly its degree. -/
theorem coeff_monomial_mul_of_le (F : PowerSeries ℝ) (b : ℝ)
    {d n : ℕ} (hd : d ≤ n) :
    PowerSeries.coeff n (PowerSeries.monomial d b * F) =
      b * PowerSeries.coeff (n - d) F := by
  have hmono : PowerSeries.monomial d b =
      PowerSeries.C b * PowerSeries.X ^ d := by
    ext
    simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_monomial]
  rw [hmono, mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', ite_eq_left hd]

/-- Exact coefficient formula for the scalar base-coordinate majorant of a
finite nonlinear prefix.  No positivity assumption is needed for this identity. -/
theorem baseVariationMajorant_finite_coeff {κ : Type*} [Fintype κ]
    (N : ℕ) (d : κ → ℕ) (b : κ → ℝ) (R : ℝ)
    (hd0 : ∀ k, 0 < d k) (hdN : ∀ k, d k ≤ N) :
    PowerSeries.coeff N (baseVariationMajorant R (finiteScalarCorrection d b)) =
      ∑ k, ∑ m ∈ Finset.range (N - d k + 1),
        (b k * R ^ (m + 1)) *
          PowerSeries.coeff (N - d k) ((finiteScalarCorrection d b) ^ (m + 1)) := by
  classical
  have hA0 := finiteScalarCorrection_zero d b hd0
  have hsub : finiteScalarCorrection d b - PowerSeries.X =
      ∑ k, PowerSeries.monomial (d k) (b k) := by
    rw [finiteScalarCorrection]
    abel
  rw [baseVariationMajorant, hsub, mul_assoc, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [coeff_monomial_mul_of_le _ _ (hdN k),
    positive_geometric_coeff _ hA0 R (N - d k), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  ring

variable {ι α κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype α] [Fintype κ]

/-- The finite polynomial base variation at degree `N`.  In each summand the
original degree-`d k` variables are reattached after composing only the Taylor
variables with the actual current prefix `X + Σ H k`. -/
def finiteBaseVariation (N : ℕ) (d : κ → ℕ)
    (H : κ → ι → MvPolynomial ι ℂ)
    (G : (k : κ) → ℕ → (α × (Fin (d k) → ι)) → MvPolynomial ι ℂ)
    (o : α) : MvPolynomial ι ℂ :=
  ∑ k, ∑ m ∈ Finset.range (N - d k + 1),
    reattachPolynomial (d k) (fun ou =>
      MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => MvPolynomial.X i + ∑ l, H l i) (G k m ou)) o

/-- The Fischer bound for the concrete base variation.  `hGnorm` is precisely
a bound on each pre-composition Taylor array; the estimate of their sum and
composition is proved here.  The lower bound `2 ≤ d k` expresses the nonlinear
prefix used in the construction, and all ambient codimensions are retained. -/
theorem finite_base_variation_fischer_bound
    (N : ℕ) (d : κ → ℕ) (b : κ → ℝ) (R : ℝ)
    (hd : ∀ k, 2 ≤ d k) (hdN : ∀ k, d k ≤ N) (hb0 : ∀ k, 0 ≤ b k)
    (H : κ → ι → MvPolynomial ι ℂ)
    (hH : ∀ k, VectorHomogeneous (d k) (H k))
    (hHnorm : ∀ k, fischerNorm (d k) (H k) ≤ b k)
    (G : (k : κ) → ℕ → (α × (Fin (d k) → ι)) → MvPolynomial ι ℂ)
    (hG : ∀ k m, m ≤ N - d k → VectorHomogeneous (m + 1) (G k m))
    (hGnorm : ∀ k m, m ≤ N - d k →
      fischerNorm (m + 1) (G k m) ≤ b k * R ^ (m + 1)) :
    fischerNorm N (finiteBaseVariation N d H G) ≤
      PowerSeries.coeff N (baseVariationMajorant R (finiteScalarCorrection d b)) := by
  classical
  have hd0 : ∀ k, 0 < d k := fun k => by have := hd k; omega
  have hA := finiteScalarCorrection_nonnegative d b hb0
  rw [baseVariationMajorant_finite_coeff N d b R hd0 hdN]
  unfold finiteBaseVariation
  refine (fischerNorm_sum_le N Finset.univ _).trans ?_
  apply Finset.sum_le_sum
  intro k hk
  refine (fischerNorm_sum_le N (Finset.range (N - d k + 1)) _).trans ?_
  apply Finset.sum_le_sum
  intro m hm
  have hmN : m ≤ N - d k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hterm := fischer_mixed_composition_coefficient_le
    (d k) (m + 1) (N - d k) d b (G k m) (hG k m hmN) H hH hHnorm
  rw [Nat.add_sub_of_le (hdN k)] at hterm
  refine hterm.trans ?_
  change fischerNorm (m + 1) (G k m) *
      PowerSeries.coeff (N - d k) ((finiteScalarCorrection d b) ^ (m + 1)) ≤ _
  exact mul_le_mul_of_nonneg_right (hGnorm k m hmN)
    (coeffNonnegative_pow hA (m + 1) (N - d k))

end

end Ueda

end

end Component_BaseVariationBound

/- Component: CombinedDiscrepancyBound.lean -/
section Component_CombinedDiscrepancyBound

/-!
# The concrete two-contribution Fischer majorant

This file combines actual finite multivariate polynomial substitutions,
the untouched-variable estimate for the base variation, and the already
verified Siegel scalar recurrence.  Bounds are assumed only on the original
Taylor coefficient arrays and the already selected prefix coefficients.

The remaining geometric identification is explicit: these polynomial arrays
must be the Taylor arrays of the original transition and of the SAME chosen
ambient coefficient functions.  This file does not postulate a bound for a
geometric Ueda cocycle or assert the whole geometric theorem.
-/

namespace Ueda

open scoped BigOperators
open SiegelMajorant

noncomputable section

variable {ι α κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype α] [Fintype κ] [DecidableEq κ]

/-- The degree-N discrepancy expression after subtracting both inverse
equations and freezing the lower target coefficients on the center. -/
@[expose] public def finiteDiscrepancy (N : ℕ) (d : κ → ℕ)
    (P : ℕ → α → MvPolynomial ι ℂ)
    (H : κ → ι → MvPolynomial ι ℂ)
    (G : (k : κ) → ℕ → (α × (Fin (d k) → ι)) → MvPolynomial ι ℂ)
    (source frozen : α → MvPolynomial ι ℂ) : α → MvPolynomial ι ℂ :=
  fun o => transitionSubstitution N P H o + source o -
    (finiteBaseVariation N d H G o + frozen o)

/-- Concrete transition and base-coordinate Taylor bounds give the full
Fischer coefficient bound, retaining both contributions and their signs. -/
public theorem finite_discrepancy_majorant_bound
    (N : ℕ) (d : κ → ℕ) (b : κ → ℝ)
    (hd : ∀ k, 2 ≤ d k) (hdN : ∀ k, d k ≤ N)
    (P : ℕ → α → MvPolynomial ι ℂ)
    (hP : ∀ m, VectorHomogeneous (m + 2) (P m))
    (H : κ → ι → MvPolynomial ι ℂ)
    (hH : ∀ k, VectorHomogeneous (d k) (H k))
    (hHnorm : ∀ k, fischerNorm (d k) (H k) ≤ b k)
    (G : (k : κ) → ℕ → (α × (Fin (d k) → ι)) → MvPolynomial ι ℂ)
    (hG : ∀ k m, m ≤ N - d k → VectorHomogeneous (m + 1) (G k m))
    (M R : ℝ) (hR : 0 ≤ R)
    (hPnorm : ∀ m, fischerNorm (m + 2) (P m) ≤ M * R ^ (m + 2))
    (hGnorm : ∀ k m, m ≤ N - d k →
      fischerNorm (m + 1) (G k m) ≤ b k * R ^ (m + 1))
    (source frozen : α → MvPolynomial ι ℂ)
    (hs : ∀ o a, a.degree = N → (source o).coeff a = 0)
    (hf : ∀ o a, a.degree = N → (frozen o).coeff a = 0) :
    fischerNorm N (finiteDiscrepancy N d P H G source frozen) ≤
      PowerSeries.coeff N (combinedMajorant M R (finiteScalarCorrection d b)) := by
  have hd0 : ∀ k, 0 < d k := fun k => by have := hd k; omega
  have hb0 : ∀ k, 0 ≤ b k := fun k => (Real.sqrt_nonneg _).trans (hHnorm k)
  have ht := transitionSubstitution_bound N d b hd0 P hP H hH hHnorm M R hPnorm
  have hb := finite_base_variation_fischer_bound N d b R hd hdN hb0 H hH hHnorm G hG hGnorm
  have hdeg := discrepancy_degree_identity N (transitionSubstitution N P H)
    source (fun o => finiteBaseVariation N d H G o + frozen o) frozen hs hf
  simp only [add_sub_cancel_right] at hdeg
  calc
    fischerNorm N (finiteDiscrepancy N d P H G source frozen) =
        fischerNorm N (fun o => transitionSubstitution N P H o - finiteBaseVariation N d H G o) := hdeg
    _ ≤ fischerNorm N (transitionSubstitution N P H) +
        fischerNorm N (finiteBaseVariation N d H G) := fischerNorm_sub_le N _ _
    _ ≤ PowerSeries.coeff N (transitionMajorant M R (finiteScalarCorrection d b)) +
        PowerSeries.coeff N (baseVariationMajorant R (finiteScalarCorrection d b)) :=
      add_le_add ht hb
    _ ≤ PowerSeries.coeff N (combinedMajorant M R (finiteScalarCorrection d b)) := by
      simpa only [map_add] using transition_add_base_le M
        (finiteScalarCorrection_zero d b hd0)
        (finiteScalarCorrection_nonnegative d b hb0) hR N

/-- Matching the already fixed lower scalar coefficients identifies the
combined coefficient with e(N-1) A_N.  This equality does not use any
newly selected degree-N correction. -/
public theorem finite_combined_majorant_scalar_eq
    (N : ℕ) (hN : 2 ≤ N) (d : κ → ℕ) (b : κ → ℝ)
    (hd : ∀ k, 0 < d k)
    (e : ℕ → ℝ) (M R : ℝ) (he : ∀ n, 0 < n → 0 < e n)
    (hprefix : ∀ j < N,
      PowerSeries.coeff j (finiteScalarCorrection d b) =
        majorantSolutionSequence e (M * R ^ 2 + R) R j) :
    PowerSeries.coeff N (combinedMajorant M R (finiteScalarCorrection d b)) =
      e (N - 1) * majorantSolutionSequence e (M * R ^ 2 + R) R N := by
  have hA0 : PowerSeries.coeff 0 (formalMajorantSolution e (M * R ^ 2 + R) R) = 0 := by
    rw [formalMajorantSolution_coeff, majorantSolutionSequence_zero]
  rw [combinedMajorant_coeff_congr (finiteScalarCorrection d b)
    (formalMajorantSolution e (M * R ^ 2 + R) R)
    (finiteScalarCorrection_zero d b hd) hA0 M R N
    (fun j hj => by simpa only [formalMajorantSolution_coeff] using hprefix j hj)]
  rw [combinedMajorant_coeff _ hA0]
  simp_rw [formalMajorantSolution_coeff]
  exact (majorantSolutionSequence_eq e (M * R ^ 2 + R) R he N hN).symm

end

end Ueda

end Component_CombinedDiscrepancyBound

/- Component: TaylorDiscrepancy.lean -/
section Component_TaylorDiscrepancy

/-!
# The geometric discrepancy from ordinary finite Taylor residuals

The two actual inverse equations, the current type condition, and Taylor
expansions in the ORIGINAL transverse coordinates imply the finite
polynomial discrepancy used by the Fischer estimates.  Target coefficient
functions are transported by the actual frame matrices before taking their
ordinary Taylor expansions.  No hypothesis states the discrepancy formula
or a bound for the resulting Ueda cocycle.
-/

namespace Ueda

open scoped BigOperators
open Theorem38

noncomputable section

variable {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [CommRing R]

/-- Ordered-tensor polynomial with coefficients in the actual overlap ring. -/
@[expose] public def ringTensorPolynomial (q : ℕ)
    (a : (Fin q → ι) → R) : MvPolynomial ι R :=
  ∑ v, MvPolynomial.monomial (wordExponent v) (a v)

public theorem eval_ringTensorPolynomial (q : ℕ) (a : (Fin q → ι) → R)
    (x : ι → R) :
    MvPolynomial.eval x (ringTensorPolynomial q a) =
      ∑ v, a v * ∏ l, x (v l) := by
  have hX (i : ι) : MvPolynomial.eval x
      (MvPolynomial.monomial (Finsupp.single i 1) 1) = x i := by
    simpa only [MvPolynomial.X] using MvPolynomial.eval_X (f := x) i
  simp only [ringTensorPolynomial, map_sum, wordExponent,
    MvPolynomial.monomial_sum_index, map_mul, map_prod, MvPolynomial.eval_C, hX]

public theorem ringTensorPolynomial_degree (q : ℕ) (a : (Fin q → ι) → R)
    (d : ι →₀ ℕ) (hd : (ringTensorPolynomial q a).coeff d ≠ 0) :
    d.degree = q := by
  simp only [ringTensorPolynomial, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial] at hd
  obtain ⟨v, hv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have he : wordExponent v = d := by
    by_contra hn
    simp [hn] at hne
  rw [← he, wordExponent_degree]

/-- The actual target inverse prefix, with its ambient coefficient functions. -/
@[expose] public def ringTensorPrefix (d : κ → ℕ)
    (a : (k : κ) → ι → (Fin (d k) → ι) → R) (o : ι) : MvPolynomial ι R :=
  ∑ k, ringTensorPolynomial (d k) (a k o)

public theorem ringTensorPrefix_noLowTerms (d : κ → ℕ)
    (hd : ∀ k, 2 ≤ d k) (a : (k : κ) → ι → (Fin (d k) → ι) → R) :
    ∀ o b, b ∈ (ringTensorPrefix d a o).support → 2 ≤ b.sum (fun _ n => n) := by
  intro o b hb
  have hn := MvPolynomial.mem_support_iff.mp hb
  simp only [ringTensorPrefix, MvPolynomial.coeff_sum] at hn
  obtain ⟨k, hk, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have he := ringTensorPolynomial_degree (d k) (a k o) b hne
  change 2 ≤ b.degree
  rw [he]
  exact hd k

/-- Explicit tensor transport of the target coefficients, retaining the
actual output frame `T` and inverse input frame `S`. -/
@[expose] public def transportedRingTensor (q : ℕ) (T S : Matrix ι ι R)
    (a : ι → (Fin q → ι) → R) (o : ι) (v : Fin q → ι) : R :=
  ∑ j, ∑ w : Fin q → ι, T o j * a j w * ∏ l, S (w l) (v l)

public theorem prod_matrix_mulVec (q : ℕ) (S : Matrix ι ι R)
    (x : ι → R) (w : Fin q → ι) :
    (∏ l, S.mulVec x (w l)) =
      ∑ v : Fin q → ι, (∏ l, S (w l) (v l)) * ∏ l, x (v l) := by
  simp only [Matrix.mulVec_apply_eq_sum]
  have he := Fintype.prod_sum (fun l j => S (w l) j * x j)
  simpa only [Finset.prod_mul_distrib] using he

/-- Tensor transport is exactly actual polynomial evaluation in the changed
frame; it is not an assumed compatibility of unrelated coefficient arrays. -/
public theorem eval_transportedRingTensor (q : ℕ) (T S : Matrix ι ι R)
    (a : ι → (Fin q → ι) → R) (x : ι → R) (o : ι) :
    T.mulVec (fun j => MvPolynomial.eval (S.mulVec x) (ringTensorPolynomial q (a j))) o =
      MvPolynomial.eval x (ringTensorPolynomial q (transportedRingTensor q T S a o)) := by
  simp only [eval_ringTensorPolynomial, prod_matrix_mulVec, transportedRingTensor]
  simp only [Matrix.mulVec_apply_eq_sum, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  calc
    _ = ∑ j, ∑ v : Fin q → ι, ∑ w : Fin q → ι,
        T o j * (a j w * ((∏ l, S (w l) (v l)) * ∏ l, x (v l))) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

public theorem eval_transportedRingPrefix (d : κ → ℕ) (T S : Matrix ι ι R)
    (a : (k : κ) → ι → (Fin (d k) → ι) → R) (x : ι → R) (o : ι) :
    T.mulVec (fun j => MvPolynomial.eval (S.mulVec x) (ringTensorPrefix d a j)) o =
      ∑ k, ∑ v : Fin (d k) → ι,
        transportedRingTensor (d k) T S (a k) o v * ∏ l, x (v l) := by
  simp only [ringTensorPrefix, map_sum, Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  exact (eval_transportedRingTensor (d k) T S (a k) x o).trans
    (eval_ringTensorPolynomial (d k) _ x)

/-- Evaluate a scalar-coefficient word monomial in any complex algebra. -/
public theorem eval₂_word_monomial (c : ℂ →+* R) (x : ι → R)
    (q : ℕ) (v : Fin q → ι) (b : ℂ) :
    MvPolynomial.eval₂Hom c x (MvPolynomial.monomial (wordExponent v) b) =
      c b * ∏ l, x (v l) := by
  have hX (i : ι) : MvPolynomial.eval₂Hom c x
      (MvPolynomial.monomial (Finsupp.single i 1) 1) = x i := by
    simpa only [MvPolynomial.X] using MvPolynomial.eval₂Hom_X' c x i
  simp only [wordExponent, MvPolynomial.monomial_sum_index, map_mul,
    map_prod, MvPolynomial.eval₂Hom_C, hX]

/-- Polynomial substitution by the finite source inverse is obtained by
applying the ordinary source inverse equation, not by a new Taylor hypothesis. -/
public theorem eval₂_inverse_substitution (c : ℂ →+* R)
    (H : κ → ι → MvPolynomial ι ℂ) (x s : ι → R)
    (h : ∀ i, x i + MvPolynomial.eval₂Hom c x (∑ k, H k i) = s i)
    (P : MvPolynomial ι ℂ) :
    MvPolynomial.eval₂Hom c x
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => MvPolynomial.X i + ∑ k, H k i) P) =
      MvPolynomial.eval₂Hom c s P := by
  rw [MvPolynomial.map_eval₂Hom]
  have hc : (MvPolynomial.eval₂Hom c x).comp MvPolynomial.C = c := by
    ext z
    simp
  rw [hc]
  have hs : (fun i => MvPolynomial.eval₂Hom c x
      (MvPolynomial.X i + ∑ k, H k i)) = s := by
    funext i
    simpa only [map_add, MvPolynomial.eval₂Hom_X'] using h i
  rw [hs]


public theorem prod_coordinate_mem_pow (I : Ideal R) (q : ℕ)
    (x : ι → R) (hx : ∀ i, x i ∈ I) (v : Fin q → ι) :
    (∏ l, x (v l)) ∈ I ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Fin.prod_univ_succ, pow_succ']
    exact Ideal.mul_mem_mul (hx (v 0)) (ih (fun l => v l.succ))

public theorem eval₂_reattachPolynomial (c : ℂ →+* R) (x : ι → R)
    (q : ℕ) (Q : ι × (Fin q → ι) → MvPolynomial ι ℂ) (o : ι) :
    MvPolynomial.eval₂Hom c x (reattachPolynomial q Q o) =
      ∑ v, (∏ l, x (v l)) * MvPolynomial.eval₂Hom c x (Q (o, v)) := by
  simp only [reattachPolynomial, map_sum, map_mul, eval₂_word_monomial,
    map_one, one_mul]

public theorem eval₂_transitionSubstitution (c : ℂ →+* R)
    (H : κ → ι → MvPolynomial ι ℂ) (x s : ι → R)
    (h : ∀ i, x i + MvPolynomial.eval₂Hom c x (∑ k, H k i) = s i)
    (N : ℕ) (P : ℕ → ι → MvPolynomial ι ℂ) (o : ι) :
    MvPolynomial.eval₂Hom c x (transitionSubstitution N P H o) =
      ∑ m ∈ Finset.range (N + 1), MvPolynomial.eval₂Hom c s (P m o) := by
  simp only [transitionSubstitution, map_sum, eval₂_inverse_substitution c H x s h]

public theorem eval₂_finiteBaseVariation (c : ℂ →+* R)
    (H : κ → ι → MvPolynomial ι ℂ) (x s : ι → R)
    (h : ∀ i, x i + MvPolynomial.eval₂Hom c x (∑ k, H k i) = s i)
    (N : ℕ) (d : κ → ℕ)
    (G : (k : κ) → ℕ → (ι × (Fin (d k) → ι)) → MvPolynomial ι ℂ) (o : ι) :
    MvPolynomial.eval₂Hom c x (finiteBaseVariation N d H G o) =
      ∑ k, ∑ m ∈ Finset.range (N - d k + 1), ∑ v,
        (∏ l, x (v l)) * MvPolynomial.eval₂Hom c s (G k m (o, v)) := by
  simp only [finiteBaseVariation, map_sum, eval₂_reattachPolynomial,
    eval₂_inverse_substitution c H x s h]

/-- The frozen target coefficients define the actual lower-degree polynomial. -/
@[expose] public def frozenTensorPrefix (d : κ → ℕ)
    (b : (k : κ) → ι → (Fin (d k) → ι) → ℂ) (o : ι) : MvPolynomial ι ℂ :=
  ∑ k, tensorPolynomial (d k) (b k o)

public theorem eval₂_frozenTensorPrefix (c : ℂ →+* R) (x : ι → R)
    (d : κ → ℕ) (b : (k : κ) → ι → (Fin (d k) → ι) → ℂ) (o : ι) :
    MvPolynomial.eval₂Hom c x (frozenTensorPrefix d b o) =
      ∑ k, ∑ v, c (b k o v) * ∏ l, x (v l) := by
  simp only [frozenTensorPrefix, tensorPolynomial, map_sum, eval₂_word_monomial]


/-- Ordinary Taylor residuals of the transported target COEFFICIENTS give
the base-variation polynomial after substituting the source inverse.  The
untouched variable block supplies exactly the remaining ideal order. -/
public theorem target_prefix_taylor_residual
    (c : ℂ →+* R) (I : Ideal R) (T S : Matrix ι ι R)
    (N : ℕ) (d : κ → ℕ) (hdN : ∀ k, d k ≤ N)
    (H : κ → ι → MvPolynomial ι ℂ)
    (a : (k : κ) → ι → (Fin (d k) → ι) → R)
    (b : (k : κ) → ι → (Fin (d k) → ι) → ℂ)
    (G : (k : κ) → ℕ → (ι × (Fin (d k) → ι)) → MvPolynomial ι ℂ)
    (x s : ι → R) (hx : ∀ i, x i ∈ I)
    (hsource : ∀ i, x i + MvPolynomial.eval₂Hom c x (∑ k, H k i) = s i)
    (hTaylor : ∀ k o v,
      transportedRingTensor (d k) T S (a k) o v - c (b k o v) -
        (∑ m ∈ Finset.range (N - d k + 1), MvPolynomial.eval₂Hom c s (G k m (o, v))) ∈
          I ^ (N - d k + 1)) :
    ∀ o, T.mulVec (fun j => MvPolynomial.eval (S.mulVec x) (ringTensorPrefix d a j)) o -
      MvPolynomial.eval₂Hom c x
        (finiteBaseVariation N d H G o + frozenTensorPrefix d b o) ∈ I ^ (N + 1) := by
  intro o
  have hmem : (∑ k, ∑ v : Fin (d k) → ι,
      (transportedRingTensor (d k) T S (a k) o v - c (b k o v) -
        ∑ m ∈ Finset.range (N - d k + 1), MvPolynomial.eval₂Hom c s (G k m (o, v))) *
          ∏ l, x (v l)) ∈ I ^ (N + 1) := by
    apply (I ^ (N + 1)).sum_mem
    intro k hk
    apply (I ^ (N + 1)).sum_mem
    intro v hv
    have h := Ideal.mul_mem_mul (hTaylor k o v) (prod_coordinate_mem_pow I (d k) x hx v)
    have he : (N - d k + 1) + d k = N + 1 := by have := hdN k; omega
    simpa only [← pow_add, he] using h
  have hswap (k : κ) :
      (∑ v : Fin (d k) → ι,
        (∑ m ∈ Finset.range (N - d k + 1), MvPolynomial.eval₂Hom c s (G k m (o, v))) *
          ∏ l, x (v l)) =
      ∑ m ∈ Finset.range (N - d k + 1), ∑ v : Fin (d k) → ι,
        (∏ l, x (v l)) * MvPolynomial.eval₂Hom c s (G k m (o, v)) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m hm
    apply Finset.sum_congr rfl
    intro v hv
    exact mul_comm _ _
  have he : T.mulVec (fun j => MvPolynomial.eval (S.mulVec x) (ringTensorPrefix d a j)) o -
      MvPolynomial.eval₂Hom c x
        (finiteBaseVariation N d H G o + frozenTensorPrefix d b o) =
      ∑ k, ∑ v : Fin (d k) → ι,
        (transportedRingTensor (d k) T S (a k) o v - c (b k o v) -
          ∑ m ∈ Finset.range (N - d k + 1), MvPolynomial.eval₂Hom c s (G k m (o, v))) *
            ∏ l, x (v l) := by
    rw [eval_transportedRingPrefix, map_add,
      eval₂_finiteBaseVariation c H x s hsource, eval₂_frozenTensorPrefix]
    simp only [sub_mul, Finset.sum_sub_distrib, hswap]
    ring
  rw [he]
  exact hmem

/-- The actual discrepancy equals the finite Taylor discrepancy modulo the
next ideal power.  The assumptions on Taylor arrays concern the original
transition and target coefficient functions in `sL`, BEFORE substitution.
Neither the principal discrepancy nor its norm occurs in these assumptions. -/
public theorem discrepancy_eq_finite_taylor_mod
    (c : ℂ →+* R) (I : Ideal R) (T S : Matrix ι ι R) (hST : S * T = 1)
    (N : ℕ) (hN : 1 ≤ N) (d : κ → ℕ)
    (hd : ∀ k, 2 ≤ d k) (hdN : ∀ k, d k ≤ N)
    (H : κ → ι → MvPolynomial ι ℂ)
    (P : ℕ → ι → MvPolynomial ι ℂ)
    (a : (k : κ) → ι → (Fin (d k) → ι) → R)
    (b : (k : κ) → ι → (Fin (d k) → ι) → ℂ)
    (G : (k : κ) → ℕ → (ι × (Fin (d k) → ι)) → MvPolynomial ι ℂ)
    (xL xR sL sR : ι → R)
    (hxL : ∀ i, xL i ∈ I) (hxR : ∀ i, xR i ∈ I)
    (hL : ∀ i, xL i + MvPolynomial.eval₂Hom c xL (∑ k, H k i) = sL i)
    (hR : ∀ i, xR i + MvPolynomial.eval xR (ringTensorPrefix d a i) = sR i)
    (htype : ∀ i, T.mulVec xR i - xL i ∈ I ^ N)
    (hTransition : ∀ o, (T.mulVec sR o - sL o) -
      (∑ m ∈ Finset.range (N + 1), MvPolynomial.eval₂Hom c sL (P m o)) ∈ I ^ (N + 1))
    (hCoefficient : ∀ k o v,
      transportedRingTensor (d k) T S (a k) o v - c (b k o v) -
        (∑ m ∈ Finset.range (N - d k + 1), MvPolynomial.eval₂Hom c sL (G k m (o, v))) ∈
          I ^ (N - d k + 1)) :
    ∀ o, (T.mulVec xR o - xL o) -
      MvPolynomial.eval₂Hom c xL
        (finiteDiscrepancy N d P H G (fun i => ∑ k, H k i) (frozenTensorPrefix d b) o) ∈
          I ^ (N + 1) := by
  have hwords (i : ι) : HasNoLowTerms (polynomialWords (ringTensorPrefix d a i)) :=
    polynomialWords_min_degree _ 2 (ringTensorPrefix_noLowTerms d hd a i)
  have hframe (o : ι) :
      T.mulVec (fun j => MvPolynomial.eval xR (ringTensorPrefix d a j)) o -
        T.mulVec (fun j => MvPolynomial.eval (S.mulVec xL) (ringTensorPrefix d a j)) o ∈
          I ^ (N + 1) := by
    have h := inverse_frame_substitution_order I T S hST
      (fun i => polynomialWords (ringTensorPrefix d a i)) 2 hwords
      xL xR hxL hxR N hN htype o
    have he : N + 2 - 1 = N + 1 := by omega
    simpa only [polynomialWords_eval, he] using h
  have htarget := target_prefix_taylor_residual c I T S N d hdN H a b G
    xL sL hxL hL hCoefficient
  have hsL : sL = xL + fun i => MvPolynomial.eval₂Hom c xL (∑ k, H k i) := by
    funext i
    exact (hL i).symm
  have hsR : sR = xR + fun i => MvPolynomial.eval xR (ringTensorPrefix d a i) := by
    funext i
    exact (hR i).symm
  have hid (o : ι) : (T.mulVec xR o - xL o) =
      (T.mulVec sR o - sL o) + MvPolynomial.eval₂Hom c xL (∑ k, H k o) -
        T.mulVec (fun j => MvPolynomial.eval xR (ringTensorPrefix d a j)) o := by
    rw [hsL, hsR, Matrix.mulVec_add]
    simp only [Pi.add_apply]
    ring
  intro o
  have hmem := (I ^ (N + 1)).sub_mem
    ((I ^ (N + 1)).sub_mem (hTransition o) (hframe o)) (htarget o)
  convert hmem using 1
  rw [hid]
  simp only [finiteDiscrepancy, map_sub, map_add,
    eval₂_transitionSubstitution c H xL sL hL]
  ring


/-- The genuine quotient of multivariate polynomials retaining degrees ≤ N. -/
public abbrev PolynomialJet (ι : Type*) (N : ℕ) :=
  MvPolynomial ι ℂ ⧸ (MvPolynomial.idealOfVars ι ℂ) ^ (N + 1)

@[expose] public def polynomialJetMk (N : ℕ) : MvPolynomial ι ℂ →+* PolynomialJet ι N :=
  Ideal.Quotient.mk ((MvPolynomial.idealOfVars ι ℂ) ^ (N + 1))

@[expose] public def polynomialJetIdeal (N : ℕ) : Ideal (PolynomialJet ι N) :=
  Theorem38.jetIdeal (MvPolynomial.idealOfVars ι ℂ) N

/-- The ordinary finite Taylor map in a specified system of actual normal
coordinates.  In a geometric instance this must come from the local Taylor
theorem for ANY holomorphic normal coordinate system with invertible first
normal jet, not from assigning arbitrary jets to formal data.

This file does not construct this map from manifold charts.  Its input is
precisely a ring homomorphism to the actual truncated polynomial ring, with
its behavior on scalars, coordinates and the vanishing ideal.  It contains
no discrepancy formula, principal-part equality or quantitative bound. -/
public structure FiniteNormalTaylor (c : ℂ →+* R) (I : Ideal R)
    (x : ι → R) (N : ℕ) where
  toRingHom : R →+* PolynomialJet ι N
  scalar : toRingHom.comp c = (polynomialJetMk (ι := ι) N).comp MvPolynomial.C
  coordinate : ∀ i, toRingHom (x i) = polynomialJetMk N (MvPolynomial.X i)
  ideal_mem : ∀ z ∈ I, toRingHom z ∈ polynomialJetIdeal N

public theorem FiniteNormalTaylor.eval
    {c : ℂ →+* R} {I : Ideal R} {x : ι → R} {N : ℕ}
    (τ : FiniteNormalTaylor c I x N) (P : MvPolynomial ι ℂ) :
    τ.toRingHom (MvPolynomial.eval₂Hom c x P) = polynomialJetMk N P := by
  rw [MvPolynomial.map_eval₂Hom, τ.scalar]
  simp only [τ.coordinate]
  have h := (MvPolynomial.map_eval₂Hom MvPolynomial.C MvPolynomial.X
    (polynomialJetMk (ι := ι) N) P).symm
  simpa only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eta] using h

/-- Ideal-order equality gives equality of genuine truncated Taylor classes. -/
public theorem FiniteNormalTaylor.eq_of_residual
    {c : ℂ →+* R} {I : Ideal R} {x : ι → R} {N : ℕ}
    (τ : FiniteNormalTaylor c I x N) (z : R) (P : MvPolynomial ι ℂ)
    (h : z - MvPolynomial.eval₂Hom c x P ∈ I ^ (N + 1)) :
    τ.toRingHom z = polynomialJetMk N P := by
  have hm := map_mem_ideal_pow τ.toRingHom I (polynomialJetIdeal N) τ.ideal_mem (N + 1) h
  rw [polynomialJetIdeal, Theorem38.jetIdeal_pow] at hm
  have hz := Ideal.mem_bot.mp hm
  rw [map_sub, τ.eval] at hz
  exact sub_eq_zero.mp hz

/-- Equality of classes in the polynomial quotient implies equality of
EVERY coefficient through degree N.  No faithfulness axiom is required. -/
public theorem polynomialJet_coeff_eq (N : ℕ) (P Q : MvPolynomial ι ℂ)
    (h : polynomialJetMk N P = polynomialJetMk N Q)
    (d : ι →₀ ℕ) (hd : d.degree ≤ N) : P.coeff d = Q.coeff d := by
  have hm := Ideal.Quotient.eq.mp h
  have hz := (MvPolynomial.mem_pow_idealOfVars_iff' (N + 1) (P - Q)).mp hm d (by omega)
  exact sub_eq_zero.mp (by simpa only [MvPolynomial.coeff_sub] using hz)

public theorem FiniteNormalTaylor.coeff_eq_of_residual
    {c : ℂ →+* R} {I : Ideal R} {x : ι → R} {N : ℕ}
    (τ : FiniteNormalTaylor c I x N) (z : R) (P J : MvPolynomial ι ℂ)
    (h : z - MvPolynomial.eval₂Hom c x P ∈ I ^ (N + 1))
    (hJ : τ.toRingHom z = polynomialJetMk N J)
    (d : ι →₀ ℕ) (hd : d.degree ≤ N) : J.coeff d = P.coeff d :=
  polynomialJet_coeff_eq N J P (hJ.symm.trans (τ.eq_of_residual z P h)) d hd

/-- The polynomial quotient always has an actual polynomial representative. -/
@[expose] public def polynomialJetRepresentative (N : ℕ) (z : PolynomialJet ι N) :
    MvPolynomial ι ℂ :=
  Classical.choose (Ideal.Quotient.mk_surjective z)

public theorem polynomialJetRepresentative_spec (N : ℕ) (z : PolynomialJet ι N) :
    polynomialJetMk N (polynomialJetRepresentative N z) = z :=
  Classical.choose_spec (Ideal.Quotient.mk_surjective z)

/-- An actual Taylor representative, chosen solely from the actual finite
Taylor ring map applied to the function germ. -/
@[expose] public def normalTaylorPolynomial
    {c : ℂ →+* R} {I : Ideal R} {x : ι → R} {N : ℕ}
    (τ : FiniteNormalTaylor c I x N) (z : ι → R) : ι → MvPolynomial ι ℂ :=
  fun o => polynomialJetRepresentative N (τ.toRingHom (z o))

/-- The homogeneous principal polynomial is defined from the actual Taylor
class, not from the proposed finite-discrepancy formula. -/
@[expose] public def normalPrincipalPolynomial
    {c : ℂ →+* R} {I : Ideal R} {x : ι → R} {N : ℕ}
    (τ : FiniteNormalTaylor c I x N) (z : ι → R) : ι → MvPolynomial ι ℂ :=
  fun o => tensorPolynomial N (polynomialTensor N (normalTaylorPolynomial τ z) o)

public theorem normalPrincipalPolynomial_homogeneous
    {c : ℂ →+* R} {I : Ideal R} {x : ι → R} {N : ℕ}
    (τ : FiniteNormalTaylor c I x N) (z : ι → R) :
    VectorHomogeneous N (normalPrincipalPolynomial τ z) :=
  vectorHomogeneous_tensorPolynomial N _

/-- The exact principal Fischer norm is identified by the proved Taylor
residual, with no assumed equality between the discrepancy and a polynomial. -/
public theorem normalPrincipalPolynomial_norm_of_residual
    {c : ℂ →+* R} {I : Ideal R} {x : ι → R} {N : ℕ}
    (τ : FiniteNormalTaylor c I x N) (z : ι → R) (P : ι → MvPolynomial ι ℂ)
    (h : ∀ o, z o - MvPolynomial.eval₂Hom c x (P o) ∈ I ^ (N + 1)) :
    fischerNorm N (normalPrincipalPolynomial τ z) = fischerNorm N P := by
  apply fischerNorm_congr_degree
  intro o d hd
  rw [normalPrincipalPolynomial, coeff_tensorPolynomial_polynomialTensor, ite_eq_left hd]
  exact τ.coeff_eq_of_residual (z o) (P o) (normalTaylorPolynomial τ z o) (h o)
    (polynomialJetRepresentative_spec N (τ.toRingHom (z o))).symm d hd.le


/-- The current type condition eliminates every lower Taylor coefficient.
This is proved from the ideal image and the actual polynomial quotient. -/
public theorem FiniteNormalTaylor.lower_coeff_zero
    {c : ℂ →+* R} {I : Ideal R} {x : ι → R} {N : ℕ}
    (τ : FiniteNormalTaylor c I x N) (z : R) (hz : z ∈ I ^ N)
    (J : MvPolynomial ι ℂ) (hJ : τ.toRingHom z = polynomialJetMk N J)
    (d : ι →₀ ℕ) (hd : d.degree < N) : J.coeff d = 0 := by
  have hm := map_mem_ideal_pow τ.toRingHom I (polynomialJetIdeal N) τ.ideal_mem N hz
  simp only [polynomialJetIdeal, Theorem38.jetIdeal, ← Ideal.map_pow] at hm
  obtain ⟨Q, hQ, hQeq⟩ := (Ideal.mem_map_iff_of_surjective
    (polynomialJetMk (ι := ι) N) Ideal.Quotient.mk_surjective).mp hm
  have he := polynomialJet_coeff_eq N Q J (hQeq.trans hJ) d (Nat.le_of_lt hd)
  rw [← he]
  exact (MvPolynomial.mem_pow_idealOfVars_iff' N Q).mp hQ d hd

/-- For an order-N actual discrepancy, the polynomial defined from its
Taylor map represents its whole finite jet and is homogeneous of degree N. -/
public theorem normalPrincipalPolynomial_represents
    {c : ℂ →+* R} {I : Ideal R} {x : ι → R} {N : ℕ}
    (τ : FiniteNormalTaylor c I x N) (z : ι → R) (hz : ∀ o, z o ∈ I ^ N) (o : ι) :
    polynomialJetMk N (normalPrincipalPolynomial τ z o) = τ.toRingHom (z o) := by
  have hJ := polynomialJetRepresentative_spec N (τ.toRingHom (z o))
  change polynomialJetMk N (normalTaylorPolynomial τ z o) = τ.toRingHom (z o) at hJ
  refine Eq.trans ?_ hJ
  apply Ideal.Quotient.eq.mpr
  apply (MvPolynomial.mem_pow_idealOfVars_iff' (N + 1) _).mpr
  intro d hd
  rw [MvPolynomial.coeff_sub, normalPrincipalPolynomial,
    coeff_tensorPolynomial_polynomialTensor]
  by_cases he : d.degree = N
  · rw [ite_eq_left he, sub_self]
  · rw [ite_eq_right he,
      τ.lower_coeff_zero (z o) (hz o) (normalTaylorPolynomial τ z o) hJ.symm d (by omega),
      sub_self]

/-- The homogeneous principal polynomial is unique; its definition does
not depend on a choice of polynomial representative of the Taylor class. -/
public theorem normalPrincipalPolynomial_unique
    {c : ℂ →+* R} {I : Ideal R} {x : ι → R} {N : ℕ}
    (τ : FiniteNormalTaylor c I x N) (z : ι → R) (hz : ∀ o, z o ∈ I ^ N)
    (P : ι → MvPolynomial ι ℂ) (hP : VectorHomogeneous N P)
    (he : ∀ o, polynomialJetMk N (P o) = τ.toRingHom (z o)) :
    normalPrincipalPolynomial τ z = P := by
  funext o
  ext d
  by_cases hd : d.degree = N
  · exact polynomialJet_coeff_eq N _ _
      ((normalPrincipalPolynomial_represents τ z hz o).trans (he o).symm) d hd.le
  · have hzP : (P o).coeff d = 0 := by
      by_contra hne
      exact hd (hP o d hne)
    rw [normalPrincipalPolynomial, coeff_tensorPolynomial_polynomialTensor,
      ite_eq_right hd, hzP]









end

end Ueda

end Component_TaylorDiscrepancy

/- Component: ApproximateTaylorDiscrepancy.lean -/
section Component_ApproximateTaylorDiscrepancy

/-!
# Original Taylor discrepancy for approximate inverse equations

The fixed-section induction produces inverse equations modulo the retained
power. This module proves that the exact-equation Taylor calculation is
unchanged by those residuals. No analytic inverse or exact section lift
is needed before taking the next coefficient.
-/

namespace Ueda

open scoped BigOperators

noncomputable section

variable {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [CommRing R]

public theorem eval₂Hom_sub_mem_of_variables_congr
    (c : ℂ →+* R) (J : Ideal R) (x y : ι → R)
    (hxy : ∀ i, x i - y i ∈ J) (P : MvPolynomial ι ℂ) :
    MvPolynomial.eval₂Hom c x P - MvPolynomial.eval₂Hom c y P ∈ J := by
  apply Ideal.Quotient.eq.mp
  have he : (fun i => (Ideal.Quotient.mk J) (x i)) =
      (fun i => (Ideal.Quotient.mk J) (y i)) :=
    funext (fun i => Ideal.Quotient.eq.mpr (hxy i))
  simp only [MvPolynomial.map_eval₂Hom, he]

public theorem discrepancy_eq_finite_taylor_of_inverse_mod
    (c : ℂ →+* R) (I : Ideal R) (T S : Matrix ι ι R) (hST : S * T = 1)
    (N : ℕ) (hN : 1 ≤ N) (d : κ → ℕ)
    (hd : ∀ k, 2 ≤ d k) (hdN : ∀ k, d k ≤ N)
    (H : κ → ι → MvPolynomial ι ℂ)
    (P : ℕ → ι → MvPolynomial ι ℂ)
    (a : (k : κ) → ι → (Fin (d k) → ι) → R)
    (b : (k : κ) → ι → (Fin (d k) → ι) → ℂ)
    (G : (k : κ) → ℕ → (ι × (Fin (d k) → ι)) → MvPolynomial ι ℂ)
    (xL xR sL sR : ι → R)
    (hxL : ∀ i, xL i ∈ I) (hxR : ∀ i, xR i ∈ I)
    (hL : ∀ i, xL i + MvPolynomial.eval₂Hom c xL (∑ k, H k i) - sL i ∈ I ^ (N + 1))
    (hR : ∀ i, xR i + MvPolynomial.eval xR (ringTensorPrefix d a i) - sR i ∈ I ^ (N + 1))
    (htype : ∀ i, T.mulVec xR i - xL i ∈ I ^ N)
    (hTransition : ∀ o, (T.mulVec sR o - sL o) -
      (∑ m ∈ Finset.range (N + 1), MvPolynomial.eval₂Hom c sL (P m o)) ∈ I ^ (N + 1))
    (hCoefficient : ∀ k o v,
      transportedRingTensor (d k) T S (a k) o v - c (b k o v) -
        (∑ m ∈ Finset.range (N - d k + 1), MvPolynomial.eval₂Hom c sL (G k m (o, v))) ∈
          I ^ (N - d k + 1)) :
    ∀ o, (T.mulVec xR o - xL o) -
      MvPolynomial.eval₂Hom c xL
        (finiteDiscrepancy N d P H G (fun i => ∑ k, H k i) (frozenTensorPrefix d b) o) ∈
          I ^ (N + 1) := by
  let sL₀ := fun i => xL i + MvPolynomial.eval₂Hom c xL (∑ k, H k i)
  let sR₀ := fun i => xR i + MvPolynomial.eval xR (ringTensorPrefix d a i)
  have hsum (Q : ℕ → MvPolynomial ι ℂ) (l : ℕ) :
      (∑ m ∈ Finset.range l, (MvPolynomial.eval₂Hom c sL₀ (Q m) -
        MvPolynomial.eval₂Hom c sL (Q m))) ∈ I ^ (N + 1) := by
    apply (I ^ (N + 1)).sum_mem
    intro m hm
    exact eval₂Hom_sub_mem_of_variables_congr c (I ^ (N + 1)) sL₀ sL hL (Q m)
  have htrans : ∀ o, (T.mulVec sR₀ o - sL₀ o) -
      (∑ m ∈ Finset.range (N + 1), MvPolynomial.eval₂Hom c sL₀ (P m o)) ∈
      I ^ (N + 1) := by
    intro o
    have hmul : T.mulVec (sR₀ - sR) o ∈ I ^ (N + 1) := by
      apply (I ^ (N + 1)).sum_mem
      intro i hi
      exact Ideal.mul_mem_left _ _ (hR i)
    have hm := (I ^ (N + 1)).sub_mem
      ((I ^ (N + 1)).sub_mem ((I ^ (N + 1)).add_mem (hTransition o) hmul) (hL o))
      (hsum (fun m => P m o) (N + 1))
    convert hm using 1
    simp only [Matrix.mulVec_sub, Pi.sub_apply, Finset.sum_sub_distrib, sL₀]
    ring
  have hcoeff : ∀ k o v,
      transportedRingTensor (d k) T S (a k) o v - c (b k o v) -
        (∑ m ∈ Finset.range (N - d k + 1), MvPolynomial.eval₂Hom c sL₀ (G k m (o, v))) ∈
          I ^ (N - d k + 1) := by
    intro k o v
    have hs := Ideal.pow_le_pow_right (by omega : N - d k + 1 ≤ N + 1)
      (hsum (fun m => G k m (o, v)) (N - d k + 1))
    have hm := (I ^ (N - d k + 1)).sub_mem (hCoefficient k o v) hs
    convert hm using 1
    simp only [Finset.sum_sub_distrib]
    ring
  exact discrepancy_eq_finite_taylor_mod c I T S hST N hN d hd hdN H P a b G
    xL xR sL₀ sR₀ hxL hxR (fun _ => rfl) (fun _ => rfl) htype htrans hcoeff

end

end Ueda

end Component_ApproximateTaylorDiscrepancy

/- Component: BoundedCorrectionStep.lean -/
section Component_BoundedCorrectionStep

/-!
# A bounded correction of the actual inverse prefix

This module combines proved Ueda-class invariance with a bounded Čech
primitive and an extension of that same primitive.  The new polynomial
prefix is the literal old prefix followed by the chosen homogeneous
polynomial; its inverse and improved type are proved.

The norm estimate for the old discrepancy, the classical bounded Čech
solver, and the homogeneous coefficient extension are explicit inputs.
This theorem does not by itself derive those inputs from Conditions I--V,
and it does not assert the geometric linearization theorem.
-/

namespace Ueda

open Theorem38

universe u v w z

variable {X J : Type u} [TopologicalSpace X]
  {ι : Type v} [Fintype ι]

/-- With the actual old inverse fixed, first use a higher-type witness to
prove its class vanishes. Choose a bounded primitive, extend this same
primitive, and prove the next inverse has improved type.  There is no
assumed operation extending states or preserving their prefixes.

`aSize`, `gSize`, and `fSize` can be the fixed-cover sup norms.  They are
left as functions because the proof only uses the displayed inequalities;
this avoids introducing a real supremum before boundedness is known. -/
public theorem bounded_polynomial_step_from_higher_type
    (S : SectionSheaf.{u, z} X) (U : J → TopologicalSpace.Opens X)
    (C : RingCover.{u, v, w} J ι)
    (N : ℕ) (hNil : ∀ j, C.ideal j ^ (N + 1) = ⊥)
    (s : LocalSystem C) (hs : InIdeal C s) (hflat : FlatLeadingLifts C s)
    (P : LocalPolynomial C) (hP : NonlinearPrefix C P)
    (m : ℕ) (hm : 1 ≤ m)
    (x w : LocalSystem C) (hx : InIdeal C x) (hw : InIdeal C w)
    (hex : SolvesInverse C P x s) (hws : Agree C 2 w s)
    (htx : HasType C m x) (htw : HasType C (m + 1) w)
    (R : PrincipalRealization S U C m)
    (hfaith : FaithfulPrincipalParts S U C m R)
    (aSize : CechZero S U → ℝ) (gSize : CechOne S U → ℝ)
    (fSize : LocalPolynomial C → ℝ)
    (aBounded : CechZero S U → Prop) (gBounded : CechOne S U → Prop)
    (K D e A : ℝ) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (he : 0 < e) (hA : 0 ≤ A) (hcost : 2 * K * D ≤ e⁻¹)
    (hsolve : ∀ g : CechOne S U, gBounded g → CechCoboundary S U g →
      ∃ b : CechZero S U, IsCechPrimitive S U g b ∧ aBounded b ∧
        aSize b ≤ K * gSize g)
    (hextend : ∀ b : CechZero S U, aBounded b → ∃ F : LocalPolynomial C,
      ∃ hF : HomogeneousDegree C (m + 1) F,
      R.localPart (Eval C F x)
        (eval_mem_order C (m + 1) F (homogeneous_degree_atLeast C _ F hF) x hx) = b ∧
      fSize F ≤ D * aSize b)
    (hgBounded : gBounded (R.discrepancyPart x htx))
    (hg : gSize (R.discrepancyPart x htx) ≤ 2 * (e * A)) :
    ∃ b : CechZero S U, ∃ F : LocalPolynomial C, ∃ y : LocalSystem C,
      IsCechPrimitive S U (R.discrepancyPart x htx) b ∧
      HomogeneousDegree C (m + 1) F ∧ fSize F ≤ A ∧
      InIdeal C y ∧ SolvesInverse C (appendPolynomial C P F) y s ∧
      HasType C (m + 1) y ∧ Agree C (m + 1) x y := by
  have hxs := inverse_first_order C P hP x s hx hex
  have hzero := ueda_vanishing_of_higher_type_witness C s hs hflat m hm
    x w hx hw hxs hws htx htw
  have hboundary := realize_obstruction_vanishing S U C m R x htx hzero
  obtain ⟨b, hb, hbBounded, hbnorm⟩ := hsolve _ hgBounded hboundary
  obtain ⟨F, hFhom, hFrepr, hFnorm⟩ := hextend b hbBounded
  have hF := homogeneous_degree_atLeast C (m + 1) F hFhom
  have hP' := nonlinear_append C P F hP (m + 1) (by omega) hF
  obtain ⟨y, hy, hey⟩ := exists_nilpotent_inverse_system C N hNil
    (appendPolynomial C P F) hP' s hs
  have hstep := polynomial_step_of_coefficient_primitive S U C m hm R hfaith
    P F hP hF x y s hx hy hex hey htx b hb hFrepr
  refine ⟨b, F, y, hb, hFhom, ?_, hy, hey, hstep⟩
  have hbound : fSize F ≤ (2 * K * D) * (e * A) := calc
    fSize F ≤ D * aSize b := hFnorm
    _ ≤ D * (K * gSize (R.discrepancyPart x htx)) :=
      mul_le_mul_of_nonneg_left hbnorm hD
    _ ≤ D * (K * (2 * (e * A))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg hK) hD
    _ = (2 * K * D) * (e * A) := by ring
  exact correctionCostBound (2 * K * D) e A (e * A) (fSize F)
    (mul_nonneg (mul_nonneg (by norm_num) hK) hD) he hA hcost le_rfl hbound

end Ueda

end Component_BoundedCorrectionStep

/- Component: CauchyFischer.lean -/
section Component_CauchyFischer

/-!
# Ordinary vector-valued Cauchy bounds imply modified Fischer bounds

The input estimate is on the Euclidean norm of each ORIGINAL multivariate
Taylor coefficient, as supplied by the ordinary vector-valued polydisc
Cauchy inequality.  This file proves the entire passage to the modified
Fischer norm.  The factor depends only on the number of Taylor variables,
not on the dimension of the coefficient Hilbert space.  That coefficient
space may retain arbitrarily many untouched normal tensor slots.

The analytic Cauchy formula and its application to actual manifold charts
are not assumed as conclusions or instantiated in this file.
-/

namespace Ueda

open scoped BigOperators

noncomputable section

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- The Hilbert-valued ordinary Taylor coefficient of a vector polynomial. -/
@[expose] public def coefficientVector (P : α → MvPolynomial ι ℂ) (d : ι →₀ ℕ) :
    EuclideanSpace ℂ α := WithLp.toLp 2 (fun o => (P o).coeff d)

public theorem fischerEnergy_eq_coefficientVector (m : ℕ)
    (P : α → MvPolynomial ι ℂ) :
    fischerEnergy m P = ∑ d ∈ homogeneousIndices ι m,
      fischerWeight m d * ‖coefficientVector P d‖ ^ 2 := by
  unfold fischerEnergy
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [EuclideanSpace.norm_sq_eq]
  simp only [coefficientVector, WithLp.ofLp_toLp, Finset.mul_sum]

public theorem fischerWeight_le_one (m : ℕ) (d : ι →₀ ℕ) (hd : d.degree = m) :
    fischerWeight m d ≤ 1 := by
  rw [fischerWeight_eq_inv_multinomial m d hd]
  apply inv_le_one_of_one_le₀
  exact_mod_cast Nat.multinomial_pos d.support d

/-- There are no more degree-m monomials than ordered words of length m. -/
public theorem card_homogeneousIndices_le_words (m : ℕ) :
    (homogeneousIndices ι m).card ≤ (Fintype.card ι) ^ m := by
  have h := Finset.card_image_le (s := Finset.univ)
    (f := wordExponent (ι := ι) (q := m))
  simpa only [homogeneousIndices, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin] using h

/-- The coefficient Hilbert dimension never appears in this estimate.
In particular retained ξ-tensor slots do not produce a μ-dependent loss. -/
public theorem cauchy_coefficient_fischer_bound (m : ℕ)
    (P : α → MvPolynomial ι ℂ) (A η : ℝ) (hA : 0 ≤ A) (hη : 0 < η)
    (hCauchy : ∀ d, d.degree = m → ‖coefficientVector P d‖ ≤ A / η ^ m) :
    fischerNorm m P ≤ A * (Real.sqrt (Fintype.card ι : ℝ) / η) ^ m := by
  have hAη : 0 ≤ A / η ^ m := div_nonneg hA (pow_nonneg hη.le _)
  have henergy : fischerEnergy m P ≤
      (Fintype.card ι : ℝ) ^ m * (A / η ^ m) ^ 2 := by
    rw [fischerEnergy_eq_coefficientVector]
    calc
      _ ≤ ∑ d ∈ homogeneousIndices ι m, (A / η ^ m) ^ 2 := by
        apply Finset.sum_le_sum
        intro d hd
        have hdm := (mem_homogeneousIndices m d).mp hd
        calc
          _ ≤ fischerWeight m d * (A / η ^ m) ^ 2 :=
            mul_le_mul_of_nonneg_left
              ((sq_le_sq₀ (norm_nonneg _) hAη).2 (hCauchy d hdm))
              (fischerWeight_nonneg m d)
          _ ≤ 1 * (A / η ^ m) ^ 2 :=
            mul_le_mul_of_nonneg_right (fischerWeight_le_one m d hdm) (sq_nonneg _)
          _ = _ := one_mul _
      _ = ((homogeneousIndices ι m).card : ℝ) * (A / η ^ m) ^ 2 := by simp
      _ ≤ (Fintype.card ι : ℝ) ^ m * (A / η ^ m) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact_mod_cast card_homogeneousIndices_le_words (ι := ι) m
  have hroot : (Real.sqrt (Fintype.card ι : ℝ) ^ m) ^ 2 =
      (Fintype.card ι : ℝ) ^ m := by
    rw [← pow_mul, Nat.mul_comm m 2, pow_mul,
      Real.sq_sqrt (Nat.cast_nonneg (Fintype.card ι))]
  have hsquare : (A * (Real.sqrt (Fintype.card ι : ℝ) / η) ^ m) ^ 2 =
      (Fintype.card ι : ℝ) ^ m * (A / η ^ m) ^ 2 := by
    simp only [mul_pow, div_pow, hroot]
    ring
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity :
    0 ≤ A * (Real.sqrt (Fintype.card ι : ℝ) / η) ^ m)).1
  rw [Real.sq_sqrt (fischerEnergy_nonneg m P), hsquare]
  exact henergy

/-- A single enlarged Cauchy constant R works in every retained Hilbert
coefficient dimension and in every Taylor degree. -/
public theorem cauchy_coefficient_fischer_bound_of_radius (m : ℕ)
    (P : α → MvPolynomial ι ℂ) (A η R : ℝ) (hA : 0 ≤ A) (hη : 0 < η)
    (hR : Real.sqrt (Fintype.card ι : ℝ) / η ≤ R)
    (hCauchy : ∀ d, d.degree = m → ‖coefficientVector P d‖ ≤ A / η ^ m) :
    fischerNorm m P ≤ A * R ^ m := by
  apply (cauchy_coefficient_fischer_bound m P A η hA hη hCauchy).trans
  apply mul_le_mul_of_nonneg_left _ hA
  exact pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) hη.le) hR m




end

end Ueda

end Component_CauchyFischer

/- Component: CenterIdealGerms.lean -/
section Component_CenterIdealGerms

/-!
# The actual reduced-center ideal in a holomorphic local ring

At a point `x` of a subset `S`, the center ideal consists of holomorphic
germs that vanish on `S` near `x`.  It is the kernel of restriction to
function germs for `nhdsWithin x S`.  This differs from the maximal ideal
of functions whose value at the single point `x` is zero.

For a reduced analytic center this is its defining ideal.  The assertions
below use only that definition; identifying it with a finitely generated
ideal of a given defining system remains Condition I.  Global ideal-power
membership restricts to stalk ideal-power membership.  No converse, and
no global lifting assertion for ideal-sheaf powers, is used.
-/

open scoped Topology Manifold ContDiff
open Filter Set

namespace Ueda

universe u v

variable {X : Type u} [TopologicalSpace X]
  {E H : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace H] (I : ModelWithCorners ℂ E H) [ChartedSpace H X]

/-- Restriction of an ambient holomorphic point germ to the actual center. -/
@[expose] public def holomorphicCenterRestriction (S : Set X) (x : X) :
    HolomorphicAlong I {x} →+* Germ (𝓝[S] x) ℂ :=
  (restrictFunctionGerm (by
    simpa only [nhdsSet_singleton] using
      (nhdsWithin_le_nhds : 𝓝[S] x ≤ 𝓝 x))).comp
    (holomorphicAlongSubring I {x}).subtype

/-- The reduced-center ideal `I_{S,x}`, as distinct from the ambient maximal
ideal.  No smoothness of `S` or positive-dimensional restriction is imposed. -/
@[expose] public def centerIdealGerm (S : Set X) (x : X) :
    Ideal (HolomorphicAlong I {x}) :=
  RingHom.ker (holomorphicCenterRestriction I S x)

@[simp] public theorem holomorphicCenterRestriction_ofFun
    (S : Set X) (x : X) (f : X → ℂ)
    (hf : ∀ᶠ y in 𝓝ˢ ({x} : Set X), ContMDiffAt I 𝓘(ℂ) ∞ f y) :
    holomorphicCenterRestriction I S x (HolomorphicAlong.ofFun I f hf) =
      (f : Germ (𝓝[S] x) ℂ) := rfl

/-- Membership means vanishing on a neighborhood within the actual center. -/
public theorem ofFun_mem_centerIdealGerm_iff
    (S : Set X) (x : X) (f : X → ℂ)
    (hf : ∀ᶠ y in 𝓝ˢ ({x} : Set X), ContMDiffAt I 𝓘(ℂ) ∞ f y) :
    HolomorphicAlong.ofFun I f hf ∈ centerIdealGerm I S x ↔
      ∀ᶠ y in 𝓝[S] x, f y = 0 := by
  change (f : Germ (𝓝[S] x) ℂ) = (0 : Germ (𝓝[S] x) ℂ) ↔ _
  exact Germ.coe_eq

/-- The ideal depends only on the local germ of the center subset. -/
public theorem centerIdealGerm_eq_of_nhdsWithin_eq
    (S T : Set X) (x : X) (h : 𝓝[S] x = 𝓝[T] x) :
    centerIdealGerm I S x = centerIdealGerm I T x := by
  ext f
  obtain ⟨g, hg, hh⟩ := f.property
  have hfg : f = HolomorphicAlong.ofFun I g hh := Subtype.ext hg.symm
  rw [hfg, ofFun_mem_centerIdealGerm_iff, ofFun_mem_centerIdealGerm_iff, h]

/-- Passing to a neighborhood in a cover does not change the center ideal
at its points.  In particular `I_{Z ∩ V,x} = I_{Z,x}` for `x ∈ V` open. -/
public theorem centerIdealGerm_inter_of_mem_nhds
    (S V : Set X) (x : X) (hV : V ∈ 𝓝 x) :
    centerIdealGerm I (S ∩ V) x = centerIdealGerm I S x := by
  exact centerIdealGerm_eq_of_nhdsWithin_eq I (S ∩ V) S x
    (nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hV))

/-- The center ideal is contained in the ideal of functions vanishing at
the point, because the point itself belongs to the center. -/
public theorem centerIdealGerm_le_pointVanishingIdeal
    (S : Set X) (x : X) (hx : x ∈ S) :
    centerIdealGerm I S x ≤ holomorphicVanishingIdeal I {x} := by
  intro f hf
  obtain ⟨g, hg, hh⟩ := f.property
  have hfg : f = HolomorphicAlong.ofFun I g hh := Subtype.ext hg.symm
  rw [hfg, ofFun_mem_centerIdealGerm_iff] at hf
  rw [mem_holomorphicVanishingIdeal]
  intro y hy
  have hyx : y = x := mem_singleton_iff.mp hy
  subst y
  rw [hfg]
  change g x = 0
  exact hf.self_of_nhdsWithin hx

/-- The actual center ideal is proper at every point of the center. -/
public theorem centerIdealGerm_ne_top
    (S : Set X) (x : X) (hx : x ∈ S) :
    centerIdealGerm I S x ≠ ⊤ :=
  ne_top_of_le_ne_top (holomorphicVanishingIdeal_point_ne_top I x)
    (centerIdealGerm_le_pointVanishingIdeal I S x hx)

/-- The same center ideal lies in the maximal ideal of the actual local ring. -/
public theorem centerIdealGerm_le_maximalIdeal
    (S : Set X) (x : X) (hx : x ∈ S) :
    centerIdealGerm I S x ≤ IsLocalRing.maximalIdeal (HolomorphicAlong I {x}) :=
  IsLocalRing.le_maximalIdeal (centerIdealGerm_ne_top I S x hx)

/-- Restricting an actual germ vanishing on `S` gives a germ vanishing on `S`
near `x`, rather than only a germ vanishing at the point `x`. -/
public theorem holomorphicRestriction_mem_centerIdeal
    {S : Set X} (x : X) (hx : x ∈ S) (f : HolomorphicAlong I S)
    (hf : f ∈ holomorphicVanishingIdeal I S) :
    holomorphicRestriction I (singleton_subset_iff.mpr hx) f ∈
      centerIdealGerm I S x := by
  obtain ⟨g, hg, hh⟩ := f.property
  have hzero : ∀ y ∈ S, g y = 0 := by
    intro y hy
    have hv := (mem_holomorphicVanishingIdeal I f).mp hf y hy
    change Germ.value (restrictFunctionGerm (nhds_le_nhdsSet hy) f.val) = 0 at hv
    rw [← hg, restrictFunctionGerm_ofFun, Germ.value_ofFun] at hv
    exact hv
  change restrictFunctionGerm (by
      simpa only [nhdsSet_singleton] using
        (nhdsWithin_le_nhds : 𝓝[S] x ≤ 𝓝 x))
    (restrictFunctionGerm (nhdsSet_mono (singleton_subset_iff.mpr hx)) f.val) = 0
  rw [← hg, restrictFunctionGerm_ofFun, restrictFunctionGerm_ofFun]
  apply Germ.coe_eq.mpr
  exact eventually_nhdsWithin_of_forall hzero

/-- Restriction transports every global vanishing-ideal power into the
corresponding power of the genuine reduced-center stalk ideal. -/
public theorem holomorphicRestriction_mem_centerIdeal_pow
    {S : Set X} (x : X) (hx : x ∈ S) (d : ℕ)
    (f : HolomorphicAlong I S) (hf : f ∈ holomorphicVanishingIdeal I S ^ d) :
    holomorphicRestriction I (singleton_subset_iff.mpr hx) f ∈
      centerIdealGerm I S x ^ d := by
  exact map_mem_ideal_pow
    (holomorphicRestriction I (singleton_subset_iff.mpr hx))
    (holomorphicVanishingIdeal I S) (centerIdealGerm I S x)
    (holomorphicRestriction_mem_centerIdeal I x hx) d hf

/-- A germ defined along a center patch restricts to the ideal of the full
center at the point.  This is the local ideal used for a holomorphic cover. -/
public theorem holomorphicRestriction_patch_mem_centerIdeal_pow
    {S V : Set X} (x : X) (hxS : x ∈ S) (hxV : x ∈ V)
    (hV : IsOpen V) (d : ℕ) (f : HolomorphicAlong I (S ∩ V))
    (hf : f ∈ holomorphicVanishingIdeal I (S ∩ V) ^ d) :
    holomorphicRestriction I
      (singleton_subset_iff.mpr (show x ∈ S ∩ V from ⟨hxS, hxV⟩)) f ∈
      centerIdealGerm I S x ^ d := by
  rw [← centerIdealGerm_inter_of_mem_nhds I S V x (hV.mem_nhds hxV)]
  exact holomorphicRestriction_mem_centerIdeal_pow I (S := S ∩ V) x ⟨hxS, hxV⟩ d f hf

/-- The actual center-stalk order implies the weaker ambient-point order
needed only in the final Krull separation argument. -/
public theorem stalkwiseOrder_of_centerIdealGerm_pow
    {S : Set X} (d : ℕ) (f : HolomorphicAlong I S)
    (hf : ∀ (x : X) (hx : x ∈ S),
      holomorphicRestriction I (singleton_subset_iff.mpr hx) f ∈
        centerIdealGerm I S x ^ d) :
    StalkwiseOrder I S d f := by
  exact stalkwiseOrder_of_center_ideal_powers I d f
    (centerIdealGerm I S) (centerIdealGerm_le_pointVanishingIdeal I S) hf

/-- Condition I and an actual near-identity normalization preserve the
defining ideal of the whole reduced center and its first-order framing.
Both `u` and the factor `B` vanish along the center near the point. -/
public theorem holomorphic_normalization_preserves_centerIdeal
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (S : Set X) (x : X) (hx : x ∈ S)
    (s u : ι → HolomorphicAlong I {x})
    (B : Matrix ι ι (HolomorphicAlong I {x}))
    (hs : s = (1 + B).mulVec u)
    (hgen : Ideal.span (Set.range s) = centerIdealGerm I S x)
    (hu : ∀ i, u i ∈ centerIdealGerm I S x)
    (hB : ∀ i j, B i j ∈ centerIdealGerm I S x) :
    Ideal.span (Set.range u) = centerIdealGerm I S x ∧
      ∀ i, u i - s i ∈ centerIdealGerm I S x ^ 2 := by
  exact holomorphic_normalization_preserves_defining_ideal I x
    (centerIdealGerm I S x) (centerIdealGerm_ne_top I S x hx)
    s u B hs hgen hu hB

end Ueda

end Component_CenterIdealGerms

/- Component: RingCoverRefinement.lean -/
section Component_RingCoverRefinement

/-!
# Refinements and independent higher-type witnesses

The maps below are actual ring homomorphisms preserving ideals and the
transition/restriction diagrams. They restrict arbitrary existing systems,
not just a preselected normalization. A higher-type witness on the refined
cover is independent of the current system's higher coefficients.

The lci principal-part interpretation must commute with this restriction.
This is a universal naturality statement, not obstruction vanishing. The
vanishing and descent to the original fixed cover are proved here.
-/

namespace Ueda

universe u v w z

variable {J K : Type u} {ι : Type v} [Fintype ι]

/-- The ordinary ringed-cover restriction diagrams. -/
public structure RingCoverPullback (C : RingCover.{u, v, w} J ι)
    (D : RingCover.{u, v, w} K ι) (ρ : K → J) where
  chart : ∀ j, C.Ring (ρ j) →+* D.Ring j
  overlap : ∀ j k, C.Overlap (ρ j) (ρ k) →+* D.Overlap j k
  chart_mem : ∀ j a, a ∈ C.ideal (ρ j) → chart j a ∈ D.ideal j
  overlap_mem : ∀ j k a, a ∈ C.overlapIdeal (ρ j) (ρ k) →
    overlap j k a ∈ D.overlapIdeal j k
  left_comm : ∀ j k a, overlap j k (C.left (ρ j) (ρ k) a) =
    D.left j k (chart j a)
  right_comm : ∀ j k a, overlap j k (C.right (ρ j) (ρ k) a) =
    D.right j k (chart k a)
  transition_comm : ∀ j k i l,
    D.transition j k i l = overlap j k (C.transition (ρ j) (ρ k) i l)

variable {C : RingCover.{u, v, w} J ι} {D : RingCover.{u, v, w} K ι} {ρ : K → J}

@[expose] public def RingCoverPullback.system (F : RingCoverPullback C D ρ)
    (x : LocalSystem C) : LocalSystem D := fun j i => F.chart j (x (ρ j) i)

public theorem RingCoverPullback.system_inIdeal (F : RingCoverPullback C D ρ)
    (x : LocalSystem C) (hx : InIdeal C x) : InIdeal D (F.system x) := by
  intro j i
  exact F.chart_mem j _ (hx (ρ j) i)

public theorem RingCoverPullback.system_agree (F : RingCoverPullback C D ρ)
    (q : ℕ) (x y : LocalSystem C) (h : Agree C q x y) :
    Agree D q (F.system x) (F.system y) := by
  intro j i
  simpa only [RingCoverPullback.system, map_sub] using map_mem_ideal_pow (F.chart j)
    (C.ideal (ρ j)) (D.ideal j) (F.chart_mem j) q (h (ρ j) i)

public theorem RingCoverPullback.discrepancy (F : RingCoverPullback C D ρ)
    (x : LocalSystem C) (j k : K) (i : ι) :
    Discrepancy D (F.system x) j k i =
      F.overlap j k (Discrepancy C x (ρ j) (ρ k) i) := by
  simp only [Discrepancy, RingCoverPullback.system, Pi.sub_apply,
    Matrix.mulVec_apply_eq_sum, F.transition_comm,
    ← F.left_comm, ← F.right_comm, map_sub, map_sum, map_mul]

public theorem RingCoverPullback.system_hasType (F : RingCoverPullback C D ρ)
    (m : ℕ) (x : LocalSystem C) (ht : HasType C m x) :
    HasType D m (F.system x) := by
  intro j k i
  rw [F.discrepancy]
  exact map_mem_ideal_pow (F.overlap j k) (C.overlapIdeal (ρ j) (ρ k))
    (D.overlapIdeal j k) (F.overlap_mem j k) (m + 1) (ht (ρ j) (ρ k) i)

variable {X : Type u} [TopologicalSpace X]

/-- One independent higher-type witness together with the ordinary
refinement maps and the lci naturality needed to read its class.
The witness does not depend on an already chosen nonlinear prefix.

The data `flat` are the classical lci/global parallel-section input on
the refined cover; the algebraic class comparison itself is proved. -/
public structure RefinedHigherTypeWitness
    (S : SectionSheaf.{u, z} X) (U : J → TopologicalSpace.Opens X)
    (C : RingCover.{u, v, w} J ι) (s : LocalSystem C) (hs : InIdeal C s)
    (m : ℕ) (R : PrincipalRealization S U C m) where
  Index : Type u
  openCover : Index → TopologicalSpace.Opens X
  indexMap : Index → J
  subordinate : ∀ a, openCover a ≤ U (indexMap a)
  covers : ∀ j x, x ∈ U j → ∃ a, x ∈ openCover a
  refinedRing : RingCover.{u, v, w} Index ι
  pullback : RingCoverPullback C refinedRing indexMap
  flat : FlatLeadingLifts refinedRing (pullback.system s)
  principal : PrincipalRealization S openCover refinedRing m
  natural : ∀ (x : LocalSystem C) (hx : HasType C m x),
    principal.discrepancyPart (pullback.system x) (pullback.system_hasType m x hx) =
      refineCechOne S U openCover indexMap subordinate (R.discrepancyPart x hx)
  witness : LocalSystem refinedRing
  inIdeal : InIdeal refinedRing witness
  firstOrder : Agree refinedRing 2 witness (pullback.system s)
  higherType : HasType refinedRing (m + 1) witness

/-- Every current type-m system in the fixed first-order frame has zero
class if any independent type-(m+1) witness exists on the stated refinement.
The output primitive is on the ORIGINAL cover used for norm estimates. -/
public theorem current_boundary_of_refined_higher_witness
    (S : SectionSheaf.{u, z} X) (U : J → TopologicalSpace.Opens X)
    (C : RingCover.{u, v, w} J ι) (s : LocalSystem C) (hs : InIdeal C s)
    (m : ℕ) (hm : 1 ≤ m) (R : PrincipalRealization S U C m)
    (W : RefinedHigherTypeWitness S U C s hs m R)
    (x : LocalSystem C) (hx : InIdeal C x) (hxs : Agree C 2 x s)
    (htx : HasType C m x)
    (hcocycle : IsCechCocycle S U (R.discrepancyPart x htx)) :
    CechCoboundary S U (R.discrepancyPart x htx) := by
  exact ueda_vanishing_from_refined_higher_type S U W.openCover W.indexMap W.subordinate
    W.covers (R.discrepancyPart x htx) hcocycle W.refinedRing m hm
    (W.pullback.system s) (W.pullback.system_inIdeal s hs) W.flat
    (W.pullback.system x) W.witness (W.pullback.system_inIdeal x hx) W.inIdeal
    (W.pullback.system_agree 2 x s hxs) W.firstOrder
    (W.pullback.system_hasType m x htx) W.higherType W.principal (W.natural x htx)

end Ueda

end Component_RingCoverRefinement

/- Component: SectionCoverRefinement.lean -/
section Component_SectionCoverRefinement

/-!
# Concrete restrictions of the fixed-section/stalk cover

Refining ambient neighborhoods restricts actual holomorphic sections and
reindexes the same point stalks on overlaps.  The transition at a refined
point is exactly the original center value there.  These maps satisfy all
ring-cover pullback laws by ordinary restriction, with no extension of a
transition matrix away from the center.
-/

open scoped Topology Manifold ContDiff
open Set

namespace Ueda

universe u v

noncomputable section

variable {X : Type u} [TopologicalSpace X]
  {E H : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace H] (I : ModelWithCorners ℂ E H) [ChartedSpace H X]
  {J K ι : Type u} [Fintype ι]

public theorem holomorphicRestriction_mem_sectionCenterIdeal
    (Z V W : Set X) (hWV : W ⊆ V) (f : HolomorphicAlong I V)
    (hf : f ∈ sectionCenterIdeal I Z V) :
    holomorphicRestriction I hWV f ∈ sectionCenterIdeal I Z W := by
  rw [mem_sectionCenterIdeal] at hf ⊢
  intro x hx
  rw [holomorphicValue_restrict]
  exact hf x ⟨hx.1, hWV hx.2⟩

/-- The refined point is the same ambient point, now viewed in the
original overlap. -/
@[expose] public def refinedStalkPoint
    (Z : Set X) (V : J → Set X) (W : K → Set X)
    (ρ : K → J) (hWV : ∀ a, W a ⊆ V (ρ a)) (a b : K)
    (p : StalkOverlapPoints Z W a b) : StalkOverlapPoints Z V (ρ a) (ρ b) :=
  ⟨(p : X), p.property.1, hWV a p.property.2.1, hWV b p.property.2.2⟩

/-- Transition values are pulled back on the center itself. -/
@[expose] public def refinedSectionStalkTransition
    (Z : Set X) (V : J → Set X) (W : K → Set X)
    (ρ : K → J) (hWV : ∀ a, W a ⊆ V (ρ a))
    (T : ∀ j k, StalkOverlapPoints Z V j k → Matrix ι ι ℂ) :
    ∀ a b, StalkOverlapPoints Z W a b → Matrix ι ι ℂ :=
  fun a b p => T (ρ a) (ρ b) (refinedStalkPoint Z V W ρ hWV a b p)

/-- Restriction of an overlap family to the refined set of the same point
local rings.  No coherence of an arbitrary family is asserted. -/
@[expose] public def restrictStalkOverlapFamily
    (Z : Set X) (V : J → Set X) (W : K → Set X)
    (ρ : K → J) (hWV : ∀ a, W a ⊆ V (ρ a)) (a b : K) :
    (∀ p : StalkOverlapPoints Z V (ρ a) (ρ b), HolomorphicAlong I ({(p : X)} : Set X)) →+*
      (∀ p : StalkOverlapPoints Z W a b, HolomorphicAlong I ({(p : X)} : Set X)) where
  toFun f p := f (refinedStalkPoint Z V W ρ hWV a b p)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The concrete ring-cover pullback induced by an actual refinement of
ambient neighborhoods.  It restricts every existing current system, so the
higher-type witness is free to have completely different higher jets. -/
@[expose] public def fixedSectionStalkPullback
    (Z : Set X) (V : J → Set X) (W : K → Set X)
    (hV : ∀ j, IsOpen (V j)) (hW : ∀ a, IsOpen (W a))
    (ρ : K → J) (hWV : ∀ a, W a ⊆ V (ρ a))
    (T : ∀ j k, StalkOverlapPoints Z V j k → Matrix ι ι ℂ) :
    RingCoverPullback (fixedSectionStalkCover I Z V hV T)
      (fixedSectionStalkCover I Z W hW (refinedSectionStalkTransition Z V W ρ hWV T)) ρ where
  chart a := holomorphicRestriction I (hWV a)
  overlap a b := restrictStalkOverlapFamily I Z V W ρ hWV a b
  chart_mem a f hf := holomorphicRestriction_mem_sectionCenterIdeal I Z _ _ (hWV a) f hf
  overlap_mem a b f hf p := hf (refinedStalkPoint Z V W ρ hWV a b p)
  left_comm a b f := by
    funext p
    change sectionPointRestriction I (V (ρ a)) (p : X) (hWV a p.property.2.1) f =
      sectionPointRestriction I (W a) (p : X) p.property.2.1 (holomorphicRestriction I (hWV a) f)
    simpa only [sectionPointRestriction] using
      (holomorphicRestriction_trans I (hWV a)
        (singleton_subset_iff.mpr p.property.2.1) f).symm
  right_comm a b f := by
    funext p
    change sectionPointRestriction I (V (ρ b)) (p : X) (hWV b p.property.2.2) f =
      sectionPointRestriction I (W b) (p : X) p.property.2.2 (holomorphicRestriction I (hWV b) f)
    simpa only [sectionPointRestriction] using
      (holomorphicRestriction_trans I (hWV b)
        (singleton_subset_iff.mpr p.property.2.2) f).symm
  transition_comm _ _ _ _ := rfl

/-- Arbitrary current finite Ueda order survives this actual restriction. -/
public theorem fixedSectionStalkPullback_preserves_type
    (Z : Set X) (V : J → Set X) (W : K → Set X)
    (hV : ∀ j, IsOpen (V j)) (hW : ∀ a, IsOpen (W a))
    (ρ : K → J) (hWV : ∀ a, W a ⊆ V (ρ a))
    (T : ∀ j k, StalkOverlapPoints Z V j k → Matrix ι ι ℂ)
    (m : ℕ) (x : LocalSystem (fixedSectionStalkCover I Z V hV T))
    (hx : HasType (fixedSectionStalkCover I Z V hV T) m x) :
    HasType (fixedSectionStalkCover I Z W hW (refinedSectionStalkTransition Z V W ρ hWV T)) m
      ((fixedSectionStalkPullback I Z V W hV hW ρ hWV T).system x) :=
  (fixedSectionStalkPullback I Z V W hV hW ρ hWV T).system_hasType m x hx

end

end Ueda

end Component_SectionCoverRefinement

/- Component: FixedSectionLciModel.lean -/
section Component_FixedSectionLciModel

/-!
# The classical associated-graded boundary for actual fixed sections

The source of a principal-part operation is a locally represented family
of actual holomorphic point germs.  Arbitrary product-stalk families are
not asserted to define holomorphic sections.  The classical input is the
ordinary lci associated-graded identification, with its linearity,
next-order kernel, restriction naturality, and frame change.  Cartan's
fixed-Stein-section power reflection is kept separate.

In particular, point values in a normal fiber are NOT assumed to detect
the full next-order stalk ideal: at a single point the fiber map has a
larger kernel.  Faithfulness below concerns coherent sections on an open
set of the reduced center.
-/

open scoped Topology Manifold ContDiff BigOperators
open Filter Set TopologicalSpace

namespace Ueda

universe u v w

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

variable {X : Type u} [TopologicalSpace X]
  {E H : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace H] (I : ModelWithCorners ℂ E H) [ChartedSpace H X]
  (Z : Set X)

@[expose] public def centerOpen (V : Set X) (hV : IsOpen V) : Opens ↥Z :=
  ⟨Subtype.val ⁻¹' V, hV.preimage continuous_subtypeVal⟩

public abbrev RegionStalkFamily (A : Opens ↥Z) :=
  ∀ p : A, HolomorphicAlong I ({(p.val : X)} : Set X)

/-- Local representability by actual ambient holomorphic sections. -/
@[expose] public def StalkFamilyCoherent (A : Opens ↥Z) (f : RegionStalkFamily I Z A) : Prop :=
  ∀ p : A, ∃ B : Set X, IsOpen B ∧ (p.val : X) ∈ B ∧
    ∃ g : HolomorphicAlong I B, ∀ q : A, ∀ hqB : (q.val : X) ∈ B,
      f q = sectionPointRestriction I B (q.val : X) hqB g

variable {I Z}

public theorem stalkFamilyCoherent_zero (A : Opens ↥Z) :
    StalkFamilyCoherent I Z A 0 := by
  intro p
  exact ⟨Set.univ, isOpen_univ, mem_univ _, 0, fun _ _ => (map_zero _).symm⟩

public theorem stalkFamilyCoherent_restrict {A B : Opens ↥Z} (hBA : B ≤ A)
    (f : RegionStalkFamily I Z A) (hf : StalkFamilyCoherent I Z A f) :
    StalkFamilyCoherent I Z B (fun p => f ⟨p.val, hBA p.property⟩) := by
  intro p
  obtain ⟨W, hW, hpW, g, hg⟩ := hf ⟨p.val, hBA p.property⟩
  exact ⟨W, hW, hpW, g, fun q hqW => hg ⟨q.val, hBA q.property⟩ hqW⟩

public theorem stalkFamilyCoherent_add {A : Opens ↥Z}
    (f g : RegionStalkFamily I Z A)
    (hf : StalkFamilyCoherent I Z A f) (hg : StalkFamilyCoherent I Z A g) :
    StalkFamilyCoherent I Z A (f + g) := by
  intro p
  obtain ⟨B, hB, hpB, b, hb⟩ := hf p
  obtain ⟨D, hD, hpD, d, hd⟩ := hg p
  refine ⟨B ∩ D, hB.inter hD, ⟨hpB, hpD⟩,
    holomorphicRestriction I inter_subset_left b + holomorphicRestriction I inter_subset_right d, ?_⟩
  intro q hqBD
  change f q + g q = _
  rw [map_add, hb q hqBD.1, hd q hqBD.2]
  simp only [sectionPointRestriction, holomorphicRestriction_trans]

public theorem stalkFamilyCoherent_neg {A : Opens ↥Z}
    (f : RegionStalkFamily I Z A) (hf : StalkFamilyCoherent I Z A f) :
    StalkFamilyCoherent I Z A (-f) := by
  intro p
  obtain ⟨B, hB, hpB, b, hb⟩ := hf p
  exact ⟨B, hB, hpB, -b, fun q hqB => by
    change -f q = _
    rw [map_neg, hb q hqB]⟩

public theorem stalkFamilyCoherent_sub {A : Opens ↥Z}
    (f g : RegionStalkFamily I Z A)
    (hf : StalkFamilyCoherent I Z A f) (hg : StalkFamilyCoherent I Z A g) :
    StalkFamilyCoherent I Z A (f - g) := by
  simpa only [sub_eq_add_neg] using stalkFamilyCoherent_add f (-g) hf (stalkFamilyCoherent_neg g hg)

public theorem stalkFamilyCoherent_mul {A : Opens ↥Z}
    (f g : RegionStalkFamily I Z A)
    (hf : StalkFamilyCoherent I Z A f) (hg : StalkFamilyCoherent I Z A g) :
    StalkFamilyCoherent I Z A (f * g) := by
  intro p
  obtain ⟨B, hB, hpB, b, hb⟩ := hf p
  obtain ⟨D, hD, hpD, d, hd⟩ := hg p
  refine ⟨B ∩ D, hB.inter hD, ⟨hpB, hpD⟩,
    holomorphicRestriction I inter_subset_left b * holomorphicRestriction I inter_subset_right d, ?_⟩
  intro q hqBD
  change f q * g q = _
  rw [map_mul, hb q hqBD.1, hd q hqBD.2]
  simp only [sectionPointRestriction, holomorphicRestriction_trans]

public theorem stalkFamilyCoherent_sum {A : Opens ↥Z} {κ : Type*}
    (s : Finset κ) (f : κ → RegionStalkFamily I Z A)
    (hf : ∀ k ∈ s, StalkFamilyCoherent I Z A (f k)) :
    StalkFamilyCoherent I Z A (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using stalkFamilyCoherent_zero (I := I) A
  | @insert k s hk ih =>
      rw [Finset.sum_insert hk]
      exact stalkFamilyCoherent_add _ _ (hf k (by simp)) (ih (fun l hl => hf l (by simp [hl])))

variable {J ι : Type u} [Fintype ι]
  (V : J → Set X) (hV : ∀ j, IsOpen (V j))
  (T : ∀ j k, StalkOverlapPoints Z V j k → Matrix ι ι ℂ)

public abbrev RegionVector (A : Opens ↥Z) := ι → RegionStalkFamily I Z A

@[expose] public def RegionVectorCoherent (A : Opens ↥Z) (f : RegionVector (I := I) (Z := Z) (ι := ι) A) : Prop :=
  ∀ i, StalkFamilyCoherent I Z A (f i)

@[expose] public def RegionVectorOrder (A : Opens ↥Z) (q : ℕ)
    (f : RegionVector (I := I) (Z := Z) (ι := ι) A) : Prop :=
  ∀ i p, f i p ∈ centerStalkIdeal I Z (p.val : X) ^ q

@[expose] public def restrictRegionVector {A B : Opens ↥Z} (hBA : B ≤ A)
    (f : RegionVector (I := I) (Z := Z) (ι := ι) A) : RegionVector (I := I) (Z := Z) (ι := ι) B :=
  fun i p => f i ⟨p.val, hBA p.property⟩

public theorem restrictRegionVector_coherent {A B : Opens ↥Z} (hBA : B ≤ A)
    (f : RegionVector (I := I) (Z := Z) (ι := ι) A) (hf : RegionVectorCoherent A f) :
    RegionVectorCoherent B (restrictRegionVector hBA f) :=
  fun i => stalkFamilyCoherent_restrict hBA (f i) (hf i)

public theorem restrictRegionVector_order {A B : Opens ↥Z} (hBA : B ≤ A)
    (q : ℕ) (f : RegionVector (I := I) (Z := Z) (ι := ι) A) (hf : RegionVectorOrder A q f) :
    RegionVectorOrder B q (restrictRegionVector hBA f) := fun i p => hf i ⟨p.val, hBA p.property⟩

@[expose] public def chartRegionVector (j : J) (A : Opens ↥Z)
    (hj : A ≤ centerOpen Z (V j) (hV j))
    (f : ι → HolomorphicAlong I (V j)) : RegionVector (I := I) (Z := Z) (ι := ι) A :=
  fun i p => sectionPointRestriction I (V j) (p.val : X) (hj p.property) (f i)

public theorem chartRegionVector_coherent (j : J) (A : Opens ↥Z)
    (hj : A ≤ centerOpen Z (V j) (hV j)) (f : ι → HolomorphicAlong I (V j)) :
    RegionVectorCoherent A (chartRegionVector V hV j A hj f) := by
  intro i p
  exact ⟨V j, hV j, hj p.property, f i, fun _ _ => rfl⟩

public theorem chartRegionVector_order (j : J) (A : Opens ↥Z)
    (hj : A ≤ centerOpen Z (V j) (hV j)) (q : ℕ)
    (f : ι → HolomorphicAlong I (V j))
    (hf : ∀ i, f i ∈ sectionCenterIdeal I Z (V j) ^ q) :
    RegionVectorOrder A q (chartRegionVector V hV j A hj f) := by
  intro i p
  exact map_mem_ideal_pow (sectionPointRestriction I (V j) (p.val : X) (hj p.property))
    (sectionCenterIdeal I Z (V j)) (centerStalkIdeal I Z (p.val : X))
    (sectionPointRestriction_mem_center I Z (V j) (hV j) (p.val : X) ⟨p.val.property, hj p.property⟩)
    q (hf i)

@[expose] public def regionTransition (j k : J) (A : Opens ↥Z)
    (hj : A ≤ centerOpen Z (V j) (hV j)) (hk : A ≤ centerOpen Z (V k) (hV k))
    (i l : ι) : RegionStalkFamily I Z A :=
  fun p => holomorphicConstant I ({(p.val : X)} : Set X)
    (T j k ⟨p.val, p.val.property, hj p.property, hk p.property⟩ i l)

@[expose] public def transportRegionVector (j k : J) (A : Opens ↥Z)
    (hj : A ≤ centerOpen Z (V j) (hV j)) (hk : A ≤ centerOpen Z (V k) (hV k))
    (f : RegionVector (I := I) (Z := Z) (ι := ι) A) : RegionVector (I := I) (Z := Z) (ι := ι) A :=
  fun i => ∑ l, regionTransition V hV T j k A hj hk i l * f l

public theorem transportRegionVector_coherent (j k : J) (A : Opens ↥Z)
    (hj : A ≤ centerOpen Z (V j) (hV j)) (hk : A ≤ centerOpen Z (V k) (hV k))
    (hT : ∀ i l, StalkFamilyCoherent I Z A (regionTransition V hV T j k A hj hk i l))
    (f : RegionVector (I := I) (Z := Z) (ι := ι) A) (hf : RegionVectorCoherent A f) :
    RegionVectorCoherent A (transportRegionVector V hV T j k A hj hk f) := by
  intro i
  exact stalkFamilyCoherent_sum Finset.univ _
    (fun l _ => stalkFamilyCoherent_mul _ _ (hT i l) (hf l))

public theorem transportRegionVector_order (j k : J) (A : Opens ↥Z)
    (hj : A ≤ centerOpen Z (V j) (hV j)) (hk : A ≤ centerOpen Z (V k) (hV k))
    (q : ℕ) (f : RegionVector (I := I) (Z := Z) (ι := ι) A) (hf : RegionVectorOrder A q f) :
    RegionVectorOrder A q (transportRegionVector V hV T j k A hj hk f) := by
  intro i p
  simp only [transportRegionVector, Finset.sum_apply, Pi.mul_apply]
  exact (centerStalkIdeal I Z (p.val : X) ^ q).sum_mem
    (fun l _ => (centerStalkIdeal I Z (p.val : X) ^ q).mul_mem_left _ (hf l p))

/-- Only the actual locally constant transition and its ordinary cocycle
law are used in the principal calculations. -/
public structure CenterTransitionLaw : Prop where
  locally_constant : ∀ j k (p : StalkOverlapPoints Z V j k),
    ∃ B : Set X, IsOpen B ∧ (p : X) ∈ B ∧
      ∀ q : StalkOverlapPoints Z V j k, (q : X) ∈ B → T j k q = T j k p
  cocycle : ∀ j k l (p : Z) (hj : (p : X) ∈ V j)
    (hk : (p : X) ∈ V k) (hl : (p : X) ∈ V l),
    T j k ⟨p, p.property, hj, hk⟩ * T k l ⟨p, p.property, hk, hl⟩ =
      T j l ⟨p, p.property, hj, hl⟩

public theorem CenterTransitionLaw.coherent
    (hT : CenterTransitionLaw V T) (j k : J) (A : Opens ↥Z)
    (hj : A ≤ centerOpen Z (V j) (hV j)) (hk : A ≤ centerOpen Z (V k) (hV k))
    (i l : ι) : StalkFamilyCoherent I Z A (regionTransition V hV T j k A hj hk i l) := by
  intro p
  let p₀ : StalkOverlapPoints Z V j k := ⟨p.val, p.val.property, hj p.property, hk p.property⟩
  obtain ⟨B, hB, hpB, hconst⟩ := hT.locally_constant j k p₀
  refine ⟨B, hB, hpB, holomorphicConstant I B (T j k p₀ i l), ?_⟩
  intro q hqB
  change holomorphicConstant I ({(q.val : X)} : Set X)
      (T j k ⟨q.val, q.val.property, hj q.property, hk q.property⟩ i l) = _
  rw [hconst ⟨q.val, q.val.property, hj q.property, hk q.property⟩ hqB]
  rfl

/-- Coherent actual germ vectors of a given order form an additive group. -/
@[expose] public def coherentOrderVectors (A : Opens ↥Z) (q : ℕ) :
    AddSubgroup (RegionVector (I := I) (Z := Z) (ι := ι) A) where
  carrier := {f | RegionVectorCoherent A f ∧ RegionVectorOrder A q f}
  zero_mem' := ⟨fun _ => stalkFamilyCoherent_zero A, fun _ _ => Ideal.zero_mem _⟩
  add_mem' hf hg := ⟨fun i => stalkFamilyCoherent_add _ _ (hf.1 i) (hg.1 i),
    fun i p => (centerStalkIdeal I Z (p.val : X) ^ q).add_mem (hf.2 i p) (hg.2 i p)⟩
  neg_mem' hf := ⟨fun i => stalkFamilyCoherent_neg _ (hf.1 i),
    fun i p => (centerStalkIdeal I Z (p.val : X) ^ q).neg_mem (hf.2 i p)⟩

@[expose] public def restrictCoherentOrder {A B : Opens ↥Z} (hBA : B ≤ A) (q : ℕ) :
    coherentOrderVectors (I := I) (ι := ι) A q →+
      coherentOrderVectors (I := I) (ι := ι) B q where
  toFun f := ⟨restrictRegionVector hBA f.val,
    restrictRegionVector_coherent hBA f.val f.property.1,
    restrictRegionVector_order hBA q f.val f.property.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

@[expose] public def transportCoherentOrder
    (hT : CenterTransitionLaw V T) (j k : J) (A : Opens ↥Z)
    (hj : A ≤ centerOpen Z (V j) (hV j)) (hk : A ≤ centerOpen Z (V k) (hV k)) (q : ℕ) :
    coherentOrderVectors (I := I) (ι := ι) A q →+
      coherentOrderVectors (I := I) (ι := ι) A q where
  toFun f := ⟨transportRegionVector V hV T j k A hj hk f.val,
    transportRegionVector_coherent V hV T j k A hj hk (CenterTransitionLaw.coherent V hV T hT j k A hj hk)
      f.val f.property.1,
    transportRegionVector_order V hV T j k A hj hk q f.val f.property.2⟩
  map_zero' := by
    apply Subtype.ext
    funext i p
    simp [transportRegionVector]
  map_add' f g := by
    apply Subtype.ext
    funext i p
    simp [transportRegionVector, mul_add, Finset.sum_add_distrib]

/-- The classical lci map on coherent associated-graded sections.  These
are universal linear, quotient, restriction and frame identities.  There
is no field about any Ueda obstruction, primitive, or improved type. -/
public structure CoherentGradedPrincipal
    (hT : CenterTransitionLaw V T) (S : SectionSheaf.{u, w} ↥Z) (q : ℕ) where
  principal : ∀ j (A : Opens ↥Z), A ≤ centerOpen Z (V j) (hV j) →
    coherentOrderVectors (I := I) (ι := ι) A q →+ S.Section A
  kernel : ∀ j A hj f,
    principal j A hj f = 0 ↔ RegionVectorOrder A (q + 1) f.val
  restrict : ∀ j (A B : Opens ↥Z) (hj : A ≤ centerOpen Z (V j) (hV j))
    (hBA : B ≤ A) f,
    principal j B (hBA.trans hj) (restrictCoherentOrder hBA q f) =
      S.restrict hBA (principal j A hj f)
  frame : ∀ j k (A : Opens ↥Z)
    (hj : A ≤ centerOpen Z (V j) (hV j)) (hk : A ≤ centerOpen Z (V k) (hV k)) f,
    principal j A hj (transportCoherentOrder V hV T hT j k A hj hk q f) = principal k A hk f

public theorem CoherentGradedPrincipal.eq_iff_mod_next
    {hT : CenterTransitionLaw V T} {S : SectionSheaf.{u, w} ↥Z} {q : ℕ}
    (M : CoherentGradedPrincipal (I := I) V hV T hT S q)
    (j : J) (A : Opens ↥Z) (hj : A ≤ centerOpen Z (V j) (hV j))
    (f g : coherentOrderVectors (I := I) (ι := ι) A q) :
    M.principal j A hj f = M.principal j A hj g ↔
      RegionVectorOrder A (q + 1) (f.val - g.val) := by
  rw [← sub_eq_zero, ← map_sub]
  exact M.kernel j A hj (f - g)

@[expose] public def regionDiscrepancy (j k : J) (A : Opens ↥Z)
    (hj : A ≤ centerOpen Z (V j) (hV j)) (hk : A ≤ centerOpen Z (V k) (hV k))
    (x : LocalSystem (fixedSectionStalkCover I Z V hV T)) :
    RegionVector (I := I) (Z := Z) (ι := ι) A :=
  transportRegionVector V hV T j k A hj hk (chartRegionVector V hV k A hk (x k)) -
    chartRegionVector V hV j A hj (x j)

public theorem regionDiscrepancy_coherent
    (hT : CenterTransitionLaw V T) (j k : J) (A : Opens ↥Z)
    (hj : A ≤ centerOpen Z (V j) (hV j)) (hk : A ≤ centerOpen Z (V k) (hV k))
    (x : LocalSystem (fixedSectionStalkCover I Z V hV T)) :
    RegionVectorCoherent A (regionDiscrepancy V hV T j k A hj hk x) := by
  intro i
  exact stalkFamilyCoherent_sub _ _
    (transportRegionVector_coherent V hV T j k A hj hk (CenterTransitionLaw.coherent V hV T hT j k A hj hk)
      _ (chartRegionVector_coherent V hV k A hk (x k)) i)
    (chartRegionVector_coherent V hV j A hj (x j) i)

public theorem regionDiscrepancy_apply (j k : J) (A : Opens ↥Z)
    (hj : A ≤ centerOpen Z (V j) (hV j)) (hk : A ≤ centerOpen Z (V k) (hV k))
    (x : LocalSystem (fixedSectionStalkCover I Z V hV T)) (i : ι) (p : A) :
    regionDiscrepancy V hV T j k A hj hk x i p =
      Discrepancy (fixedSectionStalkCover I Z V hV T) x j k i
        ⟨p.val, p.val.property, hj p.property, hk p.property⟩ := by
  let C := fixedSectionStalkCover I Z V hV T
  let p₀ : StalkOverlapPoints Z V j k :=
    ⟨p.val, p.val.property, hj p.property, hk p.property⟩
  have hd : Discrepancy C x j k i =
      (∑ l, C.transition j k i l * C.right j k (x k l)) - C.left j k (x j i) := by
    simp only [Discrepancy, Pi.sub_apply, Matrix.mulVec_apply_eq_sum]
  rw [hd]
  change regionDiscrepancy V hV T j k A hj hk x i p =
    ((∑ l, (fun p : StalkOverlapPoints Z V j k =>
      holomorphicConstant I ({(p : X)} : Set X) (T j k p i l)) *
      (fun p : StalkOverlapPoints Z V j k =>
        sectionPointRestriction I (V k) (p : X) p.property.2.2 (x k l))) p₀) -
      sectionPointRestriction I (V j) (p₀ : X) p₀.property.2.1 (x j i)
  simp only [regionDiscrepancy, Pi.sub_apply, transportRegionVector,
    Finset.sum_apply, Pi.mul_apply, chartRegionVector, regionTransition]
  rfl

public theorem overlap_pow_at_point (j k : J) (n : ℕ)
    (f : (fixedSectionStalkCover I Z V hV T).Overlap j k)
    (hf : f ∈ (fixedSectionStalkCover I Z V hV T).overlapIdeal j k ^ n)
    (p : StalkOverlapPoints Z V j k) : f p ∈ centerStalkIdeal I Z (p : X) ^ n :=
  map_mem_ideal_pow
    (Pi.evalRingHom (fun p : StalkOverlapPoints Z V j k =>
      HolomorphicAlong I ({(p : X)} : Set X)) p)
    ((fixedSectionStalkCover I Z V hV T).overlapIdeal j k)
    (centerStalkIdeal I Z (p : X)) (fun _ ha => ha p) n hf

public theorem regionDiscrepancy_order (j k : J) (A : Opens ↥Z)
    (hj : A ≤ centerOpen Z (V j) (hV j)) (hk : A ≤ centerOpen Z (V k) (hV k))
    (m : ℕ) (x : LocalSystem (fixedSectionStalkCover I Z V hV T))
    (hx : HasType (fixedSectionStalkCover I Z V hV T) m x) :
    RegionVectorOrder A (m + 1) (regionDiscrepancy V hV T j k A hj hk x) := by
  intro i p
  rw [regionDiscrepancy_apply]
  exact overlap_pow_at_point (I := I) V hV T j k (m + 1)
    (Discrepancy (fixedSectionStalkCover I Z V hV T) x j k i) (hx j k i)
    ⟨p.val, p.val.property, hj p.property, hk p.property⟩

@[expose] public def coherentDiscrepancy
    (hT : CenterTransitionLaw V T) (j k : J) (A : Opens ↥Z)
    (hj : A ≤ centerOpen Z (V j) (hV j)) (hk : A ≤ centerOpen Z (V k) (hV k))
    (m : ℕ) (x : LocalSystem (fixedSectionStalkCover I Z V hV T))
    (hx : HasType (fixedSectionStalkCover I Z V hV T) m x) :
    coherentOrderVectors (I := I) (ι := ι) A (m + 1) :=
  ⟨regionDiscrepancy V hV T j k A hj hk x,
    regionDiscrepancy_coherent V hV T hT j k A hj hk x,
    regionDiscrepancy_order V hV T j k A hj hk m x hx⟩


@[expose] public def coherentChartSection (j : J) (A : Opens ↥Z)
    (hj : A ≤ centerOpen Z (V j) (hV j)) (q : ℕ)
    (f : ι → HolomorphicAlong I (V j))
    (hf : ∀ i, f i ∈ sectionCenterIdeal I Z (V j) ^ q) :
    coherentOrderVectors (I := I) (ι := ι) A q :=
  ⟨chartRegionVector V hV j A hj f,
    chartRegionVector_coherent V hV j A hj f,
    chartRegionVector_order V hV j A hj q f hf⟩

@[expose] public def CoherentGradedPrincipal.localPart
    {hT : CenterTransitionLaw V T} {S : SectionSheaf.{u, w} ↥Z} {q : ℕ}
    (M : CoherentGradedPrincipal (I := I) V hV T hT S q)
    (a : LocalSystem (fixedSectionStalkCover I Z V hV T))
    (ha : Agree (fixedSectionStalkCover I Z V hV T) q a 0) :
    CechZero S (fun j => centerOpen Z (V j) (hV j)) := fun j =>
  M.principal j _ le_rfl (coherentChartSection V hV j _ le_rfl q (a j)
    (fun i => by simpa only [Pi.zero_apply, sub_zero, fixedSectionStalkCover] using ha j i))

@[expose] public def CoherentGradedPrincipal.discrepancyPart
    {hT : CenterTransitionLaw V T} {S : SectionSheaf.{u, w} ↥Z} {m : ℕ}
    (M : CoherentGradedPrincipal (I := I) V hV T hT S (m + 1))
    (x : LocalSystem (fixedSectionStalkCover I Z V hV T))
    (hx : HasType (fixedSectionStalkCover I Z V hV T) m x) :
    CechOne S (fun j => centerOpen Z (V j) (hV j)) := fun j k =>
  M.principal j _ inf_le_left
    (coherentDiscrepancy V hV T hT j k _ inf_le_left inf_le_right m x hx)

public theorem CoherentGradedPrincipal.localPart_restrict
    {hT : CenterTransitionLaw V T} {S : SectionSheaf.{u, w} ↥Z} {q : ℕ}
    (M : CoherentGradedPrincipal (I := I) V hV T hT S q)
    (a : LocalSystem (fixedSectionStalkCover I Z V hV T))
    (ha : Agree (fixedSectionStalkCover I Z V hV T) q a 0)
    (j : J) (A : Opens ↥Z) (hj : A ≤ centerOpen Z (V j) (hV j)) :
    S.restrict hj (M.localPart V hV T a ha j) =
      M.principal j A hj (coherentChartSection V hV j A hj q (a j)
        (fun i => by simpa only [Pi.zero_apply, sub_zero, fixedSectionStalkCover] using ha j i)) := by
  exact (M.restrict j _ A le_rfl hj _).symm

public theorem CoherentGradedPrincipal.discrepancyPart_restrict
    {hT : CenterTransitionLaw V T} {S : SectionSheaf.{u, w} ↥Z} {m : ℕ}
    (M : CoherentGradedPrincipal (I := I) V hV T hT S (m + 1))
    (x : LocalSystem (fixedSectionStalkCover I Z V hV T))
    (hx : HasType (fixedSectionStalkCover I Z V hV T) m x)
    (j k : J) (A : Opens ↥Z) (hj : A ≤ centerOpen Z (V j) (hV j))
    (hk : A ≤ centerOpen Z (V k) (hV k)) :
    S.restrict (le_inf hj hk) (M.discrepancyPart V hV T x hx j k) =
      M.principal j A hj (coherentDiscrepancy V hV T hT j k A hj hk m x hx) := by
  have he := (M.restrict j _ A inf_le_left (le_inf hj hk)
    (coherentDiscrepancy V hV T hT j k _ inf_le_left inf_le_right m x hx)).symm
  refine he.trans ?_
  apply congrArg
  apply Subtype.ext
  funext i p
  change regionDiscrepancy V hV T j k _ inf_le_left inf_le_right x i
    ⟨p.val, hj p.property, hk p.property⟩ = regionDiscrepancy V hV T j k A hj hk x i p
  rw [regionDiscrepancy_apply, regionDiscrepancy_apply]

public theorem CoherentGradedPrincipal.discrepancyPart_congr
    {hT : CenterTransitionLaw V T} {S : SectionSheaf.{u, w} ↥Z} {m : ℕ}
    (M : CoherentGradedPrincipal (I := I) V hV T hT S (m + 1))
    (x y : LocalSystem (fixedSectionStalkCover I Z V hV T))
    (hx : HasType (fixedSectionStalkCover I Z V hV T) m x)
    (hy : HasType (fixedSectionStalkCover I Z V hV T) m y)
    (hxy : ∀ j k i, Discrepancy (fixedSectionStalkCover I Z V hV T) x j k i -
      Discrepancy (fixedSectionStalkCover I Z V hV T) y j k i ∈
        (fixedSectionStalkCover I Z V hV T).overlapIdeal j k ^ (m + 2)) :
    M.discrepancyPart V hV T x hx = M.discrepancyPart V hV T y hy := by
  funext j k
  apply (M.eq_iff_mod_next V hV T j _ inf_le_left _ _).mpr
  intro i p
  change regionDiscrepancy V hV T j k _ inf_le_left inf_le_right x i p -
    regionDiscrepancy V hV T j k _ inf_le_left inf_le_right y i p ∈ _
  rw [regionDiscrepancy_apply, regionDiscrepancy_apply]
  exact overlap_pow_at_point (I := I) V hV T j k (m + 2)
    (Discrepancy (fixedSectionStalkCover I Z V hV T) x j k i -
      Discrepancy (fixedSectionStalkCover I Z V hV T) y j k i) (hxy j k i)
    ⟨p.val, p.val.property, p.property.1, p.property.2⟩

public theorem CoherentGradedPrincipal.differential
    {hT : CenterTransitionLaw V T} {S : SectionSheaf.{u, w} ↥Z} {m : ℕ}
    (M : CoherentGradedPrincipal (I := I) V hV T hT S (m + 1))
    (a : LocalSystem (fixedSectionStalkCover I Z V hV T))
    (ha : Agree (fixedSectionStalkCover I Z V hV T) (m + 1) a 0) :
    IsCechPrimitive S (fun j => centerOpen Z (V j) (hV j))
      (M.discrepancyPart V hV T a (discrepancy_mem_pow _ (m + 1) a ha))
      (M.localPart V hV T a ha) := by
  intro j k A hj hk
  rw [M.localPart_restrict V hV T a ha k A hk,
    M.localPart_restrict V hV T a ha j A hj,
    M.discrepancyPart_restrict V hV T a _ j k A hj hk]
  let aj := coherentChartSection V hV j A hj (m + 1) (a j)
    (fun i => by simpa only [Pi.zero_apply, sub_zero, fixedSectionStalkCover] using ha j i)
  let ak := coherentChartSection V hV k A hk (m + 1) (a k)
    (fun i => by simpa only [Pi.zero_apply, sub_zero, fixedSectionStalkCover] using ha k i)
  change M.principal k A hk ak - M.principal j A hj aj =
    M.principal j A hj (transportCoherentOrder V hV T hT j k A hj hk (m+1) ak - aj)
  rw [map_sub, M.frame]

/-- The actual principal realization and its Čech differential are derived
from the universal associated-graded identities. -/
@[expose] public def CoherentGradedPrincipal.toPrincipalRealization
    {hT : CenterTransitionLaw V T} {S : SectionSheaf.{u, w} ↥Z} {m : ℕ}
    (M : CoherentGradedPrincipal (I := I) V hV T hT S (m + 1)) :
    PrincipalRealization S (fun j => centerOpen Z (V j) (hV j))
      (fixedSectionStalkCover I Z V hV T) m where
  localPart := M.localPart V hV T
  discrepancyPart := M.discrepancyPart V hV T
  discrepancy_congr := M.discrepancyPart_congr V hV T
  differential := M.differential V hV T

public theorem CoherentGradedPrincipal.faithful
    {hT : CenterTransitionLaw V T} {S : SectionSheaf.{u, w} ↥Z} {m : ℕ}
    (M : CoherentGradedPrincipal (I := I) V hV T hT S (m + 1))
    (s : LocalSystem (fixedSectionStalkCover I Z V hV T))
    (hgen : ∀ j k (p : StalkOverlapPoints Z V j k),
      Ideal.span (Set.range (fun i => sectionPointRestriction I (V j) (p : X)
        p.property.2.1 (s j i))) = centerStalkIdeal I Z (p : X)) :
    FaithfulPrincipalParts S (fun j => centerOpen Z (V j) (hV j))
      (fixedSectionStalkCover I Z V hV T) m (M.toPrincipalRealization V hV T) := by
  intro x y hx hy hxy j k i
  apply (fixedSectionStalkCover_power_iff I Z V hV T s j k (hgen j k) (m+2) _).mpr
  intro p
  have he := congrFun (congrFun hxy j) k
  have horder := (M.eq_iff_mod_next V hV T j _ inf_le_left _ _).mp he
  let p' : ↥(centerOpen Z (V j) (hV j) ⊓ centerOpen Z (V k) (hV k)) :=
    ⟨⟨p.val, p.property.1⟩, p.property.2⟩
  have hi := horder i p'
  change regionDiscrepancy V hV T j k _ inf_le_left inf_le_right x i p' -
    regionDiscrepancy V hV T j k _ inf_le_left inf_le_right y i p' ∈ _ at hi
  rw [regionDiscrepancy_apply, regionDiscrepancy_apply] at hi
  exact hi


public theorem transportRegionVector_apply (j k : J) (A : Opens ↥Z)
    (hj : A ≤ centerOpen Z (V j) (hV j)) (hk : A ≤ centerOpen Z (V k) (hV k))
    (f : RegionVector (I := I) (Z := Z) (ι := ι) A) (i : ι) (p : A) :
    transportRegionVector V hV T j k A hj hk f i p =
      ((T j k ⟨p.val, p.val.property, hj p.property, hk p.property⟩).map
        (holomorphicConstant I ({(p.val : X)} : Set X))).mulVec (fun l => f l p) i := by
  simp [transportRegionVector, regionTransition, Matrix.mulVec_apply_eq_sum]

public theorem transportRegionVector_sub (j k : J) (A : Opens ↥Z)
    (hj : A ≤ centerOpen Z (V j) (hV j)) (hk : A ≤ centerOpen Z (V k) (hV k))
    (f g : RegionVector (I := I) (Z := Z) (ι := ι) A) :
    transportRegionVector V hV T j k A hj hk (f - g) =
      transportRegionVector V hV T j k A hj hk f - transportRegionVector V hV T j k A hj hk g := by
  funext i p
  simp [transportRegionVector, mul_sub, Finset.sum_sub_distrib]

public theorem transportRegionVector_comp (hT : CenterTransitionLaw V T)
    (j k l : J) (A : Opens ↥Z)
    (hj : A ≤ centerOpen Z (V j) (hV j)) (hk : A ≤ centerOpen Z (V k) (hV k))
    (hl : A ≤ centerOpen Z (V l) (hV l))
    (f : RegionVector (I := I) (Z := Z) (ι := ι) A) :
    transportRegionVector V hV T j k A hj hk (transportRegionVector V hV T k l A hk hl f) =
      transportRegionVector V hV T j l A hj hl f := by
  funext i p
  simp only [transportRegionVector_apply]
  have hmatrix := congrArg
    (fun M : Matrix ι ι ℂ => M.map (holomorphicConstant I ({(p.val : X)} : Set X)))
    (hT.cocycle j k l p.val (hj p.property) (hk p.property) (hl p.property))
  rw [Matrix.map_mul] at hmatrix
  simpa only [Matrix.mulVec_mulVec] using
    congrArg (fun M => M.mulVec (fun t => f t p) i) hmatrix

public theorem regionDiscrepancy_cocycle (hT : CenterTransitionLaw V T)
    (j k l : J) (A : Opens ↥Z)
    (hj : A ≤ centerOpen Z (V j) (hV j)) (hk : A ≤ centerOpen Z (V k) (hV k))
    (hl : A ≤ centerOpen Z (V l) (hV l))
    (x : LocalSystem (fixedSectionStalkCover I Z V hV T)) :
    regionDiscrepancy V hV T j k A hj hk x +
      transportRegionVector V hV T j k A hj hk (regionDiscrepancy V hV T k l A hk hl x) =
        regionDiscrepancy V hV T j l A hj hl x := by
  simp only [regionDiscrepancy, transportRegionVector_sub,
    transportRegionVector_comp V hV T hT]
  abel

/-- The ordinary whole Čech cocycle law is a consequence of matrix
transition cocycles and the linear associated-graded map. -/
public theorem CoherentGradedPrincipal.cocycle
    {hT : CenterTransitionLaw V T} {S : SectionSheaf.{u, w} ↥Z} {m : ℕ}
    (M : CoherentGradedPrincipal (I := I) V hV T hT S (m + 1))
    (x : LocalSystem (fixedSectionStalkCover I Z V hV T))
    (hx : HasType (fixedSectionStalkCover I Z V hV T) m x) :
    IsCechCocycle S (fun j => centerOpen Z (V j) (hV j))
      (M.discrepancyPart V hV T x hx) := by
  intro j k l A hj hk hl
  rw [M.discrepancyPart_restrict V hV T x hx j k A hj hk,
    M.discrepancyPart_restrict V hV T x hx k l A hk hl,
    M.discrepancyPart_restrict V hV T x hx j l A hj hl]
  let djk := coherentDiscrepancy V hV T hT j k A hj hk m x hx
  let dkl := coherentDiscrepancy V hV T hT k l A hk hl m x hx
  let djl := coherentDiscrepancy V hV T hT j l A hj hl m x hx
  have he : djk + transportCoherentOrder V hV T hT j k A hj hk (m+1) dkl = djl := by
    apply Subtype.ext
    exact regionDiscrepancy_cocycle V hV T hT j k l A hj hk hl x
  change M.principal j A hj djk + M.principal k A hk dkl = M.principal j A hj djl
  rw [← M.frame j k A hj hk dkl, ← map_add, he]

/-- Cartan's theorem B is used only through this standard ideal-sheaf
section comparison on the chosen fixed Stein chart.  It does not mention
any system improvement, obstruction, primitive, or norm. -/
@[expose] public def SteinSectionPowerReflection : Prop :=
  ∀ j q (f : HolomorphicAlong I (V j)),
    (∀ p : ↥(centerOpen Z (V j) (hV j)),
      sectionPointRestriction I (V j) (p.val : X) p.property f ∈
        centerStalkIdeal I Z (p.val : X) ^ q) →
    f ∈ sectionCenterIdeal I Z (V j) ^ q

public theorem CoherentGradedPrincipal.localPart_congr
    {hT : CenterTransitionLaw V T} {S : SectionSheaf.{u, w} ↥Z} {q : ℕ}
    (M : CoherentGradedPrincipal (I := I) V hV T hT S q)
    (a b : LocalSystem (fixedSectionStalkCover I Z V hV T))
    (ha : Agree (fixedSectionStalkCover I Z V hV T) q a 0)
    (hb : Agree (fixedSectionStalkCover I Z V hV T) q b 0)
    (hab : Agree (fixedSectionStalkCover I Z V hV T) (q+1) a b) :
    M.localPart V hV T a ha = M.localPart V hV T b hb := by
  funext j
  apply (M.eq_iff_mod_next V hV T j _ le_rfl _ _).mpr
  intro i p
  have hpow := chartRegionVector_order V hV j _ le_rfl (q+1)
    (fun i => a j i - b j i) (fun i => hab j i) i p
  simpa only [chartRegionVector, map_sub, Pi.sub_apply, coherentChartSection] using hpow

public theorem CoherentGradedPrincipal.localPart_faithful
    {hT : CenterTransitionLaw V T} {S : SectionSheaf.{u, w} ↥Z} {q : ℕ}
    (M : CoherentGradedPrincipal (I := I) V hV T hT S q)
    (hStein : SteinSectionPowerReflection (I := I) (Z := Z) V hV)
    (a b : LocalSystem (fixedSectionStalkCover I Z V hV T))
    (ha : Agree (fixedSectionStalkCover I Z V hV T) q a 0)
    (hb : Agree (fixedSectionStalkCover I Z V hV T) q b 0)
    (hab : M.localPart V hV T a ha = M.localPart V hV T b hb) :
    Agree (fixedSectionStalkCover I Z V hV T) (q+1) a b := by
  intro j i
  apply hStein j (q+1) (a j i - b j i)
  intro p
  have horder := (M.eq_iff_mod_next V hV T j _ le_rfl _ _).mp (congrFun hab j)
  simpa only [map_sub, coherentChartSection, chartRegionVector, Pi.sub_apply] using horder i p

public theorem CoherentGradedPrincipal.localPart_gluing
    {hT : CenterTransitionLaw V T} {S : SectionSheaf.{u, w} ↥Z} {q : ℕ}
    (M : CoherentGradedPrincipal (I := I) V hV T hT S q)
    (a : LocalSystem (fixedSectionStalkCover I Z V hV T))
    (ha : Agree (fixedSectionStalkCover I Z V hV T) q a 0)
    (ht : HasType (fixedSectionStalkCover I Z V hV T) q a) :
    ∀ j k, S.restrict inf_le_left (M.localPart V hV T a ha j) =
      S.restrict inf_le_right (M.localPart V hV T a ha k) := by
  intro j k
  let A := centerOpen Z (V j) (hV j) ⊓ centerOpen Z (V k) (hV k)
  let aj := coherentChartSection V hV j A inf_le_left q (a j)
    (fun i => by simpa only [Pi.zero_apply, sub_zero, fixedSectionStalkCover] using ha j i)
  let ak := coherentChartSection V hV k A inf_le_right q (a k)
    (fun i => by simpa only [Pi.zero_apply, sub_zero, fixedSectionStalkCover] using ha k i)
  rw [M.localPart_restrict V hV T a ha j A inf_le_left,
    M.localPart_restrict V hV T a ha k A inf_le_right]
  change M.principal j A inf_le_left aj = M.principal k A inf_le_right ak
  rw [← M.frame j k A inf_le_left inf_le_right ak]
  apply (M.eq_iff_mod_next V hV T j A inf_le_left _ _).mpr
  intro i p
  have hp := regionDiscrepancy_order V hV T j k A inf_le_left inf_le_right q a ht i p
  change chartRegionVector V hV j A inf_le_left (a j) i p -
    transportRegionVector V hV T j k A inf_le_left inf_le_right
      (chartRegionVector V hV k A inf_le_right (a k)) i p ∈ _
  simpa only [regionDiscrepancy, Pi.sub_apply, neg_sub] using
    (centerStalkIdeal I Z (p.val : X) ^ (q+1)).neg_mem hp

@[expose] public def CoherentGradedPrincipal.toLciLeadingModel
    {hT : CenterTransitionLaw V T} {S : SectionSheaf.{u, w} ↥Z} {q : ℕ}
    (M : CoherentGradedPrincipal (I := I) V hV T hT S q)
    (hStein : SteinSectionPowerReflection (I := I) (Z := Z) V hV) :
    LciLeadingModel S (fun j => centerOpen Z (V j) (hV j))
      (fixedSectionStalkCover I Z V hV T) q where
  localPart := M.localPart V hV T
  injective_mod_next := M.localPart_faithful V hV T hStein
  gluing := M.localPart_gluing V hV T

end

end Ueda

end Component_FixedSectionLciModel

/- Component: FixedSectionLciRefinement.lean -/
section Component_FixedSectionLciRefinement

/-!
# Restriction naturality of the concrete associated-graded model

The refined principal map is the SAME original sheaf map restricted to
smaller opens.  There is no new compatibility or obstruction hypothesis
for the current inverse system.  The independent higher-type system may
therefore live on another sufficiently small covering.
-/

open scoped Topology Manifold ContDiff BigOperators
open Set TopologicalSpace

namespace Ueda

universe u v w

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

variable {X : Type u} [TopologicalSpace X]
  {E H : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace H] {I : ModelWithCorners ℂ E H} [ChartedSpace H X]
  {Z : Set X} {J K ι : Type u} [Fintype ι]
  (V : J → Set X) (W : K → Set X)
  (hV : ∀ j, IsOpen (V j)) (hW : ∀ a, IsOpen (W a))
  (ρ : K → J) (hWV : ∀ a, W a ⊆ V (ρ a))
  (T : ∀ j k, StalkOverlapPoints Z V j k → Matrix ι ι ℂ)

include hWV in
public theorem centerOpen_refinement (a : K) :
    centerOpen Z (W a) (hW a) ≤ centerOpen Z (V (ρ a)) (hV (ρ a)) :=
  fun _ hp => hWV a hp

public theorem CenterTransitionLaw.refine (hT : CenterTransitionLaw V T) :
    CenterTransitionLaw W (refinedSectionStalkTransition Z V W ρ hWV T) := by
  constructor
  · intro a b p
    obtain ⟨B, hB, hpB, hc⟩ := hT.locally_constant (ρ a) (ρ b)
      (refinedStalkPoint Z V W ρ hWV a b p)
    exact ⟨B, hB, hpB, fun q hqB => hc (refinedStalkPoint Z V W ρ hWV a b q) hqB⟩
  · intro a b c p ha hb hc
    exact hT.cocycle (ρ a) (ρ b) (ρ c) p (hWV a ha) (hWV b hb) (hWV c hc)

@[expose] public def CoherentGradedPrincipal.refine
    {hT : CenterTransitionLaw V T} {S : SectionSheaf.{u, w} ↥Z} {q : ℕ}
    (M : CoherentGradedPrincipal (I := I) V hV T hT S q) :
    CoherentGradedPrincipal (I := I) W hW (refinedSectionStalkTransition Z V W ρ hWV T)
      (CenterTransitionLaw.refine V W ρ hWV T hT) S q where
  principal a A ha := M.principal (ρ a) A
    (ha.trans (centerOpen_refinement V W hV hW ρ hWV a))
  kernel a A ha f := M.kernel (ρ a) A _ f
  restrict a A B ha hBA f := M.restrict (ρ a) A B _ hBA f
  frame a b A ha hb f := by
    have he := M.frame (ρ a) (ρ b) A
      (ha.trans (centerOpen_refinement V W hV hW ρ hWV a))
      (hb.trans (centerOpen_refinement V W hV hW ρ hWV b)) f
    convert he using 1
    apply congrArg
    apply Subtype.ext
    funext i p
    change transportRegionVector W hW (refinedSectionStalkTransition Z V W ρ hWV T)
      a b A ha hb f.val i p = transportRegionVector V hV T (ρ a) (ρ b) A _ _ f.val i p
    rw [transportRegionVector_apply, transportRegionVector_apply]
    rfl

public theorem refined_regionDiscrepancy
    (a b : K) (A : Opens ↥Z)
    (ha : A ≤ centerOpen Z (W a) (hW a)) (hb : A ≤ centerOpen Z (W b) (hW b))
    (x : LocalSystem (fixedSectionStalkCover I Z V hV T)) :
    regionDiscrepancy W hW (refinedSectionStalkTransition Z V W ρ hWV T) a b A ha hb
      ((fixedSectionStalkPullback I Z V W hV hW ρ hWV T).system x) =
    regionDiscrepancy V hV T (ρ a) (ρ b) A
      (ha.trans (centerOpen_refinement V W hV hW ρ hWV a))
      (hb.trans (centerOpen_refinement V W hV hW ρ hWV b)) x := by
  funext i p
  simp only [regionDiscrepancy, transportRegionVector, Pi.sub_apply,
    Finset.sum_apply, Pi.mul_apply, regionTransition, chartRegionVector]
  change (∑ l, holomorphicConstant I ({(p.val : X)} : Set X)
      (T (ρ a) (ρ b) ⟨p.val, p.val.property, hWV a (ha p.property), hWV b (hb p.property)⟩ i l) *
        sectionPointRestriction I (W b) (p.val : X) (hb p.property)
          (holomorphicRestriction I (hWV b) (x (ρ b) l))) -
      sectionPointRestriction I (W a) (p.val : X) (ha p.property)
        (holomorphicRestriction I (hWV a) (x (ρ a) i)) = _
  simp only [sectionPointRestriction, holomorphicRestriction_trans]

/-- The actual fixed-section pullback commutes with the constructed
principal discrepancy.  This is the naturality required by descent from
an arbitrary refinement witness. -/
public theorem CoherentGradedPrincipal.refined_principal_naturality
    {hT : CenterTransitionLaw V T} {S : SectionSheaf.{u, w} ↥Z} {m : ℕ}
    (M : CoherentGradedPrincipal (I := I) V hV T hT S (m+1))
    (x : LocalSystem (fixedSectionStalkCover I Z V hV T))
    (hx : HasType (fixedSectionStalkCover I Z V hV T) m x) :
    (M.refine V W hV hW ρ hWV T).discrepancyPart W hW
      (refinedSectionStalkTransition Z V W ρ hWV T)
      ((fixedSectionStalkPullback I Z V W hV hW ρ hWV T).system x)
      ((fixedSectionStalkPullback I Z V W hV hW ρ hWV T).system_hasType m x hx) =
      refineCechOne S (fun j => centerOpen Z (V j) (hV j))
        (fun a => centerOpen Z (W a) (hW a)) ρ
        (centerOpen_refinement V W hV hW ρ hWV)
        (M.discrepancyPart V hV T x hx) := by
  funext a b
  let A := centerOpen Z (W a) (hW a) ⊓ centerOpen Z (W b) (hW b)
  let ha : A ≤ centerOpen Z (V (ρ a)) (hV (ρ a)) :=
    inf_le_left.trans (centerOpen_refinement V W hV hW ρ hWV a)
  let hb : A ≤ centerOpen Z (V (ρ b)) (hV (ρ b)) :=
    inf_le_right.trans (centerOpen_refinement V W hV hW ρ hWV b)
  change _ = S.restrict (le_inf ha hb) (M.discrepancyPart V hV T x hx (ρ a) (ρ b))
  rw [M.discrepancyPart_restrict V hV T x hx (ρ a) (ρ b) A ha hb]
  change M.principal (ρ a) A ha _ = M.principal (ρ a) A ha _
  apply congrArg
  apply Subtype.ext
  exact refined_regionDiscrepancy V W hV hW ρ hWV T a b A inf_le_left inf_le_right x

end

end Ueda

end Component_FixedSectionLciRefinement

/- Component: FischerUnitary.lean -/
section Component_FischerUnitary

/-!
# Exact unitary invariance of the modified Fischer norm

Unitary changes of input and output coordinates preserve the Hilbert tensor
norm.  The statements below concern actual multivariate polynomial coordinate
changes and the precise weight `alpha! / q!` used in the manuscript.
-/

namespace Ueda

open scoped BigOperators Matrix

noncomputable section

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

public theorem unitary_mulVec_energy (U : Matrix.unitaryGroup ι ℂ) (a : ι → ℂ) :
    (∑ i, ‖(U.val *ᵥ a) i‖ ^ 2) = ∑ i, ‖a i‖ ^ 2 := by
  have hU : U.val.conjTranspose * U.val = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.UnitaryGroup.star_mul_self U
  have he : star (U.val *ᵥ a) ⬝ᵥ (U.val *ᵥ a) = star a ⬝ᵥ a := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      hU, Matrix.vecMul_one]
  have hi : inner ℂ (WithLp.toLp 2 (U.val *ᵥ a)) (WithLp.toLp 2 (U.val *ᵥ a)) =
      inner ℂ (WithLp.toLp 2 a) (WithLp.toLp 2 a) := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using he
  have hn := congrArg (RCLike.re : ℂ → ℝ) hi
  simpa only [← norm_sq_eq_re_inner, EuclideanSpace.norm_sq_eq] using hn

@[expose] public def wordMatrix (q : ℕ) (U : Matrix ι ι ℂ) :
    Matrix (Fin q → ι) (Fin q → ι) ℂ :=
  fun v w => ∏ k, U (v k) (w k)

set_option backward.isDefEq.respectTransparency false in
public theorem wordMatrix_unitary (q : ℕ) (U : Matrix.unitaryGroup ι ℂ) :
    wordMatrix q U.val ∈ Matrix.unitaryGroup (Fin q → ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext v w
  have hU (i j : ι) : (∑ k, star (U k i) * U k j) = if i = j then 1 else 0 := by
    have h := congrArg (fun M : Matrix ι ι ℂ => M i j)
      (Matrix.UnitaryGroup.star_mul_self U)
    simpa only [Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.one_apply] using h
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, wordMatrix, star_prod, ← Finset.prod_mul_distrib]
  calc
    _ = ∏ k, ∑ j, star (U j (v k)) * U j (w k) :=
      (Fintype.prod_sum (fun k j => star (U j (v k)) * U j (w k))).symm
    _ = _ := by
      simp only [hU, Matrix.one_apply]
      by_cases h : v = w
      · subst w
        simp
      · have hk : ∃ k, v k ≠ w k := by
          by_contra! he
          exact h (funext he)
        obtain ⟨k, hk⟩ := hk
        rw [ite_eq_right h]
        exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)

/-- The linear coordinate polynomials of a matrix. -/
@[expose] public def matrixLinearPolynomial (U : Matrix ι ι ℂ) (i : ι) :
    MvPolynomial ι ℂ :=
  ∑ j, MvPolynomial.C (U i j) * MvPolynomial.X j

/-- Actual polynomial substitution by a linear coordinate map. -/
@[expose] public def matrixSubstitute (U : Matrix ι ι ℂ)
    (P : α → MvPolynomial ι ℂ) (o : α) : MvPolynomial ι ℂ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (matrixLinearPolynomial U) (P o)


/-- The ordered tensor of a linear substitution is its tensor-power matrix
applied to the original coefficient tensor. -/
public theorem matrixSubstitute_tensorPolynomial (q : ℕ) (U : Matrix ι ι ℂ)
    (P : α → MvPolynomial ι ℂ) (hP : VectorHomogeneous q P) (o : α) :
    matrixSubstitute U P o = tensorPolynomial q
      (fun c => (wordMatrix q U.transpose *ᵥ polynomialTensor q P o) c) := by
  have he := polynomial_composition_expansion q P hP
    (fun j i => MvPolynomial.C (U i j) * MvPolynomial.X j) o
  change matrixSubstitute U P o = _ at he
  rw [he]
  unfold tensorPolynomial orderedSubstitution
  apply Finset.sum_congr rfl
  intro c hc
  change _ = MvPolynomial.monomial (wordExponent c)
    (∑ v, (∏ k, U (v k) (c k)) * polynomialTensor q P o v)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro v hv
  simp only [wordExponent, MvPolynomial.monomial_sum_index,
    Finset.prod_mul_distrib, ← map_prod, MvPolynomial.X]
  rw [map_mul]
  ring

public theorem matrixSubstitute_homogeneous (q : ℕ) (U : Matrix ι ι ℂ)
    (P : α → MvPolynomial ι ℂ) (hP : VectorHomogeneous q P) :
    VectorHomogeneous q (matrixSubstitute U P) := by
  have he := funext (matrixSubstitute_tensorPolynomial q U P hP)
  rw [he]
  exact vectorHomogeneous_tensorPolynomial q _

public theorem fischerNorm_matrixSubstitute_le [Fintype α] (q : ℕ)
    (U : Matrix.unitaryGroup ι ℂ) (P : α → MvPolynomial ι ℂ)
    (hP : VectorHomogeneous q P) :
    fischerNorm q (matrixSubstitute U.val P) ≤ fischerNorm q P := by
  have he := funext (matrixSubstitute_tensorPolynomial q U.val P hP)
  rw [he]
  apply (tensorPolynomial_norm_le q _).trans
  have hu := wordMatrix_unitary q (Matrix.UnitaryGroup.transpose U)
  have henergy : (∑ o, ∑ v,
      ‖(wordMatrix q U.val.transpose *ᵥ polynomialTensor q P o) v‖ ^ 2) =
      fischerEnergy q P := by
    calc
      _ = ∑ o, ∑ v, ‖polynomialTensor q P o v‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro o ho
        exact unitary_mulVec_energy ⟨wordMatrix q U.val.transpose, hu⟩ _
      _ = _ := polynomialTensor_energy q P
  exact le_of_eq (congrArg Real.sqrt henergy)


public theorem matrixLinearPolynomial_comp (U V : Matrix ι ι ℂ) (i : ι) :
    MvPolynomial.eval₂Hom MvPolynomial.C (matrixLinearPolynomial V)
      (matrixLinearPolynomial U i) = matrixLinearPolynomial (U * V) i := by
  simp only [matrixLinearPolynomial, map_sum, map_mul,
    MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
  simp only [Matrix.mul_apply, map_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [map_mul, mul_assoc]

public theorem matrixSubstitute_comp (U V : Matrix ι ι ℂ)
    (P : α → MvPolynomial ι ℂ) (o : α) :
    matrixSubstitute V (matrixSubstitute U P) o = matrixSubstitute (U * V) P o := by
  unfold matrixSubstitute
  rw [MvPolynomial.map_eval₂Hom]
  have hc : (MvPolynomial.eval₂Hom MvPolynomial.C (matrixLinearPolynomial V)).comp
      MvPolynomial.C = (MvPolynomial.C : ℂ →+* MvPolynomial ι ℂ) := by
    ext z
    simp
  rw [hc, funext (matrixLinearPolynomial_comp U V)]

public theorem matrixSubstitute_one (P : α → MvPolynomial ι ℂ) (o : α) :
    matrixSubstitute (1 : Matrix ι ι ℂ) P o = P o := by
  have he (i : ι) : matrixLinearPolynomial (1 : Matrix ι ι ℂ) i = MvPolynomial.X i := by
    simp [matrixLinearPolynomial, Matrix.one_apply]
  unfold matrixSubstitute
  rw [funext he]
  exact MvPolynomial.eval₂_eta _

/-- Exact Fischer norm invariance under an arbitrary unitary change of input
coordinates.  The proof uses the actual polynomial substitution and its inverse. -/
public theorem fischerNorm_unitary_input [Fintype α] (q : ℕ)
    (U : Matrix.unitaryGroup ι ℂ) (P : α → MvPolynomial ι ℂ)
    (hP : VectorHomogeneous q P) :
    fischerNorm q (matrixSubstitute U.val P) = fischerNorm q P := by
  apply le_antisymm (fischerNorm_matrixSubstitute_le q U P hP)
  have h := fischerNorm_matrixSubstitute_le q U⁻¹ (matrixSubstitute U.val P)
    (matrixSubstitute_homogeneous q U.val P hP)
  have hu : U.val * (U⁻¹).val = 1 := by
    simpa using congrArg (fun W : Matrix.unitaryGroup ι ℂ => W.val) (mul_inv_cancel U)
  have he : matrixSubstitute (U⁻¹).val (matrixSubstitute U.val P) = P := by
    funext o
    rw [matrixSubstitute_comp, hu, matrixSubstitute_one]
  rw [he] at h
  exact h

/-- Actual linear transformation of the vector-valued polynomial output. -/
@[expose] public def matrixOutput [Fintype α] (V : Matrix α α ℂ)
    (P : α → MvPolynomial ι ℂ) (o : α) : MvPolynomial ι ℂ :=
  ∑ j, MvPolynomial.C (V o j) * P j

public theorem polynomialTensor_matrixOutput [Fintype α] (q : ℕ)
    (V : Matrix α α ℂ) (P : α → MvPolynomial ι ℂ) (o : α) (v : Fin q → ι) :
    polynomialTensor q (matrixOutput V P) o v =
      ∑ j, V o j * polynomialTensor q P j v := by
  simp only [polynomialTensor, matrixOutput, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_C_mul, Finset.sum_div, mul_div_assoc]

/-- Unitary output coordinate changes preserve each homogeneous Fischer norm,
even when the polynomial contains more than one degree. -/
public theorem fischerNorm_unitary_output [Fintype α] [DecidableEq α] (q : ℕ)
    (V : Matrix.unitaryGroup α ℂ) (P : α → MvPolynomial ι ℂ) :
    fischerNorm q (matrixOutput V.val P) = fischerNorm q P := by
  unfold fischerNorm
  congr 1
  rw [← polynomialTensor_energy, ← polynomialTensor_energy]
  simp only [polynomialTensor_matrixOutput]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  exact unitary_mulVec_energy V (fun j => polynomialTensor q P j v)

/-- Simultaneous unitary input/output coordinate invariance, with no factor
depending on either dimension or homogeneous degree. -/
public theorem fischerNorm_unitary_coordinates [Fintype α] [DecidableEq α]
    (q : ℕ) (U : Matrix.unitaryGroup ι ℂ) (V : Matrix.unitaryGroup α ℂ)
    (P : α → MvPolynomial ι ℂ) (hP : VectorHomogeneous q P) :
    fischerNorm q (matrixOutput V.val (matrixSubstitute U.val P)) = fischerNorm q P := by
  rw [fischerNorm_unitary_output, fischerNorm_unitary_input q U P hP]

end

end Ueda

end Component_FischerUnitary

/- Component: InverseTaylorTransport.lean -/
section Component_InverseTaylorTransport

/-!
# Finite Taylor coordinates transported through the actual inverse prefix

Only the original transverse Taylor map is required as geometric input.
For a nonlinear complex polynomial prefix `H`, substitution by `X + H`
induces an endomorphism of the genuine truncated polynomial ring.  Composing
the original Taylor map with it gives the Taylor map in the current inverse
coordinates.  The coordinate identity follows from nilpotent polynomial
inverse uniqueness, even when the actual inverse equation is only known
modulo the discarded ideal power.

This construction does not use an additional coordinate chart, an analytic
inverse, a normal retraction, or a separate Taylor-existence assumption for
each current inverse prefix.
-/

namespace Ueda

open Theorem38
open scoped BigOperators

noncomputable section

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The previously proved order estimate also permits complex coefficients
mapped into an arbitrary ambient coefficient ring. -/
public theorem complexPolynomial_eval₂_sub_mem_order
    (c : ℂ →+* R) (I : Ideal R) (P : MvPolynomial ι ℂ) (d : ℕ)
    (hP : ∀ a ∈ P.support, d ≤ a.degree)
    (x y : ι → R) (hx : ∀ i, x i ∈ I) (hy : ∀ i, y i ∈ I)
    (k : ℕ) (hk : 1 ≤ k) (hxy : ∀ i, x i - y i ∈ I ^ k) :
    MvPolynomial.eval₂Hom c x P - MvPolynomial.eval₂Hom c y P ∈
      I ^ (k + d - 1) := by
  have hmap : ∀ a ∈ (MvPolynomial.map c P).support,
      d ≤ a.sum (fun _ n => n) := by
    intro a ha
    exact hP a (MvPolynomial.support_map_subset c P ha)
  simpa only [MvPolynomial.eval_map, MvPolynomial.coe_eval₂Hom] using
    mvPolynomial_eval_sub_mem_order I (MvPolynomial.map c P) d hmap
      x y hx hy k hk hxy

/-- The polynomial substitution preserves the variable ideal if its
coordinates have zero constant term. -/
public theorem polynomialSubstitution_mem_idealOfVars
    (B : ι → MvPolynomial ι ℂ)
    (hB : ∀ i, B i ∈ MvPolynomial.idealOfVars ι ℂ)
    (P : MvPolynomial ι ℂ) (hP : P ∈ MvPolynomial.idealOfVars ι ℂ) :
    MvPolynomial.eval₂Hom MvPolynomial.C B P ∈
      MvPolynomial.idealOfVars ι ℂ := by
  have hle : MvPolynomial.idealOfVars ι ℂ ≤
      Ideal.comap (MvPolynomial.eval₂Hom MvPolynomial.C B)
        (MvPolynomial.idealOfVars ι ℂ) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change MvPolynomial.eval₂Hom MvPolynomial.C B (MvPolynomial.X i) ∈
      MvPolynomial.idealOfVars ι ℂ
    simpa only [MvPolynomial.eval₂Hom_X'] using hB i
  exact hle hP

/-- Actual substitution on the quotient retaining total degrees through N. -/
@[expose] public def polynomialJetSubstitution
    (B : ι → MvPolynomial ι ℂ)
    (hB : ∀ i, B i ∈ MvPolynomial.idealOfVars ι ℂ) (N : ℕ) :
    PolynomialJet ι N →+* PolynomialJet ι N :=
  idealQuotientMap (MvPolynomial.eval₂Hom MvPolynomial.C B)
    (MvPolynomial.idealOfVars ι ℂ) (MvPolynomial.idealOfVars ι ℂ)
    (polynomialSubstitution_mem_idealOfVars B hB) N

@[simp] public theorem polynomialJetSubstitution_mk
    (B : ι → MvPolynomial ι ℂ)
    (hB : ∀ i, B i ∈ MvPolynomial.idealOfVars ι ℂ) (N : ℕ)
    (P : MvPolynomial ι ℂ) :
    polynomialJetSubstitution B hB N (polynomialJetMk N P) =
      polynomialJetMk N (MvPolynomial.eval₂Hom MvPolynomial.C B P) := by
  rfl

public theorem polynomialJetSubstitution_mem
    (B : ι → MvPolynomial ι ℂ)
    (hB : ∀ i, B i ∈ MvPolynomial.idealOfVars ι ℂ) (N : ℕ)
    (z : PolynomialJet ι N) (hz : z ∈ polynomialJetIdeal N) :
    polynomialJetSubstitution B hB N z ∈ polynomialJetIdeal N :=
  idealQuotientMap_mem (MvPolynomial.eval₂Hom MvPolynomial.C B)
    (MvPolynomial.idealOfVars ι ℂ) (MvPolynomial.idealOfVars ι ℂ)
    (polynomialSubstitution_mem_idealOfVars B hB) N z hz

public theorem polynomialJetSubstitution_scalar
    (B : ι → MvPolynomial ι ℂ)
    (hB : ∀ i, B i ∈ MvPolynomial.idealOfVars ι ℂ) (N : ℕ) :
    (polynomialJetSubstitution B hB N).comp
      ((polynomialJetMk (ι := ι) N).comp MvPolynomial.C) =
      (polynomialJetMk N).comp MvPolynomial.C := by
  ext z
  simp only [RingHom.comp_apply, polynomialJetSubstitution_mk, MvPolynomial.eval₂Hom_C]

public theorem polynomialJet_eval (N : ℕ) (P : MvPolynomial ι ℂ) :
    MvPolynomial.eval₂Hom ((polynomialJetMk N).comp MvPolynomial.C)
      (fun i => polynomialJetMk N (MvPolynomial.X i)) P = polynomialJetMk N P := by
  have h := (MvPolynomial.map_eval₂Hom MvPolynomial.C MvPolynomial.X
    (polynomialJetMk (ι := ι) N) P).symm
  simpa only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eta] using h

public theorem polynomialJet_X_mem (N : ℕ) (i : ι) :
    polynomialJetMk N (MvPolynomial.X i) ∈ polynomialJetIdeal (ι := ι) N := by
  exact Ideal.mem_map_of_mem (polynomialJetMk N)
    (Ideal.subset_span (Set.mem_range_self i))

/-- A nonlinear polynomial prefix has its coordinates in the square of
the variable ideal. -/
public theorem nonlinearPolynomial_mem_square
    (H : ι → MvPolynomial ι ℂ)
    (hH : ∀ i a, a ∈ (H i).support → 2 ≤ a.degree) (i : ι) :
    H i ∈ MvPolynomial.idealOfVars ι ℂ ^ 2 :=
  (MvPolynomial.mem_pow_idealOfVars_iff 2 (H i)).mpr (hH i)

/-- A literal finite sum of homogeneous corrections of degrees at least
two satisfies the nonlinear hypothesis used in the coordinate transport. -/
public theorem homogeneous_prefix_nonlinear
    {κ : Type*} [Fintype κ] (d : κ → ℕ) (hd : ∀ k, 2 ≤ d k)
    (H : κ → ι → MvPolynomial ι ℂ)
    (hH : ∀ k, VectorHomogeneous (d k) (H k)) :
    ∀ i a, a ∈ (∑ k, H k i).support → 2 ≤ a.degree := by
  intro i a ha
  have hn := MvPolynomial.mem_support_iff.mp ha
  simp only [MvPolynomial.coeff_sum] at hn
  obtain ⟨k, _hk, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [hH k i a hne]
  exact hd k

public theorem nonlinearPolynomial_add_X_mem
    (H : ι → MvPolynomial ι ℂ)
    (hH : ∀ i a, a ∈ (H i).support → 2 ≤ a.degree) (i : ι) :
    MvPolynomial.X i + H i ∈ MvPolynomial.idealOfVars ι ℂ := by
  exact (MvPolynomial.idealOfVars ι ℂ).add_mem
    (Ideal.subset_span (Set.mem_range_self i))
    (Ideal.pow_le_self (by decide : (2 : ℕ) ≠ 0) (nonlinearPolynomial_mem_square H hH i))

/-- The original Taylor map followed by the literal prefix substitution. -/
@[expose] public def inverseTaylorMap
    {c : ℂ →+* R} {I : Ideal R} {s : ι → R} {N : ℕ}
    (τ : FiniteNormalTaylor c I s N) (H : ι → MvPolynomial ι ℂ)
    (hH : ∀ i a, a ∈ (H i).support → 2 ≤ a.degree) :
    R →+* PolynomialJet ι N :=
  (polynomialJetSubstitution (fun i => MvPolynomial.X i + H i)
    (nonlinearPolynomial_add_X_mem H hH) N).comp τ.toRingHom

public theorem inverseTaylorMap_scalar
    {c : ℂ →+* R} {I : Ideal R} {s : ι → R} {N : ℕ}
    (τ : FiniteNormalTaylor c I s N) (H : ι → MvPolynomial ι ℂ)
    (hH : ∀ i a, a ∈ (H i).support → 2 ≤ a.degree) :
    (inverseTaylorMap τ H hH).comp c =
      (polynomialJetMk (ι := ι) N).comp MvPolynomial.C := by
  rw [inverseTaylorMap, RingHom.comp_assoc, τ.scalar]
  exact polynomialJetSubstitution_scalar _ _ N

public theorem inverseTaylorMap_mem
    {c : ℂ →+* R} {I : Ideal R} {s : ι → R} {N : ℕ}
    (τ : FiniteNormalTaylor c I s N) (H : ι → MvPolynomial ι ℂ)
    (hH : ∀ i a, a ∈ (H i).support → 2 ≤ a.degree)
    (z : R) (hz : z ∈ I) :
    inverseTaylorMap τ H hH z ∈ polynomialJetIdeal N :=
  polynomialJetSubstitution_mem (fun i => MvPolynomial.X i + H i)
    (nonlinearPolynomial_add_X_mem H hH) N _ (τ.ideal_mem z hz)

public theorem inverseTaylorMap_original_coordinate
    {c : ℂ →+* R} {I : Ideal R} {s : ι → R} {N : ℕ}
    (τ : FiniteNormalTaylor c I s N) (H : ι → MvPolynomial ι ℂ)
    (hH : ∀ i a, a ∈ (H i).support → 2 ≤ a.degree) (i : ι) :
    inverseTaylorMap τ H hH (s i) = polynomialJetMk N (MvPolynomial.X i + H i) := by
  simp only [inverseTaylorMap, RingHom.comp_apply, τ.coordinate,
    polynomialJetSubstitution_mk, MvPolynomial.eval₂Hom_X']

/-- The new map sends the actual current inverse coordinates to the formal
variables.  The discarded residual is killed by the genuine jet quotient. -/
public theorem inverseTaylorMap_coordinate
    {c : ℂ →+* R} {I : Ideal R} {s : ι → R} {N : ℕ}
    (τ : FiniteNormalTaylor c I s N) (H : ι → MvPolynomial ι ℂ)
    (hH : ∀ i a, a ∈ (H i).support → 2 ≤ a.degree)
    (x : ι → R) (hx : ∀ i, x i ∈ I)
    (heq : ∀ i, x i + MvPolynomial.eval₂Hom c x (H i) - s i ∈ I ^ (N + 1)) :
    ∀ i, inverseTaylorMap τ H hH (x i) = polynomialJetMk N (MvPolynomial.X i) := by
  let ψ := inverseTaylorMap τ H hH
  let a : ℂ →+* PolynomialJet ι N := (polynomialJetMk N).comp MvPolynomial.C
  let y : ι → PolynomialJet ι N := fun i => ψ (x i)
  let ξ : ι → PolynomialJet ι N := fun i => polynomialJetMk N (MvPolynomial.X i)
  let b : ι → PolynomialJet ι N := fun i => polynomialJetMk N (MvPolynomial.X i + H i)
  have hmap : ∀ i d, d ∈ (MvPolynomial.map a (H i)).support →
      2 ≤ d.sum (fun _ n => n) := by
    intro i d hd
    exact hH i d (MvPolynomial.support_map_subset a (H i) hd)
  have hy : ∀ i, y i ∈ polynomialJetIdeal N := fun i => inverseTaylorMap_mem τ H hH _ (hx i)
  have hξ : ∀ i, ξ i ∈ polynomialJetIdeal N := polynomialJet_X_mem N
  have hyEq (i : ι) : y i + MvPolynomial.eval y (MvPolynomial.map a (H i)) = b i := by
    have hm := map_mem_ideal_pow ψ I (polynomialJetIdeal N)
      (inverseTaylorMap_mem τ H hH) (N + 1) (heq i)
    rw [polynomialJetIdeal, jetIdeal_pow] at hm
    have hz := Ideal.mem_bot.mp hm
    rw [map_sub, map_add, MvPolynomial.map_eval₂Hom, inverseTaylorMap_scalar,
      inverseTaylorMap_original_coordinate] at hz
    exact sub_eq_zero.mp (by simpa only [MvPolynomial.eval_map, MvPolynomial.coe_eval₂Hom] using hz)
  have hξEq (i : ι) : ξ i + MvPolynomial.eval ξ (MvPolynomial.map a (H i)) = b i := by
    simp only [ξ, a, b, MvPolynomial.eval_map, ← MvPolynomial.coe_eval₂Hom,
      polynomialJet_eval, map_add]
  have horder := mvPolynomial_approximate_inverse_unique (polynomialJetIdeal N)
    (fun i => MvPolynomial.map a (H i)) hmap (N + 1) (by omega)
    y ξ b hy hξ (fun i => by rw [hyEq i, sub_self]; exact Ideal.zero_mem _)
      (fun i => by rw [hξEq i, sub_self]; exact Ideal.zero_mem _)
  intro i
  exact sub_eq_zero.mp (by simpa only [polynomialJetIdeal, jetIdeal_pow, Ideal.mem_bot] using horder i)

/-- Finite Taylor coordinates in the current inverse system, constructed
from the original fixed-coordinate Taylor map and the inverse equation. -/
@[expose] public def FiniteNormalTaylor.changeInverseCoordinates
    {c : ℂ →+* R} {I : Ideal R} {s : ι → R} {N : ℕ}
    (τ : FiniteNormalTaylor c I s N) (H : ι → MvPolynomial ι ℂ)
    (hH : ∀ i a, a ∈ (H i).support → 2 ≤ a.degree)
    (x : ι → R) (hx : ∀ i, x i ∈ I)
    (heq : ∀ i, x i + MvPolynomial.eval₂Hom c x (H i) - s i ∈ I ^ (N + 1)) :
    FiniteNormalTaylor c I x N where
  toRingHom := inverseTaylorMap τ H hH
  scalar := inverseTaylorMap_scalar τ H hH
  coordinate := inverseTaylorMap_coordinate τ H hH x hx heq
  ideal_mem := inverseTaylorMap_mem τ H hH

/-- A substitution equal to the identity through first order acts as the
identity on the last retained ideal power of the truncated polynomial ring.
This is proved for arbitrary elements of that power, not just monomials. -/
public theorem polynomialJetSubstitution_fixes_top_power
    (H : ι → MvPolynomial ι ℂ)
    (hH : ∀ i a, a ∈ (H i).support → 2 ≤ a.degree) (N : ℕ)
    (z : PolynomialJet ι N) (hz : z ∈ polynomialJetIdeal N ^ N) :
    polynomialJetSubstitution (fun i => MvPolynomial.X i + H i)
      (nonlinearPolynomial_add_X_mem H hH) N z = z := by
  simp only [polynomialJetIdeal, jetIdeal, ← Ideal.map_pow] at hz
  obtain ⟨P, hP, rfl⟩ := (Ideal.mem_map_iff_of_surjective
    (polynomialJetMk (ι := ι) N) Ideal.Quotient.mk_surjective).mp hz
  rw [polynomialJetSubstitution_mk]
  apply Ideal.Quotient.eq.mpr
  have hdeg := (MvPolynomial.mem_pow_idealOfVars_iff N P).mp hP
  have hd := complexPolynomial_eval₂_sub_mem_order MvPolynomial.C
    (MvPolynomial.idealOfVars ι ℂ) P N hdeg
    (fun i => MvPolynomial.X i + H i) MvPolynomial.X
    (nonlinearPolynomial_add_X_mem H hH)
    (fun i => Ideal.subset_span (Set.mem_range_self i))
    2 (by omega) (fun i => by
      simpa only [add_sub_cancel_left] using nonlinearPolynomial_mem_square H hH i)
  have he : 2 + N - 1 = N + 1 := by omega
  simpa only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eta, he] using hd

/-- The original and inverse-coordinate Taylor maps give the identical
top-order principal jet of every actual order-N function. -/
public theorem inverseTaylorMap_eq_on_top_power
    {c : ℂ →+* R} {I : Ideal R} {s : ι → R} {N : ℕ}
    (τ : FiniteNormalTaylor c I s N) (H : ι → MvPolynomial ι ℂ)
    (hH : ∀ i a, a ∈ (H i).support → 2 ≤ a.degree)
    (z : R) (hz : z ∈ I ^ N) :
    inverseTaylorMap τ H hH z = τ.toRingHom z := by
  exact polynomialJetSubstitution_fixes_top_power H hH N _
    (map_mem_ideal_pow τ.toRingHom I (polynomialJetIdeal N) τ.ideal_mem N hz)

/-- The degree-N principal polynomial read in the current inverse frame is
exactly the polynomial read in the original frame.  Therefore the same
Fischer norm can be used on both sides of the discrepancy calculation. -/
public theorem normalPrincipalPolynomial_changeInverseCoordinates
    {c : ℂ →+* R} {I : Ideal R} {s : ι → R} {N : ℕ}
    (τ : FiniteNormalTaylor c I s N) (H : ι → MvPolynomial ι ℂ)
    (hH : ∀ i a, a ∈ (H i).support → 2 ≤ a.degree)
    (x : ι → R) (hx : ∀ i, x i ∈ I)
    (heq : ∀ i, x i + MvPolynomial.eval₂Hom c x (H i) - s i ∈ I ^ (N + 1))
    (z : ι → R) (hz : ∀ i, z i ∈ I ^ N) :
    normalPrincipalPolynomial (τ.changeInverseCoordinates H hH x hx heq) z =
      normalPrincipalPolynomial τ z := by
  apply normalPrincipalPolynomial_unique
    (τ.changeInverseCoordinates H hH x hx heq) z hz
    (normalPrincipalPolynomial τ z) (normalPrincipalPolynomial_homogeneous τ z)
  intro i
  change polynomialJetMk N (normalPrincipalPolynomial τ z i) =
    inverseTaylorMap τ H hH (z i)
  rw [inverseTaylorMap_eq_on_top_power τ H hH _ (hz i)]
  exact normalPrincipalPolynomial_represents τ z hz i

/-- A polynomial residual computed in the current inverse coordinates
determines the Fischer norm of the actual principal part in the ORIGINAL
fixed frame.  Thus no extra identification of the two principal frames is
an input to the quantitative discrepancy argument. -/
public theorem normalPrincipalPolynomial_norm_of_inverse_residual
    {c : ℂ →+* R} {I : Ideal R} {s : ι → R} {N : ℕ}
    (τ : FiniteNormalTaylor c I s N) (H : ι → MvPolynomial ι ℂ)
    (hH : ∀ i a, a ∈ (H i).support → 2 ≤ a.degree)
    (x : ι → R) (hx : ∀ i, x i ∈ I)
    (heq : ∀ i, x i + MvPolynomial.eval₂Hom c x (H i) - s i ∈ I ^ (N + 1))
    (z : ι → R) (hz : ∀ i, z i ∈ I ^ N) (P : ι → MvPolynomial ι ℂ)
    (hres : ∀ i, z i - MvPolynomial.eval₂Hom c x (P i) ∈ I ^ (N + 1)) :
    fischerNorm N (normalPrincipalPolynomial τ z) = fischerNorm N P := by
  rw [← normalPrincipalPolynomial_changeInverseCoordinates τ H hH x hx heq z hz]
  exact normalPrincipalPolynomial_norm_of_residual
    (τ.changeInverseCoordinates H hH x hx heq) z P hres

end

end Ueda

end Component_InverseTaylorTransport

/- Component: TaylorDiscrepancyBounds.lean -/
section Component_TaylorDiscrepancyBounds

/-!
# The principal discrepancy estimate from the original Taylor data

This theorem starts with the two actual inverse equations, the type
condition, ordinary Taylor residuals in the original transverse variable,
and bounds for those original Taylor arrays. It proves the Fischer bound
for the principal polynomial DEFINED by the actual finite Taylor map.

In a geometric instance, the overlap ring is the transverse slice germ
ring at a regular center point. Constructing that restriction/Taylor map
and identifying the sheaf principal section with its point value remain
explicit geometric model obligations, not conclusions of this module.
-/

namespace Ueda

open scoped BigOperators

variable {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [CommRing R]

public theorem actual_principal_discrepancy_majorant_bound
    (c : ℂ →+* R) (I : Ideal R) (T S : Matrix ι ι R) (hST : S * T = 1)
    (N : ℕ) (hN : 1 ≤ N) (d : κ → ℕ)
    (hd : ∀ k, 2 ≤ d k) (hdN : ∀ k, d k < N)
    (H : κ → ι → MvPolynomial ι ℂ)
    (hH : ∀ k, VectorHomogeneous (d k) (H k))
    (B : κ → ℝ) (hHnorm : ∀ k, fischerNorm (d k) (H k) ≤ B k)
    (P : ℕ → ι → MvPolynomial ι ℂ)
    (hP : ∀ m, VectorHomogeneous (m + 2) (P m))
    (a : (k : κ) → ι → (Fin (d k) → ι) → R)
    (b : (k : κ) → ι → (Fin (d k) → ι) → ℂ)
    (G : (k : κ) → ℕ → (ι × (Fin (d k) → ι)) → MvPolynomial ι ℂ)
    (hG : ∀ k m, m ≤ N - d k → VectorHomogeneous (m + 1) (G k m))
    (M R₀ : ℝ) (hR₀ : 0 ≤ R₀)
    (hPnorm : ∀ m, fischerNorm (m + 2) (P m) ≤ M * R₀ ^ (m + 2))
    (hGnorm : ∀ k m, m ≤ N - d k →
      fischerNorm (m + 1) (G k m) ≤ B k * R₀ ^ (m + 1))
    (xL xR sL sR : ι → R)
    (hxL : ∀ i, xL i ∈ I) (hxR : ∀ i, xR i ∈ I)
    (hL : ∀ i, xL i + MvPolynomial.eval₂Hom c xL (∑ k, H k i) = sL i)
    (hR : ∀ i, xR i + MvPolynomial.eval xR (ringTensorPrefix d a i) = sR i)
    (htype : ∀ i, T.mulVec xR i - xL i ∈ I ^ N)
    (hTransition : ∀ o, (T.mulVec sR o - sL o) -
      (∑ m ∈ Finset.range (N + 1), MvPolynomial.eval₂Hom c sL (P m o)) ∈ I ^ (N + 1))
    (hCoefficient : ∀ k o v,
      transportedRingTensor (d k) T S (a k) o v - c (b k o v) -
        (∑ m ∈ Finset.range (N - d k + 1), MvPolynomial.eval₂Hom c sL (G k m (o, v))) ∈
          I ^ (N - d k + 1))
    (τ : FiniteNormalTaylor c I xL N) :
    fischerNorm N (normalPrincipalPolynomial τ (fun i => T.mulVec xR i - xL i)) ≤
      PowerSeries.coeff N (combinedMajorant M R₀ (finiteScalarCorrection d B)) := by
  have hres := discrepancy_eq_finite_taylor_mod c I T S hST N hN d hd
    (fun k => (hdN k).le) H P a b G xL xR sL sR hxL hxR hL hR htype
    hTransition hCoefficient
  rw [normalPrincipalPolynomial_norm_of_residual τ _ _ hres]
  apply finite_discrepancy_majorant_bound N d B hd (fun k => (hdN k).le)
    P hP H hH hHnorm G hG M R₀ hR₀ hPnorm hGnorm
  · exact lower_homogeneous_sum_coeff_zero N d H hH hdN
  · exact lower_homogeneous_sum_coeff_zero N d
      (fun k i => tensorPolynomial (d k) (b k i))
      (fun k => vectorHomogeneous_tensorPolynomial (d k) (b k)) hdN

/-- The actual discrepancy estimate in the ORIGINAL fixed normal frame.
The current-coordinate Taylor map and equality of its principal frame
are derived from the finite inverse equation, rather than assumed. -/
public theorem original_principal_discrepancy_majorant_bound
    (c : ℂ →+* R) (I : Ideal R) (T S : Matrix ι ι R) (hST : S * T = 1)
    (N : ℕ) (hN : 1 ≤ N) (d : κ → ℕ)
    (hd : ∀ k, 2 ≤ d k) (hdN : ∀ k, d k < N)
    (H : κ → ι → MvPolynomial ι ℂ)
    (hH : ∀ k, VectorHomogeneous (d k) (H k))
    (B : κ → ℝ) (hHnorm : ∀ k, fischerNorm (d k) (H k) ≤ B k)
    (P : ℕ → ι → MvPolynomial ι ℂ)
    (hP : ∀ m, VectorHomogeneous (m + 2) (P m))
    (a : (k : κ) → ι → (Fin (d k) → ι) → R)
    (b : (k : κ) → ι → (Fin (d k) → ι) → ℂ)
    (G : (k : κ) → ℕ → (ι × (Fin (d k) → ι)) → MvPolynomial ι ℂ)
    (hG : ∀ k m, m ≤ N - d k → VectorHomogeneous (m + 1) (G k m))
    (M R₀ : ℝ) (hR₀ : 0 ≤ R₀)
    (hPnorm : ∀ m, fischerNorm (m + 2) (P m) ≤ M * R₀ ^ (m + 2))
    (hGnorm : ∀ k m, m ≤ N - d k →
      fischerNorm (m + 1) (G k m) ≤ B k * R₀ ^ (m + 1))
    (xL xR sL sR : ι → R)
    (hxL : ∀ i, xL i ∈ I) (hxR : ∀ i, xR i ∈ I)
    (hL : ∀ i, xL i + MvPolynomial.eval₂Hom c xL (∑ k, H k i) = sL i)
    (hR : ∀ i, xR i + MvPolynomial.eval xR (ringTensorPrefix d a i) = sR i)
    (htype : ∀ i, T.mulVec xR i - xL i ∈ I ^ N)
    (hTransition : ∀ o, (T.mulVec sR o - sL o) -
      (∑ m ∈ Finset.range (N + 1), MvPolynomial.eval₂Hom c sL (P m o)) ∈ I ^ (N + 1))
    (hCoefficient : ∀ k o v,
      transportedRingTensor (d k) T S (a k) o v - c (b k o v) -
        (∑ m ∈ Finset.range (N - d k + 1), MvPolynomial.eval₂Hom c sL (G k m (o, v))) ∈
          I ^ (N - d k + 1))
    (τ : FiniteNormalTaylor c I sL N) :
    fischerNorm N (normalPrincipalPolynomial τ (fun i => T.mulVec xR i - xL i)) ≤
      PowerSeries.coeff N (combinedMajorant M R₀ (finiteScalarCorrection d B)) := by
  have hres := discrepancy_eq_finite_taylor_mod c I T S hST N hN d hd
    (fun k => (hdN k).le) H P a b G xL xR sL sR hxL hxR hL hR htype
    hTransition hCoefficient
  have hprefix := homogeneous_prefix_nonlinear d hd H hH
  have heq : ∀ i, xL i + MvPolynomial.eval₂Hom c xL (∑ k, H k i) - sL i ∈
      I ^ (N + 1) := by
    intro i
    rw [hL i, sub_self]
    exact Ideal.zero_mem _
  rw [normalPrincipalPolynomial_norm_of_inverse_residual τ
    (fun i => ∑ k, H k i) hprefix xL hxL heq _ htype _ hres]
  apply finite_discrepancy_majorant_bound N d B hd (fun k => (hdN k).le)
    P hP H hH hHnorm G hG M R₀ hR₀ hPnorm hGnorm
  · exact lower_homogeneous_sum_coeff_zero N d H hH hdN
  · exact lower_homogeneous_sum_coeff_zero N d
      (fun k i => tensorPolynomial (d k) (b k i))
      (fun k => vectorHomogeneous_tensorPolynomial (d k) (b k)) hdN

/-- Original-coordinate quantitative bound for the approximate inverse
representatives actually supplied by the fixed-section tower. -/
public theorem original_principal_discrepancy_majorant_bound_of_mod
    (c : ℂ →+* R) (I : Ideal R) (T S : Matrix ι ι R) (hST : S * T = 1)
    (N : ℕ) (hN : 1 ≤ N) (d : κ → ℕ)
    (hd : ∀ k, 2 ≤ d k) (hdN : ∀ k, d k < N)
    (H : κ → ι → MvPolynomial ι ℂ)
    (hH : ∀ k, VectorHomogeneous (d k) (H k))
    (B : κ → ℝ) (hHnorm : ∀ k, fischerNorm (d k) (H k) ≤ B k)
    (P : ℕ → ι → MvPolynomial ι ℂ)
    (hP : ∀ m, VectorHomogeneous (m + 2) (P m))
    (a : (k : κ) → ι → (Fin (d k) → ι) → R)
    (b : (k : κ) → ι → (Fin (d k) → ι) → ℂ)
    (G : (k : κ) → ℕ → (ι × (Fin (d k) → ι)) → MvPolynomial ι ℂ)
    (hG : ∀ k m, m ≤ N - d k → VectorHomogeneous (m + 1) (G k m))
    (M R₀ : ℝ) (hR₀ : 0 ≤ R₀)
    (hPnorm : ∀ m, fischerNorm (m + 2) (P m) ≤ M * R₀ ^ (m + 2))
    (hGnorm : ∀ k m, m ≤ N - d k →
      fischerNorm (m + 1) (G k m) ≤ B k * R₀ ^ (m + 1))
    (xL xR sL sR : ι → R)
    (hxL : ∀ i, xL i ∈ I) (hxR : ∀ i, xR i ∈ I)
    (hL : ∀ i, xL i + MvPolynomial.eval₂Hom c xL (∑ k, H k i) - sL i ∈ I ^ (N + 1))
    (hR : ∀ i, xR i + MvPolynomial.eval xR (ringTensorPrefix d a i) - sR i ∈ I ^ (N + 1))
    (htype : ∀ i, T.mulVec xR i - xL i ∈ I ^ N)
    (hTransition : ∀ o, (T.mulVec sR o - sL o) -
      (∑ m ∈ Finset.range (N + 1), MvPolynomial.eval₂Hom c sL (P m o)) ∈ I ^ (N + 1))
    (hCoefficient : ∀ k o v,
      transportedRingTensor (d k) T S (a k) o v - c (b k o v) -
        (∑ m ∈ Finset.range (N - d k + 1), MvPolynomial.eval₂Hom c sL (G k m (o, v))) ∈
          I ^ (N - d k + 1))
    (τ : FiniteNormalTaylor c I sL N) :
    fischerNorm N (normalPrincipalPolynomial τ (fun i => T.mulVec xR i - xL i)) ≤
      PowerSeries.coeff N (combinedMajorant M R₀ (finiteScalarCorrection d B)) := by
  have hres := discrepancy_eq_finite_taylor_of_inverse_mod c I T S hST N hN d hd
    (fun k => (hdN k).le) H P a b G xL xR sL sR hxL hxR hL hR htype
    hTransition hCoefficient
  have hprefix := homogeneous_prefix_nonlinear d hd H hH
  rw [normalPrincipalPolynomial_norm_of_inverse_residual τ
    (fun i => ∑ k, H k i) hprefix xL hxL hL _ htype _ hres]
  apply finite_discrepancy_majorant_bound N d B hd (fun k => (hdN k).le)
    P hP H hH hHnorm G hG M R₀ hR₀ hPnorm hGnorm
  · exact lower_homogeneous_sum_coeff_zero N d H hH hdN
  · exact lower_homogeneous_sum_coeff_zero N d
      (fun k i => tensorPolynomial (d k) (b k i))
      (fun k => vectorHomogeneous_tensorPolynomial (d k) (b k)) hdN

end Ueda

end Component_TaylorDiscrepancyBounds

/- Component: FischerCechBounds.lean -/
section Component_FischerCechBounds

/-!
# Recover the full-overlap bound in actual Fischer coordinates

The values are actual homogeneous vector polynomials. Their transition
operation is the genuine unitary output change and inverse input change.
We prove that the modified Fischer norm has exactly the factor-two
overlap-recovery estimate of Condition V, with no dimension factor.
-/

namespace Ueda

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable section

public theorem weightedCoefficientL2_sub (q : ℕ)
    (P Q : ι → MvPolynomial ι ℂ) :
    weightedCoefficientL2 q (P - Q) =
      weightedCoefficientL2 q P - weightedCoefficientL2 q Q := by
  ext od
  simp only [weightedCoefficientL2, WithLp.ofLp_toLp, Pi.sub_apply,
    MvPolynomial.coeff_sub, mul_sub]
  rfl

public theorem weightedCoefficientL2_neg (q : ℕ)
    (P : ι → MvPolynomial ι ℂ) :
    weightedCoefficientL2 q (-P) = -weightedCoefficientL2 q P := by
  ext od
  simp only [weightedCoefficientL2, WithLp.ofLp_toLp, Pi.neg_apply,
    MvPolynomial.coeff_neg, mul_neg]
  rfl

public theorem weightedCoefficientL2_zero (q : ℕ) :
    weightedCoefficientL2 q (0 : ι → MvPolynomial ι ℂ) = 0 := by
  ext od
  simp [weightedCoefficientL2]

/-- The actual normal-bundle transition on homogeneous polynomial maps. -/
@[expose] public def fischerPolynomialTransport (T : Matrix.unitaryGroup ι ℂ)
    (P : ι → MvPolynomial ι ℂ) : ι → MvPolynomial ι ℂ :=
  matrixOutput T.val (matrixSubstitute (T⁻¹).val P)

public theorem fischerPolynomialTransport_norm (q : ℕ)
    (T : Matrix.unitaryGroup ι ℂ) (P : ι → MvPolynomial ι ℂ)
    (hP : VectorHomogeneous q P) :
    fischerNorm q (fischerPolynomialTransport T P) = fischerNorm q P :=
  fischerNorm_unitary_coordinates q T⁻¹ T P hP

/-- The same transition in the finite Hilbert coordinate space; unlike
an unrestricted tensor presentation, this has exactly the bundle rank. -/
@[expose] public def fischerCoordinateTransport (q : ℕ)
    (T : Matrix.unitaryGroup ι ℂ)
    (v : EuclideanSpace ℂ (FischerIndex ι ι q)) :
    EuclideanSpace ℂ (FischerIndex ι ι q) :=
  weightedCoefficientL2 q (fischerPolynomialTransport T (weightedPolynomial q v))

public theorem fischerCoordinateTransport_norm (q : ℕ)
    (T : Matrix.unitaryGroup ι ℂ)
    (v : EuclideanSpace ℂ (FischerIndex ι ι q)) :
    ‖fischerCoordinateTransport q T v‖ = ‖v‖ := by
  rw [fischerCoordinateTransport, norm_weightedCoefficientL2,
    fischerPolynomialTransport_norm q T _ (weightedPolynomial_homogeneous q v),
    fischerNorm_weightedPolynomial]

public theorem fischerCoordinateTransport_polynomial (q : ℕ)
    (T : Matrix.unitaryGroup ι ℂ) (P : ι → MvPolynomial ι ℂ)
    (hP : VectorHomogeneous q P) :
    fischerCoordinateTransport q T (weightedCoefficientL2 q P) =
      weightedCoefficientL2 q (fischerPolynomialTransport T P) := by
  rw [fischerCoordinateTransport, weightedPolynomial_weightedCoefficientL2 q P hP]

/-- Condition V for a whole actual polynomial cocycle.  Only its difference
cocycle is used: the transition and base-variation terms are not required
to be cocycles separately. -/
public theorem recover_fischer_overlap_bound {J X : Type*}
    (q : ℕ) (U Ustar : J → Set X) (regular : J → Prop)
    (T : J → J → X → Matrix.unitaryGroup ι ℂ)
    (g : J → J → X → ι → MvPolynomial ι ℂ)
    (hhom : ∀ j k x, VectorHomogeneous q (g j k x))
    (C : ℝ) (hC : 0 ≤ C)
    (hsmall_subset : ∀ j, Ustar j ⊆ U j)
    (hcover : ∀ j x, x ∈ U j → ∃ k, x ∈ Ustar k)
    (hsing_star : ∀ j, ¬regular j → Ustar j = U j)
    (hsing_disjoint : ∀ j k, ¬regular j → ¬regular k → j ≠ k →
      Disjoint (U j) (U k))
    (hdiag : ∀ j x, x ∈ U j → g j j x = 0)
    (hreverse : ∀ j k x, x ∈ U j → x ∈ U k →
      g j k x = -fischerPolynomialTransport (T j k x) (g k j x))
    (hcocycle : ∀ j k l x, x ∈ U j → x ∈ U k → x ∈ U l →
      g j k x = g j l x - fischerPolynomialTransport (T j k x) (g k l x))
    (hsmall : ∀ j k x, regular j → x ∈ U j → x ∈ Ustar k →
      fischerNorm q (g j k x) ≤ C)
    (a b : J) (x : X) (hxa : x ∈ U a) (hxb : x ∈ U b) :
    fischerNorm q (g a b x) ≤ 2 * C := by
  let g' := fun j k x => weightedCoefficientL2 q (g j k x)
  have hbound := Theorem38.recoverOverlapBound U Ustar regular g'
    (fun j k x => fischerCoordinateTransport q (T j k x)) C hC
    hsmall_subset hcover hsing_star hsing_disjoint
    (by
      intro j x hx
      change weightedCoefficientL2 q (g j j x) = 0
      rw [hdiag j x hx, weightedCoefficientL2_zero])
    (by
      intro j k x hxj hxk
      change ‖weightedCoefficientL2 q (g j k x)‖ =
        ‖weightedCoefficientL2 q (g k j x)‖
      rw [hreverse j k x hxj hxk, weightedCoefficientL2_neg, norm_neg,
        norm_weightedCoefficientL2, fischerPolynomialTransport_norm q _ _ (hhom k j x),
        norm_weightedCoefficientL2])
    (by
      intro j k x v _ _
      exact fischerCoordinateTransport_norm q (T j k x) v)
    (by
      intro j k l x hxj hxk hxl
      change weightedCoefficientL2 q (g j k x) =
        weightedCoefficientL2 q (g j l x) -
          fischerCoordinateTransport q (T j k x) (weightedCoefficientL2 q (g k l x))
      rw [hcocycle j k l x hxj hxk hxl, weightedCoefficientL2_sub,
        fischerCoordinateTransport_polynomial q _ _ (hhom k l x)])
    (by
      intro j k x hj hxj hxk
      exact (norm_weightedCoefficientL2 q (g j k x)).le.trans
        (hsmall j k x hj hxj hxk)) a b x hxa hxb
  simpa only [g', norm_weightedCoefficientL2] using hbound

end

end Ueda

end Component_FischerCechBounds

/- Component: WholeCocycleMajorant.lean -/
section Component_WholeCocycleMajorant

/-!
# The whole Ueda cocycle estimate from original transverse Taylor data

The pointwise data below consist of an ORIGINAL transverse Taylor model,
the same finite source and target correction coefficients, their ordinary
Taylor residuals before substitution, and the ordinary Hilbert-valued
Cauchy coefficient bounds.  They contain neither a bound for the Ueda
discrepancy nor an identity with the proposed finite discrepancy polynomial.

We derive the regular-overlap estimate, identify the scalar coefficient,
and recover the bound on ALL overlaps for the actual whole coordinate
cocycle.  The final bound predicate is the pointwise Fischer bound of the
coordinate values of actual coefficient-sheaf sections.
-/

namespace Ueda

open scoped BigOperators
open SiegelMajorant TopologicalSpace

universe u v w r t

noncomputable section

variable {ι : Type t} [Fintype ι] [DecidableEq ι]

/-- A fixed original-coordinate transverse Taylor model at one regular
source point.  It may be used with every current inverse prefix.  In a
geometric instance `source` and `target` are the restrictions of the fixed
original defining functions to this transverse slice. -/
public structure OriginalRegularTaylorModel (N : ℕ) where
  Ring : Type r
  ring : CommRing Ring
  scalar : ℂ →+* Ring
  ideal : Ideal Ring
  source : ι → Ring
  target : ι → Ring
  taylor : FiniteNormalTaylor scalar ideal source N

attribute [instance] OriginalRegularTaylorModel.ring

/-- Restriction of the ACTUAL overlap ring to a regular transverse slice.
The original defining functions and the given frame are identified before
any current prefix is chosen.  Ideal preservation is ordinary restriction
of functions vanishing on the center. -/
public structure RegularSliceRestriction {J : Type*}
    (C : RingCover J ι) (j k : J) (s : LocalSystem C)
    {N : ℕ} (L : OriginalRegularTaylorModel (ι := ι) N)
    (T : Matrix.unitaryGroup ι ℂ) where
  restrict : C.Overlap j k →+* L.Ring
  ideal_mem : ∀ z ∈ C.overlapIdeal j k, restrict z ∈ L.ideal
  original_source : ∀ i, restrict (C.left j k (s j i)) = L.source i
  original_target : ∀ i, restrict (C.right j k (s k i)) = L.target i
  transition : (C.transition j k).map restrict = L.scalar.mapMatrix T.val

@[expose] public def RegularSliceRestriction.left {J : Type*}
    {C : RingCover J ι} {j k : J} {s : LocalSystem C}
    {N : ℕ} {L : OriginalRegularTaylorModel (ι := ι) N}
    {T : Matrix.unitaryGroup ι ℂ} (ρ : RegularSliceRestriction C j k s L T) :
    C.Ring j →+* L.Ring := ρ.restrict.comp (C.left j k)

@[expose] public def RegularSliceRestriction.right {J : Type*}
    {C : RingCover J ι} {j k : J} {s : LocalSystem C}
    {N : ℕ} {L : OriginalRegularTaylorModel (ι := ι) N}
    {T : Matrix.unitaryGroup ι ℂ} (ρ : RegularSliceRestriction C j k s L T) :
    C.Ring k →+* L.Ring := ρ.restrict.comp (C.right j k)

public theorem RegularSliceRestriction.left_mem {J : Type*}
    {C : RingCover J ι} {j k : J} {s : LocalSystem C}
    {N : ℕ} {L : OriginalRegularTaylorModel (ι := ι) N}
    {T : Matrix.unitaryGroup ι ℂ} (ρ : RegularSliceRestriction C j k s L T)
    (z : C.Ring j) (hz : z ∈ C.ideal j) : ρ.left z ∈ L.ideal :=
  ρ.ideal_mem _ (C.left_mem j k z hz)

public theorem RegularSliceRestriction.right_mem {J : Type*}
    {C : RingCover J ι} {j k : J} {s : LocalSystem C}
    {N : ℕ} {L : OriginalRegularTaylorModel (ι := ι) N}
    {T : Matrix.unitaryGroup ι ℂ} (ρ : RegularSliceRestriction C j k s L T)
    (z : C.Ring k) (hz : z ∈ C.ideal k) : ρ.right z ∈ L.ideal :=
  ρ.ideal_mem _ (C.right_mem j k z hz)

/-- The slice discrepancy is the image of the actual tower discrepancy,
with the SAME transition matrix and original source frame. -/
public theorem RegularSliceRestriction.discrepancy {J : Type*}
    {C : RingCover J ι} {j k : J} {s : LocalSystem C}
    {N : ℕ} {L : OriginalRegularTaylorModel (ι := ι) N}
    {T : Matrix.unitaryGroup ι ℂ} (ρ : RegularSliceRestriction C j k s L T)
    (x : LocalSystem C) (i : ι) :
    ρ.restrict (Discrepancy C x j k i) =
      (L.scalar.mapMatrix T.val).mulVec (fun l => ρ.right (x k l)) i - ρ.left (x j i) := by
  simp only [Discrepancy, Pi.sub_apply, map_sub, RingHom.map_mulVec,
    ρ.transition, Function.comp_def, RegularSliceRestriction.left,
    RegularSliceRestriction.right, RingHom.comp_apply]

public theorem RegularSliceRestriction.current_type {J : Type*}
    {C : RingCover J ι} {j k : J} {s : LocalSystem C}
    {N : ℕ} {L : OriginalRegularTaylorModel (ι := ι) N}
    {T : Matrix.unitaryGroup ι ℂ} (ρ : RegularSliceRestriction C j k s L T)
    (hN : 1 ≤ N) (x : LocalSystem C) (ht : HasType C (N - 1) x) (i : ι) :
    (L.scalar.mapMatrix T.val).mulVec (fun l => ρ.right (x k l)) i - ρ.left (x j i) ∈
      L.ideal ^ N := by
  rw [← ρ.discrepancy x i]
  have h := map_mem_ideal_pow ρ.restrict (C.overlapIdeal j k) L.ideal
    ρ.ideal_mem N (by simpa only [Nat.sub_add_cancel hN] using ht j k i)
  exact h

/-- Approximate inverse equations restrict to the same finite order.
Only ring homomorphism laws and preservation of ideal powers are used. -/
public theorem RegularSliceRestriction.source_inverse {J : Type*}
    {C : RingCover J ι} {j k : J} {s : LocalSystem C}
    {N : ℕ} {L : OriginalRegularTaylorModel (ι := ι) N}
    {T : Matrix.unitaryGroup ι ℂ} (ρ : RegularSliceRestriction C j k s L T)
    (P : LocalPolynomial C) (x : LocalSystem C)
    (hx : SolvesInverseMod C N P x s) (i : ι) :
    ρ.left (x j i) + Theorem38.polynomialValue (polyMap ρ.left (P j i))
      (fun l => ρ.left (x j l)) - L.source i ∈ L.ideal ^ (N + 1) := by
  have h := map_mem_ideal_pow ρ.left (C.ideal j) L.ideal ρ.left_mem (N + 1) (hx j i)
  change ρ.left (x j i + Theorem38.polynomialValue (P j i) (x j) - s j i) ∈ _ at h
  rw [map_sub, map_add, polynomialValue_map] at h
  change ρ.left (x j i) + _ - ρ.restrict (C.left j k (s j i)) ∈ _ at h
  rw [ρ.original_source] at h
  exact h

public theorem RegularSliceRestriction.target_inverse {J : Type*}
    {C : RingCover J ι} {j k : J} {s : LocalSystem C}
    {N : ℕ} {L : OriginalRegularTaylorModel (ι := ι) N}
    {T : Matrix.unitaryGroup ι ℂ} (ρ : RegularSliceRestriction C j k s L T)
    (P : LocalPolynomial C) (x : LocalSystem C)
    (hx : SolvesInverseMod C N P x s) (i : ι) :
    ρ.right (x k i) + Theorem38.polynomialValue (polyMap ρ.right (P k i))
      (fun l => ρ.right (x k l)) - L.target i ∈ L.ideal ^ (N + 1) := by
  have h := map_mem_ideal_pow ρ.right (C.ideal k) L.ideal ρ.right_mem (N + 1) (hx k i)
  change ρ.right (x k i + Theorem38.polynomialValue (P k i) (x k) - s k i) ∈ _ at h
  rw [map_sub, map_add, polynomialValue_map] at h
  change ρ.right (x k i) + _ - ρ.restrict (C.right j k (s k i)) ∈ _ at h
  rw [ρ.original_target] at h
  exact h

private theorem polynomialValue_mapped_flatten {R Q : Type*}
    [CommRing R] [CommRing Q] (f : R →+* Q)
    (p : List (List (R × List ι))) (z : ι → Q) :
    Theorem38.polynomialValue (polyMap f p.flatten) z =
      (p.map (fun P => Theorem38.polynomialValue (polyMap f P) z)).sum := by
  induction p with
  | nil => simp [polyMap, Theorem38.polynomialValue]
  | cons P p ih =>
    simpa only [List.flatten_cons, polyMap, List.map_append,
      Theorem38.polynomialValue_append, List.map_cons, List.sum_cons] using
      congrArg (fun a => Theorem38.polynomialValue (polyMap f P) z + a) ih

/-- Restriction of the SAME literal coefficient prefix is the sum of the
restrictions of its already selected individual coefficients. -/
public theorem coefficientPrefix_mapped_eval {J A Q : Type*} [CommRing Q]
    (C : RingCover J ι) (encode : A → LocalPolynomial C)
    {n : ℕ} (f : Fin n → A) (j : J) (i : ι) (ρ : C.Ring j →+* Q) (z : ι → Q) :
    Theorem38.polynomialValue (polyMap ρ (coefficientPrefix C encode f j i)) z =
      ∑ k : Fin n, Theorem38.polynomialValue (polyMap ρ (encode (f k) j i)) z := by
  simp only [coefficientPrefix, polynomialValue_mapped_flatten,
    List.map_ofFn, Fin.sum_ofFn, Function.comp_def]

/-- The source-prefix presentation follows from the ordinary restriction
identity for each chosen base-only coefficient; it is not a new assumption
on the already inverted prefix. -/
public theorem source_prefix_presentation_of_coefficients
    {J A Q : Type*} [CommRing Q] (C : RingCover J ι)
    (encode : A → LocalPolynomial C) {n : ℕ} (f : Fin n → A)
    (j : J) (ρ : C.Ring j →+* Q) (c : ℂ →+* Q)
    (H : Fin n → ι → MvPolynomial ι ℂ)
    (h : ∀ l i z, Theorem38.polynomialValue (polyMap ρ (encode (f l) j i)) z =
      MvPolynomial.eval₂Hom c z (H l i)) (i : ι) (z : ι → Q) :
    Theorem38.polynomialValue (polyMap ρ (coefficientPrefix C encode f j i)) z =
      MvPolynomial.eval₂Hom c z (∑ l, H l i) := by
  rw [coefficientPrefix_mapped_eval, map_sum]
  exact Finset.sum_congr rfl (fun l _ => h l i z)

/-- The target-prefix presentation follows from restriction of the SAME
individual target coefficient tensors.  Their transverse dependence is
retained; no target base-only hypothesis is imposed. -/
public theorem target_prefix_presentation_of_coefficients
    {J A Q : Type*} [CommRing Q] (C : RingCover J ι)
    (encode : A → LocalPolynomial C) {n : ℕ} (f : Fin n → A)
    (j : J) (ρ : C.Ring j →+* Q) (d : Fin n → ℕ)
    (a : (l : Fin n) → ι → (Fin (d l) → ι) → Q)
    (h : ∀ l i z, Theorem38.polynomialValue (polyMap ρ (encode (f l) j i)) z =
      MvPolynomial.eval z (ringTensorPolynomial (d l) (a l i))) (i : ι) (z : ι → Q) :
    Theorem38.polynomialValue (polyMap ρ (coefficientPrefix C encode f j i)) z =
      MvPolynomial.eval z (ringTensorPrefix d a i) := by
  rw [coefficientPrefix_mapped_eval, ringTensorPrefix, map_sum]
  exact Finset.sum_congr rfl (fun l _ => h l i z)

public theorem mapped_unitary_inverse_mul {R : Type*} [CommRing R]
    (c : ℂ →+* R) (T : Matrix.unitaryGroup ι ℂ) :
    c.mapMatrix (T⁻¹).val * c.mapMatrix T.val = (1 : Matrix ι ι R) := by
  have h : (T⁻¹).val * T.val = 1 := by
    simpa using congrArg (fun W : Matrix.unitaryGroup ι ℂ => W.val) (inv_mul_cancel T)
  rw [← map_mul, h, map_one]

/-- Ordinary finite Taylor data for one actual current prefix.  The model
is fixed independently of this data.  `P` is the original transition Taylor
series; `G` is the positive transverse-degree Taylor series of the SAME
transported target coefficients, retaining every ξ tensor slot.

`source_inverse` and `target_inverse` hold only to the retained finite
order, exactly as supplied by the coefficient tower. -/
public structure RegularTaylorPrefixData
    {N : ℕ} (L : OriginalRegularTaylorModel (ι := ι) N)
    (T : Matrix.unitaryGroup ι ℂ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (d : κ → ℕ) (B : κ → ℝ) (M η : ℝ) where
  H : κ → ι → MvPolynomial ι ℂ
  H_homogeneous : ∀ k, VectorHomogeneous (d k) (H k)
  H_bound : ∀ k, fischerNorm (d k) (H k) ≤ B k
  P : ℕ → ι → MvPolynomial ι ℂ
  P_homogeneous : ∀ m, VectorHomogeneous (m + 2) (P m)
  a : (k : κ) → ι → (Fin (d k) → ι) → L.Ring
  b : (k : κ) → ι → (Fin (d k) → ι) → ℂ
  G : (k : κ) → ℕ → (ι × (Fin (d k) → ι)) → MvPolynomial ι ℂ
  G_homogeneous : ∀ k m, m ≤ N - d k → VectorHomogeneous (m + 1) (G k m)
  xL : ι → L.Ring
  xR : ι → L.Ring
  xL_mem : ∀ i, xL i ∈ L.ideal
  xR_mem : ∀ i, xR i ∈ L.ideal
  source_inverse : ∀ i,
    xL i + MvPolynomial.eval₂Hom L.scalar xL (∑ k, H k i) - L.source i ∈
      L.ideal ^ (N + 1)
  target_inverse : ∀ i,
    xR i + MvPolynomial.eval xR (ringTensorPrefix d a i) - L.target i ∈
      L.ideal ^ (N + 1)
  current_type : ∀ i, (L.scalar.mapMatrix T.val).mulVec xR i - xL i ∈ L.ideal ^ N
  transition_residual : ∀ o,
    ((L.scalar.mapMatrix T.val).mulVec L.target o - L.source o) -
      (∑ m ∈ Finset.range (N + 1), MvPolynomial.eval₂Hom L.scalar L.source (P m o)) ∈
        L.ideal ^ (N + 1)
  coefficient_residual : ∀ k o v,
    transportedRingTensor (d k) (L.scalar.mapMatrix T.val)
        (L.scalar.mapMatrix (T⁻¹).val) (a k) o v - L.scalar (b k o v) -
      (∑ m ∈ Finset.range (N - d k + 1),
        MvPolynomial.eval₂Hom L.scalar L.source (G k m (o, v))) ∈
          L.ideal ^ (N - d k + 1)
  transition_cauchy : ∀ m α, α.degree = m + 2 →
    ‖coefficientVector (P m) α‖ ≤ M / η ^ (m + 2)
  coefficient_cauchy : ∀ k m, m ≤ N - d k → ∀ α, α.degree = m + 1 →
    ‖coefficientVector (G k m) α‖ ≤ B k / η ^ (m + 1)

/-- Build the numerical Taylor input for the SAME original-ring tower
representative.  The two polynomial presentation identities are ordinary
coefficient restriction/evaluation identities: source coefficients are
constant on the transverse slice, and target coefficients are the actual
restricted ambient coefficients.  All inverse, ideal, and type fields of
the resulting data are DERIVED from the tower representative. -/
@[expose] public def RegularTaylorPrefixData.of_restricted_prefix
    {J : Type*} {C : RingCover J ι} {j k : J} {s : LocalSystem C}
    {N : ℕ} {L : OriginalRegularTaylorModel (ι := ι) N}
    {T : Matrix.unitaryGroup ι ℂ} (ρ : RegularSliceRestriction C j k s L T)
    (hN : 1 ≤ N) (Q : LocalPolynomial C) (x : LocalSystem C)
    (hx : InIdeal C x) (hxe : SolvesInverseMod C N Q x s) (ht : HasType C (N - 1) x)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (d : κ → ℕ) (B : κ → ℝ) (M η : ℝ)
    (H : κ → ι → MvPolynomial ι ℂ)
    (hH : ∀ l, VectorHomogeneous (d l) (H l))
    (hHb : ∀ l, fischerNorm (d l) (H l) ≤ B l)
    (P : ℕ → ι → MvPolynomial ι ℂ)
    (hP : ∀ m, VectorHomogeneous (m + 2) (P m))
    (a : (l : κ) → ι → (Fin (d l) → ι) → L.Ring)
    (b : (l : κ) → ι → (Fin (d l) → ι) → ℂ)
    (G : (l : κ) → ℕ → (ι × (Fin (d l) → ι)) → MvPolynomial ι ℂ)
    (hG : ∀ l m, m ≤ N - d l → VectorHomogeneous (m + 1) (G l m))
    (source_polynomial : ∀ i z,
      Theorem38.polynomialValue (polyMap ρ.left (Q j i)) z =
        MvPolynomial.eval₂Hom L.scalar z (∑ l, H l i))
    (target_polynomial : ∀ i z,
      Theorem38.polynomialValue (polyMap ρ.right (Q k i)) z =
        MvPolynomial.eval z (ringTensorPrefix d a i))
    (hTransition : ∀ o,
      ((L.scalar.mapMatrix T.val).mulVec L.target o - L.source o) -
        (∑ m ∈ Finset.range (N + 1), MvPolynomial.eval₂Hom L.scalar L.source (P m o)) ∈
          L.ideal ^ (N + 1))
    (hCoefficient : ∀ l o v,
      transportedRingTensor (d l) (L.scalar.mapMatrix T.val)
          (L.scalar.mapMatrix (T⁻¹).val) (a l) o v - L.scalar (b l o v) -
        (∑ m ∈ Finset.range (N - d l + 1),
          MvPolynomial.eval₂Hom L.scalar L.source (G l m (o, v))) ∈
            L.ideal ^ (N - d l + 1))
    (hPcauchy : ∀ m α, α.degree = m + 2 →
      ‖coefficientVector (P m) α‖ ≤ M / η ^ (m + 2))
    (hGcauchy : ∀ l m, m ≤ N - d l → ∀ α, α.degree = m + 1 →
      ‖coefficientVector (G l m) α‖ ≤ B l / η ^ (m + 1)) :
    RegularTaylorPrefixData L T d B M η where
  H := H
  H_homogeneous := hH
  H_bound := hHb
  P := P
  P_homogeneous := hP
  a := a
  b := b
  G := G
  G_homogeneous := hG
  xL := fun i => ρ.left (x j i)
  xR := fun i => ρ.right (x k i)
  xL_mem := fun i => ρ.left_mem _ (hx j i)
  xR_mem := fun i => ρ.right_mem _ (hx k i)
  source_inverse := by
    intro i
    rw [← source_polynomial]
    exact ρ.source_inverse Q x hxe i
  target_inverse := by
    intro i
    rw [← target_polynomial]
    exact ρ.target_inverse Q x hxe i
  current_type := ρ.current_type hN x ht
  transition_residual := hTransition
  coefficient_residual := hCoefficient
  transition_cauchy := hPcauchy
  coefficient_cauchy := hGcauchy

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The principal polynomial is read from the actual original Taylor map
of the actual discrepancy, before any estimate is proved. -/
@[expose] public def RegularTaylorPrefixData.principal
    {N : ℕ} {L : OriginalRegularTaylorModel (ι := ι) N}
    {T : Matrix.unitaryGroup ι ℂ} {d : κ → ℕ} {B : κ → ℝ} {M η : ℝ}
    (A : RegularTaylorPrefixData L T d B M η) : ι → MvPolynomial ι ℂ :=
  normalPrincipalPolynomial L.taylor
    (fun i => (L.scalar.mapMatrix T.val).mulVec A.xR i - A.xL i)

/-- The principal point value of the ACTUAL original-ring discrepancy.
It does not use any proposed discrepancy expansion or quantitative data. -/
@[expose] public def RegularSliceRestriction.principal {J : Type*}
    {C : RingCover J ι} {j k : J} {s : LocalSystem C}
    {N : ℕ} {L : OriginalRegularTaylorModel (ι := ι) N}
    {T : Matrix.unitaryGroup ι ℂ} (ρ : RegularSliceRestriction C j k s L T)
    (x : LocalSystem C) : ι → MvPolynomial ι ℂ :=
  normalPrincipalPolynomial L.taylor (fun i => ρ.restrict (Discrepancy C x j k i))

/-- The Taylor data built from a restricted tower representative read the
same principal point value of its original-ring discrepancy. -/
public theorem RegularSliceRestriction.principal_eq_data {J : Type*}
    {C : RingCover J ι} {j k : J} {s : LocalSystem C}
    {N : ℕ} {L : OriginalRegularTaylorModel (ι := ι) N}
    {T : Matrix.unitaryGroup ι ℂ} (ρ : RegularSliceRestriction C j k s L T)
    (x : LocalSystem C) {d : κ → ℕ} {B : κ → ℝ} {M η : ℝ}
    (A : RegularTaylorPrefixData L T d B M η)
    (hL : A.xL = fun i => ρ.left (x j i))
    (hR : A.xR = fun i => ρ.right (x k i)) : ρ.principal x = A.principal := by
  apply congrArg (normalPrincipalPolynomial L.taylor)
  funext i
  rw [ρ.discrepancy, hL, hR]

/-- Raw ordinary Cauchy coefficients imply the principal Fischer estimate.
The coefficient Hilbert dimension and the retained ξ degree introduce no
additional factor into the uniform radius constant. -/
public theorem RegularTaylorPrefixData.principal_bound
    {N : ℕ} {L : OriginalRegularTaylorModel (ι := ι) N}
    {T : Matrix.unitaryGroup ι ℂ} {d : κ → ℕ} {B : κ → ℝ} {M η : ℝ}
    (A : RegularTaylorPrefixData L T d B M η)
    (hN : 2 ≤ N) (hd : ∀ k, 2 ≤ d k) (hdN : ∀ k, d k < N)
    (hM : 0 ≤ M) (hη : 0 < η) (R₀ : ℝ)
    (hR₀ : 0 ≤ R₀) (hRη : Real.sqrt (Fintype.card ι : ℝ) / η ≤ R₀) :
    fischerNorm N A.principal ≤
      PowerSeries.coeff N (combinedMajorant M R₀ (finiteScalarCorrection d B)) := by
  apply original_principal_discrepancy_majorant_bound_of_mod
    L.scalar L.ideal (L.scalar.mapMatrix T.val) (L.scalar.mapMatrix (T⁻¹).val)
    (mapped_unitary_inverse_mul L.scalar T) N (by omega) d hd hdN
    A.H A.H_homogeneous B A.H_bound A.P A.P_homogeneous A.a A.b A.G A.G_homogeneous
    M R₀ hR₀
  · intro m
    exact cauchy_coefficient_fischer_bound_of_radius (m + 2) (A.P m)
      M η R₀ hM hη hRη (A.transition_cauchy m)
  · intro k m hm
    exact cauchy_coefficient_fischer_bound_of_radius (m + 1) (A.G k m)
      (B k) η R₀ ((Real.sqrt_nonneg _).trans (A.H_bound k)) hη hRη
      (A.coefficient_cauchy k m hm)
  · exact A.xL_mem
  · exact A.xR_mem
  · exact A.source_inverse
  · exact A.target_inverse
  · exact A.current_type
  · exact A.transition_residual
  · exact A.coefficient_residual

/-- With the lower scalar coefficients fixed, the bound is precisely
e(N−1) times the next coefficient of the constructed scalar majorant. -/
public theorem RegularTaylorPrefixData.principal_scalar_bound
    {N : ℕ} {L : OriginalRegularTaylorModel (ι := ι) N}
    {T : Matrix.unitaryGroup ι ℂ} {d : κ → ℕ} {B : κ → ℝ} {M η : ℝ}
    (A : RegularTaylorPrefixData L T d B M η)
    (hN : 2 ≤ N) (hd : ∀ k, 2 ≤ d k) (hdN : ∀ k, d k < N)
    (hM : 0 ≤ M) (hη : 0 < η) (R₀ : ℝ)
    (hR₀ : 0 ≤ R₀) (hRη : Real.sqrt (Fintype.card ι : ℝ) / η ≤ R₀)
    (e : ℕ → ℝ) (he : ∀ n, 0 < n → 0 < e n)
    (hprefix : ∀ j < N, PowerSeries.coeff j (finiteScalarCorrection d B) =
      majorantSolutionSequence e (M * R₀ ^ 2 + R₀) R₀ j) :
    fischerNorm N A.principal ≤
      e (N - 1) * majorantSolutionSequence e (M * R₀ ^ 2 + R₀) R₀ N := by
  rw [← finite_combined_majorant_scalar_eq N hN d B (fun k => by have := hd k; omega)
    e M R₀ he hprefix]
  exact A.principal_bound hN hd hdN hM hη R₀ hR₀ hRη

/-- The literal scalar prefix with degrees 2,...,n+1 agrees with every
coefficient below n+2.  Thus no extra scalar-prefix matching assumption is
needed when applying the whole-cocycle bound to the bounded tower. -/
public theorem finiteScalarCorrection_prefix_coeff
    (n : ℕ) (a : ℕ → ℝ) (ha0 : a 0 = 0) (ha1 : a 1 = 1)
    (j : ℕ) (hj : j < n + 2) :
    PowerSeries.coeff j (finiteScalarCorrection (fun k : Fin n => k.val + 2)
      (fun k => a (k.val + 2))) = a j := by
  by_cases hj0 : j = 0
  · subst j
    rw [finiteScalarCorrection_zero _ _ (fun _ => by omega), ha0]
  by_cases hj1 : j = 1
  · subst j
    rw [finiteScalarCorrection, map_add, map_sum, PowerSeries.coeff_X, ite_eq_left rfl]
    have hz : ∑ k : Fin n,
        PowerSeries.coeff 1 (PowerSeries.monomial (k.val + 2) (a (k.val + 2))) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [PowerSeries.coeff_monomial, ite_eq_right (by omega)]
    rw [hz, add_zero, ha1]
  have hj2 : 2 ≤ j := by omega
  let k₀ : Fin n := ⟨j - 2, by omega⟩
  have hk₀ : k₀.val + 2 = j := by dsimp [k₀]; omega
  rw [finiteScalarCorrection, map_add, map_sum, PowerSeries.coeff_X,
    ite_eq_right hj1, zero_add]
  rw [Finset.sum_eq_single k₀]
  · rw [PowerSeries.coeff_monomial, hk₀, ite_eq_left rfl]
  · intro k hk hne
    rw [PowerSeries.coeff_monomial, ite_eq_right]
    intro he
    apply hne
    apply Fin.ext
    dsimp [k₀]
    omega
  · simp

public theorem finite_scalar_prefix_matches_majorant
    (n : ℕ) (e : ℕ → ℝ) (M R₀ : ℝ) (j : ℕ) (hj : j < n + 2) :
    PowerSeries.coeff j (finiteScalarCorrection (fun k : Fin n => k.val + 2)
      (fun k => majorantSolutionSequence e (M * R₀ ^ 2 + R₀) R₀ (k.val + 2))) =
        majorantSolutionSequence e (M * R₀ ^ 2 + R₀) R₀ j :=
  finiteScalarCorrection_prefix_coeff n _
    (majorantSolutionSequence_zero _ _ _) (majorantSolutionSequence_one _ _ _) j hj

/-- The scalar fallback uses exactly the coefficient-bundle dimension
r choose(q+r−1,r−1) of the manuscript.  It is only one available upper
bound for D_q; a better prescribed extension constant need not be enlarged. -/
public theorem fischer_extension_dimension_matches_manuscript [Nonempty ι] (q : ℕ) :
    Fintype.card ι * (Fintype.card ι + q - 1).choose q =
      Fintype.card ι * (q + Fintype.card ι - 1).choose (Fintype.card ι - 1) := by
  have hr : 0 < Fintype.card ι := Fintype.card_pos
  congr 1
  have hc := Nat.choose_symm_of_eq_add
    (show Fintype.card ι + q - 1 = q + (Fintype.card ι - 1) by omega)
  simpa only [Nat.add_comm q (Fintype.card ι)] using hc

/-- There is exactly one recovery factor 2: the full cocycle bound is
2 e A, the KS primitive costs K, and its prescribed coefficient extension
costs D_q.  This retains arbitrary valid D_q rather than forcing the scalar
fallback constant. -/
public theorem prescribed_extension_cost_closes
    (K Dq e A gSize bSize fSize : ℝ)
    (hK : 0 ≤ K) (hDq : 0 ≤ Dq) (he : 0 < e) (hA : 0 ≤ A)
    (hcost : 2 * K * Dq ≤ e⁻¹)
    (hg : gSize ≤ 2 * (e * A)) (hb : bSize ≤ K * gSize)
    (hf : fSize ≤ Dq * bSize) : fSize ≤ A := by
  apply Theorem38.correctionCostBound (2 * K * Dq) e A (e * A) fSize
    (mul_nonneg (mul_nonneg (by norm_num) hK) hDq) he hA hcost le_rfl
  calc
    fSize ≤ Dq * bSize := hf
    _ ≤ Dq * (K * gSize) := mul_le_mul_of_nonneg_left hb hDq
    _ ≤ Dq * (K * (2 * (e * A))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg hK) hDq
    _ = (2 * K * Dq) * (e * A) := by ring

section Cochain

variable {Y J : Type u} [TopologicalSpace Y] {X : Type v}
  (S : SectionSheaf.{u, w} Y) (W : J → Opens Y) (U : J → Set X)

/-- Pointwise homogeneous polynomial coordinates for actual overlap
sections.  Coordinates may be extended by zero outside the overlap.
No norm estimate, vanishing class, or primitive is part of this interface. -/
public structure PolynomialOverlapCoordinates (q : ℕ) where
  coordinates : ∀ j k, S.Section (W j ⊓ W k) → X → ι → MvPolynomial ι ℂ
  homogeneous : ∀ j k a x, VectorHomogeneous q (coordinates j k a x)

variable {S W U}

@[expose] public def PolynomialOverlapCoordinates.value {q : ℕ}
    (A : PolynomialOverlapCoordinates (ι := ι) (X := X) S W q) (g : CechOne S W) :
    J → J → X → ι → MvPolynomial ι ℂ := fun j k x => A.coordinates j k (g j k) x

/-- The concrete pointwise bound used as `gBound` by the coefficient tower. -/
@[expose] public def PolynomialOverlapCoordinates.Bounded {q : ℕ}
    (A : PolynomialOverlapCoordinates (ι := ι) (X := X) S W q) (U : J → Set X)
    (g : CechOne S W) (C : ℝ) : Prop :=
  ∀ j k x, x ∈ U j → x ∈ U k → fischerNorm q (A.value g j k x) ≤ C

/-- These are the identities of the actual WHOLE coefficient cocycle in
unitary frames.  Its transition and base-variation summands are never
assumed to be cocycles separately. -/
public structure PolynomialOverlapCoordinates.Cocycle {q : ℕ}
    (A : PolynomialOverlapCoordinates (ι := ι) (X := X) S W q) (U : J → Set X)
    (T : J → J → X → Matrix.unitaryGroup ι ℂ) (g : CechOne S W) : Prop where
  diagonal : ∀ j x, x ∈ U j → A.value g j j x = 0
  reverse : ∀ j k x, x ∈ U j → x ∈ U k →
    A.value g j k x = -fischerPolynomialTransport (T j k x) (A.value g k j x)
  cocycle : ∀ j k l x, x ∈ U j → x ∈ U k → x ∈ U l →
    A.value g j k x = A.value g j l x -
      fischerPolynomialTransport (T j k x) (A.value g k l x)

/-- The actual whole overlap cochain has the tower's factor-two majorant
bound, derived from original Taylor/Cauchy data at regular source points.

The Taylor model is an explicit input fixed BEFORE the prefix data.  The
only principal-part identification is the usual point value of the actual
coherent section in that original frame; no pointwise injectivity or false
point-fiber kernel statement is assumed. -/
public theorem whole_cocycle_majorant_from_original_taylor
    (N : ℕ) (hN : 2 ≤ N) (d : κ → ℕ) (B : κ → ℝ)
    (hd : ∀ k, 2 ≤ d k) (hdN : ∀ k, d k < N)
    (A : PolynomialOverlapCoordinates (ι := ι) (X := X) S W N)
    (U Ustar : J → Set X) (regular : J → Prop)
    (T : J → J → X → Matrix.unitaryGroup ι ℂ) (g : CechOne S W)
    (hg : A.Cocycle U T g)
    (hsmall_subset : ∀ j, Ustar j ⊆ U j)
    (hcover : ∀ j x, x ∈ U j → ∃ k, x ∈ Ustar k)
    (hsing_star : ∀ j, ¬regular j → Ustar j = U j)
    (hsing_disjoint : ∀ j k, ¬regular j → ¬regular k → j ≠ k →
      Disjoint (U j) (U k))
    (M R₀ η : ℝ) (hM : 0 ≤ M) (hR₀ : 0 ≤ R₀) (hη : 0 < η)
    (hRη : Real.sqrt (Fintype.card ι : ℝ) / η ≤ R₀)
    (e : ℕ → ℝ) (he : ∀ n, 0 < n → 0 < e n)
    (hprefix : ∀ j < N, PowerSeries.coeff j (finiteScalarCorrection d B) =
      majorantSolutionSequence e (M * R₀ ^ 2 + R₀) R₀ j)
    (L : ∀ j k x, regular j → x ∈ U j → x ∈ Ustar k →
      OriginalRegularTaylorModel.{r} (ι := ι) N)
    (data : ∀ j k x hj hxj hxk,
      RegularTaylorPrefixData (L j k x hj hxj hxk) (T j k x) d B M η)
    (hprincipal : ∀ j k x hj hxj hxk,
      A.value g j k x = (data j k x hj hxj hxk).principal) :
    A.Bounded U g
      (2 * (e (N - 1) * majorantSolutionSequence e (M * R₀ ^ 2 + R₀) R₀ N)) := by
  have hnon : 0 ≤ e (N - 1) * majorantSolutionSequence e (M * R₀ ^ 2 + R₀) R₀ N :=
    mul_nonneg (he (N - 1) (by omega)).le
      (Theorem38.scalar_coeff_nonneg e (M * R₀ ^ 2 + R₀) R₀ he
        (add_nonneg (mul_nonneg hM (sq_nonneg R₀)) hR₀) hR₀ N)
  intro a b x hxa hxb
  apply recover_fischer_overlap_bound N U Ustar regular T (A.value g)
    (fun j k x => A.homogeneous j k (g j k) x) _ hnon
    hsmall_subset hcover hsing_star hsing_disjoint
    hg.diagonal hg.reverse hg.cocycle
  · intro j k x hj hxj hxk
    rw [hprincipal j k x hj hxj hxk]
    exact (data j k x hj hxj hxk).principal_scalar_bound hN hd hdN
      hM hη R₀ hR₀ hRη e he hprefix
  · exact hxa
  · exact hxb

end Cochain

end

end Ueda

end Component_WholeCocycleMajorant

/- Component: PolynomialFrameSheaf.lean -/
section Component_PolynomialFrameSheaf

/-!
# Universal polynomial frames of the coefficient sheaf

These are ordinary additive coordinate maps for every coefficient-sheaf
section on every open subset of a fixed frame chart. Coordinates are
extended by zero away from that open set. Restriction and frame identities
apply to arbitrary sections; they mention no current defining system.
The whole polynomial cocycle laws used in the majorant argument are
proved from these universal identities and the ordinary Čech cocycle law.
-/

open scoped Topology Manifold ContDiff BigOperators
open Set TopologicalSpace

namespace Ueda

universe u v w

noncomputable section

variable {X : Type u} [TopologicalSpace X]
  {E H : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace H] (I : ModelWithCorners ℂ E H) [ChartedSpace H X]
  {J ι : Type u} [Fintype ι] [DecidableEq ι]
  (Z : Set X) (V : J → Set X) (hV : ∀ j, IsOpen (V j))

/-- The ambient points belonging to an open subset of the reduced center. -/
@[expose] public def ambientCenterRegion (A : Opens ↥Z) : Set X :=
  Subtype.val '' (A : Set ↥Z)

public theorem ambientCenterRegion_centerOpen (j : J) :
    ambientCenterRegion Z (centerOpen Z (V j) (hV j)) = Z ∩ V j := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.property, hp⟩
  · rintro ⟨hxZ, hxV⟩
    exact ⟨⟨x, hxZ⟩, hxV, rfl⟩

public theorem ambientCenterRegion_inf (A B : Opens ↥Z) :
    ambientCenterRegion Z (A ⊓ B) = ambientCenterRegion Z A ∩ ambientCenterRegion Z B := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, hp.1, rfl⟩, ⟨p, hp.2, rfl⟩⟩
  · rintro ⟨⟨p, hp, hpx⟩, ⟨q, hq, hqx⟩⟩
    have he : p = q := Subtype.ext (hpx.trans hqx.symm)
    subst q
    exact ⟨p, ⟨hp, hq⟩, hpx⟩

/-- The usual local coefficient-bundle trivializations, expressed for all
sections on all common opens. Injectivity concerns their values on the
WHOLE open subset of the reduced center, not the value at one point. -/
public structure PolynomialFrameSheaf (S : SectionSheaf.{u, w} ↥Z)
    (T : J → J → X → Matrix.unitaryGroup ι ℂ) (q : ℕ) where
  coordinates : ∀ j (A : Opens ↥Z), A ≤ centerOpen Z (V j) (hV j) →
    S.Section A →+ (X → ι → MvPolynomial ι ℂ)
  zero_outside : ∀ j A hj a x, x ∉ ambientCenterRegion Z A → coordinates j A hj a x = 0
  homogeneous : ∀ j A hj a x, x ∈ ambientCenterRegion Z A →
    VectorHomogeneous q (coordinates j A hj a x)
  holomorphic : ∀ j A hj a i d, LocallyHolomorphicOnSubset I (ambientCenterRegion Z A)
    (fun x => (coordinates j A hj a x i).coeff d)
  injective : ∀ j A hj a b,
    EqOn (coordinates j A hj a) (coordinates j A hj b) (ambientCenterRegion Z A) → a = b
  restrict : ∀ j (A B : Opens ↥Z) (hj : A ≤ centerOpen Z (V j) (hV j))
    (hBA : B ≤ A) a,
    EqOn (coordinates j B (hBA.trans hj) (S.restrict hBA a))
      (coordinates j A hj a) (ambientCenterRegion Z B)
  frame : ∀ j k (A : Opens ↥Z)
    (hj : A ≤ centerOpen Z (V j) (hV j)) (hk : A ≤ centerOpen Z (V k) (hV k)) a x,
    x ∈ ambientCenterRegion Z A →
      coordinates j A hj a x = fischerPolynomialTransport (T j k x) (coordinates k A hk a x)

variable {I Z V hV}
  {S : SectionSheaf.{u, w} ↥Z} {T : J → J → X → Matrix.unitaryGroup ι ℂ} {q : ℕ}

/-- The zero-cochain chart interface is a specialization of the universal
coefficient-sheaf frame maps. -/
@[expose] public def PolynomialFrameSheaf.toSectionCharts
    (F : PolynomialFrameSheaf I Z V hV S T q) :
    PolynomialSectionCharts (ι := ι) I S (fun j => centerOpen Z (V j) (hV j))
      (fun j => Z ∩ V j) q where
  coordinates j := F.coordinates j _ le_rfl
  homogeneous := by
    intro j b x hx
    apply F.homogeneous j _ le_rfl b x
    simpa only [ambientCenterRegion_centerOpen] using hx
  holomorphic := by
    intro j b i d
    simpa only [ambientCenterRegion_centerOpen] using F.holomorphic j _ le_rfl b i d
  injective := by
    intro j b c hbc
    apply F.injective j _ le_rfl b c
    simpa only [ambientCenterRegion_centerOpen] using hbc

/-- Overlap sections are read in the source frame, as in the actual
Ueda discrepancy. The zero extension is homogeneous off the overlap too. -/
@[expose] public def PolynomialFrameSheaf.toOverlapCoordinates
    (F : PolynomialFrameSheaf I Z V hV S T q) :
    PolynomialOverlapCoordinates (ι := ι) (X := X) S
      (fun j => centerOpen Z (V j) (hV j)) q where
  coordinates j k := F.coordinates j _ inf_le_left
  homogeneous := by
    classical
    intro j k a x
    by_cases hx : x ∈ ambientCenterRegion Z
        (centerOpen Z (V j) (hV j) ⊓ centerOpen Z (V k) (hV k))
    · exact F.homogeneous j _ inf_le_left a x hx
    · rw [F.zero_outside j _ inf_le_left a x hx]
      simp [VectorHomogeneous]

/-- The additive whole-cocycle identity in actual polynomial frames.
Only restriction naturality and one ordinary change of frame are used. -/
public theorem PolynomialFrameSheaf.overlap_cocycle_add
    (F : PolynomialFrameSheaf I Z V hV S T q)
    (g : CechOne S (fun j => centerOpen Z (V j) (hV j)))
    (hg : IsCechCocycle S (fun j => centerOpen Z (V j) (hV j)) g)
    (j k l : J) (x : X) (hxj : x ∈ Z ∩ V j) (hxk : x ∈ Z ∩ V k)
    (hxl : x ∈ Z ∩ V l) :
    F.toOverlapCoordinates.value g j k x +
      fischerPolynomialTransport (T j k x) (F.toOverlapCoordinates.value g k l x) =
        F.toOverlapCoordinates.value g j l x := by
  let W := fun i => centerOpen Z (V i) (hV i)
  let A := (W j ⊓ W k) ⊓ W l
  have hj : A ≤ W j := inf_le_left.trans inf_le_left
  have hk : A ≤ W k := inf_le_left.trans inf_le_right
  have hl : A ≤ W l := inf_le_right
  have hxA : x ∈ ambientCenterRegion Z A := by
    dsimp only [A, W]
    rw [ambientCenterRegion_inf, ambientCenterRegion_inf,
      ambientCenterRegion_centerOpen, ambientCenterRegion_centerOpen,
      ambientCenterRegion_centerOpen]
    exact ⟨⟨hxj, hxk⟩, hxl⟩
  have h₁ := F.restrict j (W j ⊓ W k) A inf_le_left (le_inf hj hk) (g j k) hxA
  have h₂ := (F.frame j k A hj hk (S.restrict (le_inf hk hl) (g k l)) x hxA).trans
    (congrArg (fischerPolynomialTransport (T j k x))
      (F.restrict k (W k ⊓ W l) A inf_le_left (le_inf hk hl) (g k l) hxA))
  have h₃ := F.restrict j (W j ⊓ W l) A inf_le_left (le_inf hj hl) (g j l) hxA
  have he := congrArg (fun a => F.coordinates j A hj a x) (hg j k l A hj hk hl)
  simp only [map_add, Pi.add_apply] at he
  rw [h₁, h₂, h₃] at he
  exact he

/-- Every actual Čech cocycle satisfies all three polynomial cocycle
identities used by the quantitative overlap recovery. No additional
per-defining-system cocycle hypothesis is needed. -/
public theorem PolynomialFrameSheaf.overlap_cocycle
    (F : PolynomialFrameSheaf I Z V hV S T q)
    (g : CechOne S (fun j => centerOpen Z (V j) (hV j)))
    (hg : IsCechCocycle S (fun j => centerOpen Z (V j) (hV j)) g) :
    F.toOverlapCoordinates.Cocycle (fun j => Z ∩ V j) T g := by
  have hdiag : ∀ j x, x ∈ Z ∩ V j → F.toOverlapCoordinates.value g j j x = 0 := by
    intro j x hx
    have he : g j j + g j j = g j j := by
      simpa only [S.restrict_id] using
        hg j j j (centerOpen Z (V j) (hV j) ⊓ centerOpen Z (V j) (hV j))
          inf_le_left inf_le_left inf_le_left
    have hz : g j j = 0 := add_left_cancel (he.trans (add_zero (g j j)).symm)
    change F.coordinates j _ inf_le_left (g j j) x = 0
    rw [hz, map_zero]
    rfl
  refine ⟨hdiag, ?_, ?_⟩
  · intro j k x hxj hxk
    apply eq_neg_iff_add_eq_zero.mpr
    rw [F.overlap_cocycle_add g hg j k j x hxj hxk hxj, hdiag j x hxj]
  · intro j k l x hxj hxk hxl
    exact eq_sub_iff_add_eq.mpr (F.overlap_cocycle_add g hg j k l x hxj hxk hxl)


public theorem matrixSubstitute_matrixOutput (U V : Matrix ι ι ℂ)
    (P : ι → MvPolynomial ι ℂ) (i : ι) :
    matrixSubstitute U (matrixOutput V P) i = matrixOutput V (matrixSubstitute U P) i := by
  simp only [matrixSubstitute, matrixOutput, map_sum, map_mul, MvPolynomial.eval₂Hom_C]

/-- Convert the actual unitary polynomial frame action back to the scalar
coefficient equivariance identity used for evaluation in the ring cover. -/
public theorem matrixSubstitute_fischerPolynomialTransport
    (U : Matrix.unitaryGroup ι ℂ) (P : ι → MvPolynomial ι ℂ) (i : ι) :
    matrixSubstitute U.val (fischerPolynomialTransport U P) i =
      ∑ l, MvPolynomial.C (U.val i l) * P l := by
  have hi : (U⁻¹).val * U.val = (1 : Matrix ι ι ℂ) := by
    simpa using congrArg (fun W : Matrix.unitaryGroup ι ℂ => W.val) (inv_mul_cancel U)
  rw [fischerPolynomialTransport, matrixSubstitute_matrixOutput]
  simp only [matrixOutput, matrixSubstitute_comp, hi, matrixSubstitute_one]

/-- Local constancy of a global flat section supplies constants. Their
polynomial compatibility follows from the universal frame identities,
so it need not be a separate assumption about an actual correction. -/
public theorem PolynomialFrameSheaf.global_constant_equivariance
    (F : PolynomialFrameSheaf I Z V hV S T q)
    (σ : S.Section ⊤) (P : J → ι → MvPolynomial ι ℂ)
    (hP : ∀ j, EqOn
      (F.toSectionCharts.coordinates j (S.restrict le_top σ)) (fun _ => P j) (Z ∩ V j))
    (j k : J) (x : X) (hxj : x ∈ Z ∩ V j) (hxk : x ∈ Z ∩ V k) (i : ι) :
    matrixSubstitute (T j k x).val (P j) i =
      ∑ l, MvPolynomial.C ((T j k x).val i l) * P k l := by
  let W := fun a => centerOpen Z (V a) (hV a)
  let A := W j ⊓ W k
  have hxA : x ∈ ambientCenterRegion Z A := by
    dsimp only [A, W]
    rw [ambientCenterRegion_inf, ambientCenterRegion_centerOpen, ambientCenterRegion_centerOpen]
    exact ⟨hxj, hxk⟩
  have hjval : F.coordinates j A inf_le_left (S.restrict le_top σ) x = P j := by
    calc
      _ = F.coordinates j (W j) le_rfl (S.restrict le_top σ) x := by
        simpa only [S.restrict_comp] using
          F.restrict j (W j) A le_rfl inf_le_left (S.restrict le_top σ) hxA
      _ = P j := hP j hxj
  have hkval : F.coordinates k A inf_le_right (S.restrict le_top σ) x = P k := by
    calc
      _ = F.coordinates k (W k) le_rfl (S.restrict le_top σ) x := by
        simpa only [S.restrict_comp] using
          F.restrict k (W k) A le_rfl inf_le_right (S.restrict le_top σ) hxA
      _ = P k := hP k hxk
  have hframe := F.frame j k A inf_le_left inf_le_right (S.restrict le_top σ) x hxA
  rw [hjval, hkval] at hframe
  rw [hframe]
  exact matrixSubstitute_fischerPolynomialTransport (T j k x) (P k) i


/-- Restrict the SAME coefficient sheaf and its frames to a subordinate
cover. No new coefficient sheaf, trivialization, or obstruction is chosen. -/
@[expose] public def PolynomialFrameSheaf.refine
    (F : PolynomialFrameSheaf I Z V hV S T q)
    {K : Type u} (W : K → Set X) (hW : ∀ a, IsOpen (W a))
    (ρ : K → J) (hWV : ∀ a, W a ⊆ V (ρ a)) :
    PolynomialFrameSheaf I Z W hW S (fun a b x => T (ρ a) (ρ b) x) q where
  coordinates a A ha := F.coordinates (ρ a) A (fun p hp => hWV a (ha hp))
  zero_outside a A ha b x hx := F.zero_outside (ρ a) A _ b x hx
  homogeneous a A ha b x hx := F.homogeneous (ρ a) A _ b x hx
  holomorphic a A ha b i d := F.holomorphic (ρ a) A _ b i d
  injective a A ha b c hbc := F.injective (ρ a) A _ b c hbc
  restrict a A B ha hBA b := F.restrict (ρ a) A B _ hBA b
  frame a b A ha hb c x hx := F.frame (ρ a) (ρ b) A _ _ c x hx

end

end Ueda

end Component_PolynomialFrameSheaf

/- Component: FlatPolynomialSections.lean -/
section Component_FlatPolynomialSections

/-!
# From parallel global coefficient sections to actual flat polynomial lifts

The classical input concerns only global holomorphic sections of a unitary
flat homogeneous-polynomial bundle: their frame coefficients are constant.
The ordinary scalar polynomial transition identity is kept visible.  The
ambient constant coefficient polynomials and their exact equivariance in
actual point local rings are constructed here.  No obstruction, improved
system, or coefficient bound is an assumption.
-/

open scoped Topology Manifold ContDiff BigOperators
open Set Filter TopologicalSpace
open Theorem38

namespace Ueda

universe u v w

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {X : Type u} [TopologicalSpace X]
  {E H : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace H] (I : ModelWithCorners ℂ E H) [ChartedSpace H X]
  {Z : Set X} {J ι : Type u} [Fintype ι] [DecidableEq ι]
  (V : J → Set X) (hV : ∀ j, IsOpen (V j))
  (T : ∀ j k, StalkOverlapPoints Z V j k → Matrix ι ι ℂ)

@[expose] public def constantAmbientPolynomialFamily (q : ℕ)
    (P : J → ι → MvPolynomial ι ℂ) (hP : ∀ j, VectorHomogeneous q (P j)) :
    AmbientPolynomialFamily (ι := ι) I V q where
  polynomial j _ := P j
  homogeneous j _ := hP j
  holomorphic _ _ _ := contMDiffOn_const

public theorem homogeneousGermPolynomial_constant {A : Set X} (q : ℕ)
    (P : MvPolynomial ι ℂ) (hP : ∀ d, P.coeff d ≠ 0 → d.degree = q)
    (hhol : ∀ d, ∀ᶠ x in 𝓝ˢ A,
      ContMDiffAt I 𝓘(ℂ) ∞ (fun _ : X => P.coeff d) x) :
    homogeneousGermPolynomial I q (fun _ => P) hhol =
      MvPolynomial.map (holomorphicConstant I A) P := by
  ext d
  rw [homogeneousGermPolynomial_coeff, MvPolynomial.coeff_map]
  by_cases hd : d.degree = q
  · rw [if_pos hd]
    rfl
  · rw [if_neg hd]
    have hz : P.coeff d = 0 := by by_contra hne; exact hd (hP d hne)
    rw [hz, map_zero]

private theorem wordPolynomial_as_sum {R : Type*} [CommRing R]
    (p : List (R × List ι)) (x : ι → R) :
    polynomialValue p x = (p.map fun t => t.1 * wordValue x t.2).sum := by
  induction p with
  | nil => simp [polynomialValue]
  | cons t p ih => simp [polynomialValue, ih]

public theorem polynomialWords_eval₂ {R Q : Type*} [CommRing R] [CommRing Q]
    (f : R →+* Q) (P : MvPolynomial ι R) (x : ι → Q) :
    polynomialValue (polyMap f (polynomialWords P)) x = MvPolynomial.eval₂Hom f x P := by
  simp [polyMap, polynomialWords, wordPolynomial_as_sum, List.map_map,
    exponentWord_eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq, Finsupp.prod]

public theorem polyMap_comp {R Q D : Type*} [CommRing R] [CommRing Q] [CommRing D]
    (f : R →+* Q) (g : Q →+* D) (p : List (R × List ι)) :
    polyMap g (polyMap f p) = polyMap (g.comp f) p := by
  simp [polyMap, List.map_map, Function.comp_def]

public theorem constantSectionPolynomial_eval₂ (q : ℕ)
    (P : J → ι → MvPolynomial ι ℂ) (hP : ∀ j, VectorHomogeneous q (P j))
    (j : J) (i : ι) {R : Type*} [CommRing R]
    (f : HolomorphicAlong I (V j) →+* R) (z : ι → R) :
    polynomialValue
      (polyMap f ((constantAmbientPolynomialFamily I V q P hP).toSectionPolynomial Z hV T j i)) z =
        MvPolynomial.eval₂Hom (f.comp (holomorphicConstant I (V j))) z (P j i) := by
  unfold AmbientPolynomialFamily.toSectionPolynomial
  rw [polynomialWords_eval₂]
  rw [show homogeneousGermPolynomial I q
      (fun x => (constantAmbientPolynomialFamily I V q P hP).polynomial j x i) _ =
      MvPolynomial.map (holomorphicConstant I (V j)) (P j i) from
    homogeneousGermPolynomial_constant I q (P j i) (hP j i) _]
  exact MvPolynomial.eval₂_map _ _ _ _

public theorem eval₂_matrixSubstitute {R : Type*} [CommRing R]
    (f : ℂ →+* R) (A : Matrix ι ι ℂ) (P : ι → MvPolynomial ι ℂ)
    (z : ι → R) (i : ι) :
    MvPolynomial.eval₂Hom f z (matrixSubstitute A P i) =
      MvPolynomial.eval₂Hom f ((A.map f).mulVec z) (P i) := by
  have he := (MvPolynomial.eval₂_assoc (f := f) (g := z) (matrixLinearPolynomial A) (P i)).symm
  have hv : (fun t => MvPolynomial.eval₂ f z (matrixLinearPolynomial A t)) =
      ((A.map f).mulVec z) := by
    funext t
    simp [matrixLinearPolynomial, Matrix.mulVec_apply_eq_sum]
  rw [hv] at he
  exact he

/-- The scalar frame relation for an ordinary homogeneous bundle section. -/
@[expose] public def ConstantPolynomialTransition (P : J → ι → MvPolynomial ι ℂ) : Prop :=
  ∀ j k (p : StalkOverlapPoints Z V j k) i,
    matrixSubstitute (T j k p) (P j) i =
      ∑ l, MvPolynomial.C (T j k p i l) * P k l

public theorem constant_section_polynomial_equivariant (q : ℕ)
    (P : J → ι → MvPolynomial ι ℂ) (hP : ∀ j, VectorHomogeneous q (P j))
    (hframe : ConstantPolynomialTransition V T P) :
    Equivariant (fixedSectionStalkCover I Z V hV T)
      ((constantAmbientPolynomialFamily I V q P hP).toSectionPolynomial Z hV T) := by
  let C := fixedSectionStalkCover I Z V hV T
  let F := constantAmbientPolynomialFamily I V q P hP
  have hpoint (j k : J) (p : StalkOverlapPoints Z V j k)
      (f : HolomorphicAlong I (V j) →+* C.Overlap j k)
      (hf : ∀ c, (f (holomorphicConstant I (V j) c)) p =
        holomorphicConstant I ({(p : X)} : Set X) c)
      (z : ι → C.Overlap j k) (i : ι) :
      polynomialValue (polyMap f (F.toSectionPolynomial Z hV T j i)) z p =
        MvPolynomial.eval₂Hom (holomorphicConstant I ({(p : X)} : Set X))
          (fun l => z l p) (P j i) := by
    let ev : C.Overlap j k →+* HolomorphicAlong I ({(p : X)} : Set X) := Pi.evalRingHom _ p
    change ev (polynomialValue (polyMap f _) z) = _
    rw [polynomialValue_map, polyMap_comp, constantSectionPolynomial_eval₂]
    have hcomp : (ev.comp f).comp (holomorphicConstant I (V j)) =
        holomorphicConstant I ({(p : X)} : Set X) := by
      apply RingHom.ext
      intro c
      exact hf c
    rw [hcomp]
    rfl
  intro j k z i
  funext p
  have hl := hpoint j k p (C.left j k) (fun _ => rfl) (C.transition j k |>.mulVec z) i
  have hr (l : ι) :
      polynomialValue (polyMap (C.right j k) (F.toSectionPolynomial Z hV T k l)) z p =
        MvPolynomial.eval₂Hom (holomorphicConstant I ({(p : X)} : Set X))
          (fun t => z t p) (P k l) := by
    let ev : C.Overlap j k →+* HolomorphicAlong I ({(p : X)} : Set X) := Pi.evalRingHom _ p
    change ev (polynomialValue (polyMap (C.right j k) _) z) = _
    rw [polynomialValue_map, polyMap_comp, constantSectionPolynomial_eval₂]
    rfl
  change polynomialValue (polyMap (C.left j k) (F.toSectionPolynomial Z hV T j i))
      (C.transition j k |>.mulVec z) p = _
  rw [hl]
  let ev : C.Overlap j k →+* HolomorphicAlong I ({(p : X)} : Set X) := Pi.evalRingHom _ p
  have hvec : (fun l => (C.transition j k |>.mulVec z) l p) =
      ((T j k p).map (holomorphicConstant I ({(p : X)} : Set X))).mulVec (fun l => z l p) := by
    funext l
    change ev ((C.transition j k).mulVec z l) = _
    rw [RingHom.map_mulVec]
    rfl
  change _ = ev ((C.transition j k).mulVec
    (fun l => polynomialValue (polyMap (C.right j k) (F.toSectionPolynomial Z hV T k l)) z) i)
  rw [RingHom.map_mulVec]
  rw [hvec, ← eval₂_matrixSubstitute, hframe j k p i]
  simp only [map_sum, map_mul, MvPolynomial.eval₂Hom_C, Matrix.mulVec_apply_eq_sum]
  apply Finset.sum_congr rfl
  intro l hl
  change holomorphicConstant I ({(p : X)} : Set X) (T j k p i l) *
      MvPolynomial.eval₂Hom (holomorphicConstant I ({(p : X)} : Set X))
        (fun t => z t p) (P k l) =
    holomorphicConstant I ({(p : X)} : Set X) (T j k p i l) *
      polynomialValue (polyMap (C.right j k) (F.toSectionPolynomial Z hV T k l)) z p
  rw [hr l]

section Global

variable (S : SectionSheaf.{u, w} ↥Z) (q : ℕ)
  (A : PolynomialSectionCharts (ι := ι) I S
    (fun j => centerOpen Z (V j) (hV j)) (fun j => Z ∩ V j) q)

/-- Classical compact-unitary-flat global-section parallelism, expressed
in ordinary scalar homogeneous polynomial frames.  Both conditions involve
only the coefficient bundle and its global sections, not any Ueda system. -/
@[expose] public def GlobalParallelPolynomialLaw : Prop :=
  ∀ σ : S.Section ⊤, ∃ P : J → ι → MvPolynomial ι ℂ,
    (∀ j, VectorHomogeneous q (P j)) ∧
    (∀ j x, x ∈ Z ∩ V j →
      A.coordinates j (S.restrict (show centerOpen Z (V j) (hV j) ≤ ⊤ from le_top) σ) x = P j) ∧
    ConstantPolynomialTransition V T P

/-- Universal monomial evaluation in the original lci first-order frame.
It applies to every actual ambient homogeneous coefficient family. -/
@[expose] public def PrincipalPolynomialEvaluation
    {hT : CenterTransitionLaw V T}
    (M : CoherentGradedPrincipal (I := I) V hV T hT S q)
    (s : LocalSystem (fixedSectionStalkCover I Z V hV T))
    (hs : InIdeal (fixedSectionStalkCover I Z V hV T) s) : Prop :=
  ∀ F : AmbientPolynomialFamily (ι := ι) I V q, ∀ j x, x ∈ Z ∩ V j →
    A.coordinates j ((M.localPart V hV T
      (Eval (fixedSectionStalkCover I Z V hV T) (F.toSectionPolynomial Z hV T) s)
      (eval_mem_order _ _ _ (homogeneous_degree_atLeast _ _ _
        (F.toSectionPolynomial_homogeneous Z hV T)) s hs)) j) x = F.polynomial j x

public theorem global_flat_polynomial_lifts_of_parallel
    {hT : CenterTransitionLaw V T}
    (M : CoherentGradedPrincipal (I := I) V hV T hT S q)
    (hStein : SteinSectionPowerReflection (I := I) (Z := Z) V hV)
    (s : LocalSystem (fixedSectionStalkCover I Z V hV T))
    (hs : InIdeal (fixedSectionStalkCover I Z V hV T) s)
    (heval : PrincipalPolynomialEvaluation I V hV T S q A M s hs)
    (hparallel : GlobalParallelPolynomialLaw I V hV T S q A) :
    GlobalFlatPolynomialLifts S (fun j => centerOpen Z (V j) (hV j))
      (fixedSectionStalkCover I Z V hV T) q s hs
      (M.toLciLeadingModel V hV T hStein) := by
  intro σ
  obtain ⟨P, hP, hcoord, hframe⟩ := hparallel σ
  let F := constantAmbientPolynomialFamily I V q P hP
  refine ⟨F.toSectionPolynomial Z hV T,
    homogeneous_degree_atLeast _ _ _ (F.toSectionPolynomial_homogeneous Z hV T),
    constant_section_polynomial_equivariant I V hV T q P hP hframe, ?_⟩
  funext j
  apply A.injective j
  intro x hx
  exact (heval F j x hx).trans (hcoord j x hx).symm


public def CoherentGradedPrincipal.sectionCoefficientEvaluation
    {m : ℕ} {hT : CenterTransitionLaw V T}
    (M : CoherentGradedPrincipal (I := I) V hV T hT S (m+1))
    (A : PolynomialSectionCharts (ι := ι) I S
      (fun j => centerOpen Z (V j) (hV j)) (fun j => Z ∩ V j) (m+1))
    (s : LocalSystem (fixedSectionStalkCover I Z V hV T))
    (hs : InIdeal (fixedSectionStalkCover I Z V hV T) s)
    (heval : PrincipalPolynomialEvaluation I V hV T S (m+1) A M s hs) :
    SectionLciCoefficientEvaluation I S (fun j => centerOpen Z (V j) (hV j))
      Z V hV T m s hs (M.toPrincipalRealization V hV T) A where
  local_congr := M.localPart_congr V hV T
  evaluate := heval


/-- The ONLY compact-flat analytic statement: each global holomorphic
coefficient section is constant in every connected unitary frame.
Polynomial equivariance is not assumed here. -/
@[expose] public def GlobalParallelSectionConstants
    {Tunit : J → J → X → Matrix.unitaryGroup ι ℂ}
    (F : PolynomialFrameSheaf I Z V hV S Tunit q) : Prop :=
  ∀ σ : S.Section ⊤, ∃ P : J → ι → MvPolynomial ι ℂ,
    (∀ j, VectorHomogeneous q (P j)) ∧
    ∀ j, EqOn (F.toSectionCharts.coordinates j (S.restrict le_top σ))
      (fun _ => P j) (Z ∩ V j)

public theorem globalParallelPolynomialLaw_of_constants
    {Tunit : J → J → X → Matrix.unitaryGroup ι ℂ}
    (F : PolynomialFrameSheaf I Z V hV S Tunit q)
    (hTunit : ∀ j k (p : StalkOverlapPoints Z V j k),
      (Tunit j k (p : X)).val = T j k p)
    (hconst : GlobalParallelSectionConstants I V hV S q F) :
    GlobalParallelPolynomialLaw I V hV T S q F.toSectionCharts := by
  intro σ
  obtain ⟨P, hP, hc⟩ := hconst σ
  refine ⟨P, hP, fun j x hx => hc j hx, ?_⟩
  intro j k p i
  rw [← hTunit j k p]
  exact F.global_constant_equivariance σ P hc j k (p : X)
    ⟨p.property.1, p.property.2.1⟩ ⟨p.property.1, p.property.2.2⟩ i

end Global


/-- Classical data on one actual fixed Stein section cover.  Every field
is about the coefficient bundle, its graded evaluation, or global parallel
sections, before a current nonlinear prefix is supplied. -/
public structure ClassicalCoefficientCover
    (hT : CenterTransitionLaw V T)
    (S : ℕ → SectionSheaf.{u, w} ↥Z)
    (M : ∀ q, 2 ≤ q → CoherentGradedPrincipal (I := I) V hV T hT (S q) q)
    (s : LocalSystem (fixedSectionStalkCover I Z V hV T))
    (hs : InIdeal (fixedSectionStalkCover I Z V hV T) s) where
  steinPower : SteinSectionPowerReflection (I := I) (Z := Z) V hV
  charts : ∀ q (hq : 2 ≤ q), PolynomialSectionCharts (ι := ι) I (S q)
    (fun j => centerOpen Z (V j) (hV j)) (fun j => Z ∩ V j) q
  evaluate : ∀ q (hq : 2 ≤ q), PrincipalPolynomialEvaluation I V hV T (S q) q
    (charts q hq) (M q hq) s hs
  globalParallel : ∀ q (hq : 2 ≤ q), GlobalParallelPolynomialLaw I V hV T (S q) q (charts q hq)

public theorem ClassicalCoefficientCover.flat
    {hT : CenterTransitionLaw V T}
    {S : ℕ → SectionSheaf.{u, w} ↥Z}
    {M : ∀ q, 2 ≤ q → CoherentGradedPrincipal (I := I) V hV T hT (S q) q}
    {s : LocalSystem (fixedSectionStalkCover I Z V hV T)}
    {hs : InIdeal (fixedSectionStalkCover I Z V hV T) s}
    (B : ClassicalCoefficientCover I V hV T hT S M s hs)
    (hcover : ∀ p : Z, ∃ j, (p : X) ∈ V j) :
    FlatLeadingLifts (fixedSectionStalkCover I Z V hV T) s := by
  apply flat_leading_lifts_of_lci_parallel (fun j => centerOpen Z (V j) (hV j))
    (fixedSectionStalkCover I Z V hV T) s hs hcover S
    (fun q hq => (M q hq).toLciLeadingModel V hV T B.steinPower)
  intro q hq
  exact global_flat_polynomial_lifts_of_parallel I V hV T (S q) q (B.charts q hq)
    (M q hq) B.steinPower s hs (B.evaluate q hq) (B.globalParallel q hq)

end

end Ueda

end Component_FlatPolynomialSections

/- Component: RawHigherTypeSystems.lean -/
section Component_RawHigherTypeSystems

/-!
# Independent higher-type witnesses on actual admissible refinements

`RawHigherTypeSystem` contains only a refinement and an independent actual
holomorphic defining system of higher finite type.  It contains neither a
principal-part operation, a flat-lift operation, a chosen primitive, nor a
current nonlinear prefix.

The predicate `admissible` records the connected Stein chart category in
which the classical inputs are supplied.  Choosing a further connected
Stein refinement of an arbitrary germ witness is a separate standard
background operation.  Cartan power reflection is NOT postulated on every
arbitrary open set.
-/

open scoped Topology Manifold ContDiff
open Set TopologicalSpace

namespace Ueda

universe u v w

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {X : Type u} [TopologicalSpace X]
  {E H : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace H] (I : ModelWithCorners ℂ E H) [ChartedSpace H X]
  {Z : Set X} {J ι : Type u} [Fintype ι] [DecidableEq ι]
  (V : J → Set X) (hV : ∀ j, IsOpen (V j))
  (T : ∀ j k, StalkOverlapPoints Z V j k → Matrix ι ι ℂ)

/-- A representative of ordinary higher finite type, chosen after a
connected Stein refinement.  Its coefficients are arbitrary. -/
public structure RawHigherTypeSystem (admissible : Set X → Prop)
    (s : LocalSystem (fixedSectionStalkCover I Z V hV T)) (m : ℕ) where
  Index : Type u
  neighborhood : Index → Set X
  isOpen : ∀ a, IsOpen (neighborhood a)
  chartAdmissible : ∀ a, admissible (neighborhood a)
  indexMap : Index → J
  subordinate : ∀ a, neighborhood a ⊆ V (indexMap a)
  covers : ∀ p : Z, ∃ a, (p : X) ∈ neighborhood a
  witness : LocalSystem (fixedSectionStalkCover I Z neighborhood isOpen
    (refinedSectionStalkTransition Z V neighborhood indexMap subordinate T))
  inIdeal : InIdeal (fixedSectionStalkCover I Z neighborhood isOpen
    (refinedSectionStalkTransition Z V neighborhood indexMap subordinate T)) witness
  firstOrder : Agree (fixedSectionStalkCover I Z neighborhood isOpen
    (refinedSectionStalkTransition Z V neighborhood indexMap subordinate T)) 2 witness
    ((fixedSectionStalkPullback I Z V neighborhood hV isOpen indexMap subordinate T).system s)
  higherType : HasType (fixedSectionStalkCover I Z neighborhood isOpen
    (refinedSectionStalkTransition Z V neighborhood indexMap subordinate T)) (m+1) witness

/-- The standard classical data on the witness cover are supplied
independently of its chosen higher coefficients and of any current prefix.
They contain only graded, Cartan and compact-flat section identities. -/
public abbrev RawHigherTypeSystem.ClassicalData
    {admissible : Set X → Prop}
    {s : LocalSystem (fixedSectionStalkCover I Z V hV T)}
    (hs : InIdeal (fixedSectionStalkCover I Z V hV T) s)
    {m : ℕ} (W : RawHigherTypeSystem I V hV T admissible s m)
    (hT : CenterTransitionLaw V T)
    (S : ℕ → SectionSheaf.{u, w} ↥Z)
    (M : ∀ q, 2 ≤ q → CoherentGradedPrincipal (I := I) V hV T hT (S q) q) :=
  ClassicalCoefficientCover I W.neighborhood W.isOpen
    (refinedSectionStalkTransition Z V W.neighborhood W.indexMap W.subordinate T)
    (CenterTransitionLaw.refine V W.neighborhood W.indexMap W.subordinate T hT) S
    (fun q hq => (M q hq).refine V W.neighborhood hV W.isOpen W.indexMap W.subordinate T)
    ((fixedSectionStalkPullback I Z V W.neighborhood hV W.isOpen W.indexMap W.subordinate T).system s)
    ((fixedSectionStalkPullback I Z V W.neighborhood hV W.isOpen W.indexMap W.subordinate T).system_inIdeal s hs)

/-- The formerly bundled witness fields are derived from ordinary
refinement and classical background operations. -/
@[expose] public def RawHigherTypeSystem.toRefinedWitness
    {admissible : Set X → Prop}
    {s : LocalSystem (fixedSectionStalkCover I Z V hV T)}
    (hs : InIdeal (fixedSectionStalkCover I Z V hV T) s)
    {m : ℕ} (hm : 1 ≤ m) (W : RawHigherTypeSystem I V hV T admissible s m)
    (hT : CenterTransitionLaw V T)
    (S : ℕ → SectionSheaf.{u, w} ↥Z)
    (M : ∀ q, 2 ≤ q → CoherentGradedPrincipal (I := I) V hV T hT (S q) q)
    (B : W.ClassicalData I V hV T hs hT S M) :
    RefinedHigherTypeWitness (S (m+1)) (fun j => centerOpen Z (V j) (hV j))
      (fixedSectionStalkCover I Z V hV T) s hs m
      ((M (m+1) (by omega)).toPrincipalRealization V hV T) where
  Index := W.Index
  openCover a := centerOpen Z (W.neighborhood a) (W.isOpen a)
  indexMap := W.indexMap
  subordinate := centerOpen_refinement V W.neighborhood hV W.isOpen W.indexMap W.subordinate
  covers _ p _ := W.covers p
  refinedRing := fixedSectionStalkCover I Z W.neighborhood W.isOpen
    (refinedSectionStalkTransition Z V W.neighborhood W.indexMap W.subordinate T)
  pullback := fixedSectionStalkPullback I Z V W.neighborhood hV W.isOpen W.indexMap W.subordinate T
  flat := B.flat I W.neighborhood W.isOpen
    (refinedSectionStalkTransition Z V W.neighborhood W.indexMap W.subordinate T) W.covers
  principal := ((M (m+1) (by omega)).refine V W.neighborhood hV W.isOpen
    W.indexMap W.subordinate T).toPrincipalRealization W.neighborhood W.isOpen
      (refinedSectionStalkTransition Z V W.neighborhood W.indexMap W.subordinate T)
  natural := (M (m+1) (by omega)).refined_principal_naturality V W.neighborhood
    hV W.isOpen W.indexMap W.subordinate T
  witness := W.witness
  inIdeal := W.inIdeal
  firstOrder := W.firstOrder
  higherType := W.higherType

/-- For EVERY current type-m system with the same first-order frame, the
class is zero.  The independent raw witness need not have any prescribed
higher prefix.  The proof compares systems, then descends the resulting
primitive to the original norm-estimate cover. -/
public theorem current_boundary_of_raw_higher_type
    {admissible : Set X → Prop}
    {s : LocalSystem (fixedSectionStalkCover I Z V hV T)}
    (hs : InIdeal (fixedSectionStalkCover I Z V hV T) s)
    {m : ℕ} (hm : 1 ≤ m) (W : RawHigherTypeSystem I V hV T admissible s m)
    (hT : CenterTransitionLaw V T)
    (S : ℕ → SectionSheaf.{u, w} ↥Z)
    (M : ∀ q, 2 ≤ q → CoherentGradedPrincipal (I := I) V hV T hT (S q) q)
    (B : W.ClassicalData I V hV T hs hT S M)
    (x : LocalSystem (fixedSectionStalkCover I Z V hV T))
    (hx : InIdeal (fixedSectionStalkCover I Z V hV T) x)
    (hxs : Agree (fixedSectionStalkCover I Z V hV T) 2 x s)
    (htx : HasType (fixedSectionStalkCover I Z V hV T) m x) :
    CechCoboundary (S (m+1)) (fun j => centerOpen Z (V j) (hV j))
      (((M (m+1) (by omega)).toPrincipalRealization V hV T).discrepancyPart x htx) := by
  exact current_boundary_of_refined_higher_witness (S (m+1))
    (fun j => centerOpen Z (V j) (hV j)) (fixedSectionStalkCover I Z V hV T)
    s hs m hm ((M (m+1) (by omega)).toPrincipalRealization V hV T)
    (W.toRefinedWitness I V hV T hs hm hT S M B) x hx hxs htx
    ((M (m+1) (by omega)).cocycle V hV T x htx)

end

end Ueda

end Component_RawHigherTypeSystems

/- Component: ClassicalRefinementData.lean -/
section Component_ClassicalRefinementData

/-!
# The same classical coefficient background on any subordinate Stein cover

The coefficient sheaf, associated-graded maps, and polynomial frames are
inherited from the original cover.  Global constancy restricts from the
original connected frames, even if a smaller set is disconnected.  Only
Cartan power reflection on admissible Stein charts and the universal local
monomial evaluation identity are needed on the smaller ambient domains.
-/

open scoped Topology Manifold ContDiff
open Set TopologicalSpace

namespace Ueda

universe u v w

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {X : Type u} [TopologicalSpace X]
  {E H : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace H] (I : ModelWithCorners ℂ E H) [ChartedSpace H X]
  {Z : Set X} {J K ι : Type u} [Fintype ι] [DecidableEq ι]
  (V : J → Set X) (hV : ∀ j, IsOpen (V j))

public theorem globalParallelSectionConstants_refine
    {S : SectionSheaf.{u, w} ↥Z} {q : ℕ}
    {Tunit : J → J → X → Matrix.unitaryGroup ι ℂ}
    (F : PolynomialFrameSheaf I Z V hV S Tunit q)
    (hconst : GlobalParallelSectionConstants I V hV S q F)
    (W : K → Set X) (hW : ∀ a, IsOpen (W a))
    (ρ : K → J) (hWV : ∀ a, W a ⊆ V (ρ a)) :
    GlobalParallelSectionConstants I W hW S q (F.refine W hW ρ hWV) := by
  intro σ
  obtain ⟨P, hP, hc⟩ := hconst σ
  refine ⟨fun a => P (ρ a), fun a => hP (ρ a), ?_⟩
  intro a x hx
  have he := F.restrict (ρ a) (centerOpen Z (V (ρ a)) (hV (ρ a)))
    (centerOpen Z (W a) (hW a)) le_rfl
    (centerOpen_refinement V W hV hW ρ hWV a) (S.restrict le_top σ)
    (show x ∈ ambientCenterRegion Z (centerOpen Z (W a) (hW a)) from
      ⟨⟨x, hx.1⟩, hx.2, rfl⟩)
  simp only [S.restrict_comp] at he
  exact he.trans (hc (ρ a) ⟨hx.1, hWV a hx.2⟩)

variable (T : ∀ j k, StalkOverlapPoints Z V j k → Matrix ι ι ℂ)

/-- Build all classical data on a raw witness cover using the SAME
original sheaf and frames.  No field here is a vanishing theorem, a
correction existence statement, or a bound for the current discrepancy. -/
@[expose] public def RawHigherTypeSystem.classicalDataOfLocalLaws
    {admissible : Set X → Prop}
    {s : LocalSystem (fixedSectionStalkCover I Z V hV T)}
    (hs : InIdeal (fixedSectionStalkCover I Z V hV T) s)
    {m : ℕ} (W : RawHigherTypeSystem I V hV T admissible s m)
    (hT : CenterTransitionLaw V T)
    (S : ℕ → SectionSheaf.{u, w} ↥Z)
    (M : ∀ q, 2 ≤ q → CoherentGradedPrincipal (I := I) V hV T hT (S q) q)
    (Tunit : J → J → X → Matrix.unitaryGroup ι ℂ)
    (hTunit : ∀ j k (p : StalkOverlapPoints Z V j k), (Tunit j k (p : X)).val = T j k p)
    (F : ∀ q (hq : 2 ≤ q), PolynomialFrameSheaf I Z V hV (S q) Tunit q)
    (hconst : ∀ q (hq : 2 ≤ q), GlobalParallelSectionConstants I V hV (S q) q (F q hq))
    (hStein : SteinSectionPowerReflection (I := I) (Z := Z) W.neighborhood W.isOpen)
    (heval : ∀ q (hq : 2 ≤ q), PrincipalPolynomialEvaluation I W.neighborhood W.isOpen
      (refinedSectionStalkTransition Z V W.neighborhood W.indexMap W.subordinate T)
      (S q) q ((F q hq).refine W.neighborhood W.isOpen W.indexMap W.subordinate).toSectionCharts
      ((M q hq).refine V W.neighborhood hV W.isOpen W.indexMap W.subordinate T)
      ((fixedSectionStalkPullback I Z V W.neighborhood hV W.isOpen W.indexMap W.subordinate T).system s)
      ((fixedSectionStalkPullback I Z V W.neighborhood hV W.isOpen W.indexMap W.subordinate T).system_inIdeal s hs)) :
    W.ClassicalData I V hV T hs hT S M where
  steinPower := hStein
  charts q hq := ((F q hq).refine W.neighborhood W.isOpen W.indexMap W.subordinate).toSectionCharts
  evaluate := heval
  globalParallel q hq := globalParallelPolynomialLaw_of_constants I W.neighborhood W.isOpen
    (refinedSectionStalkTransition Z V W.neighborhood W.indexMap W.subordinate T) (S q) q
    ((F q hq).refine W.neighborhood W.isOpen W.indexMap W.subordinate)
    (fun a b p => hTunit (W.indexMap a) (W.indexMap b)
      (refinedStalkPoint Z V W.neighborhood W.indexMap W.subordinate a b p))
    (globalParallelSectionConstants_refine I V hV (F q hq) (hconst q hq)
      W.neighborhood W.isOpen W.indexMap W.subordinate)

end

end Ueda

end Component_ClassicalRefinementData

/- Component: RefinedBoundedTower.lean -/
section Component_RefinedBoundedTower

/-!
# A bounded coherent coefficient tower from refined higher-type witnesses

The higher-type witnesses are allowed on independent refinements. Their
first-order frames agree with the original data; their higher coefficients
are unrestricted. The proven comparison and Čech descent construct a
primitive on the original cover before each bounded correction is chosen.

The final theorem does not assume a prescribed prefix can be extended or
that its obstruction class is zero. The remaining explicit quantitative
input hg must be instantiated using the actual Taylor/Cauchy principal
model and whole-cocycle norm estimate. This is not yet a claim that the
complete manifold Conditions I--V imply every interface premise.
-/

namespace Ueda

open Theorem38

universe u v w z a

variable {J : Type u} {ι : Type v} [Fintype ι] {A : Type a}
variable {X : Type u} [TopologicalSpace X]

/-- Assembly from a proved boundary on the original cover. The final theorem
below supplies this boundary from the independent refined witness. -/
public theorem extend_bounded_coefficient_prefix_of_coboundaries
    (C : RingCover.{u, v, w} J ι) (encode : A → LocalPolynomial C)
    (fBound : ℕ → A → ℝ → Prop) (majorant : ℕ → ℝ)
    (s : LocalSystem C) (hs : InIdeal C s)
    (n : ℕ) (p : BoundedPrefixState C encode fBound majorant s hs n)
    (S : SectionSheaf.{u, z} X) (U : J → TopologicalSpace.Opens X)
    (R : PrincipalRealization S U C (n + 1))
    (hfaith : FaithfulPrincipalParts S U C (n + 1) R)
    (hboundary : ∀ (x : LocalSystem C) (hx : InIdeal C x),
      SolvesInverseMod C (n + 2) (coefficientPrefix C encode p.coefficient) x s →
      ∀ ht : HasType C (n + 1) x, CechCoboundary S U (R.discrepancyPart x ht))
    (aBound : CechZero S U → ℝ → Prop) (gBound : CechOne S U → ℝ → Prop)
    (hfmono : ∀ F B₁ B₂, B₁ ≤ B₂ → fBound (n + 2) F B₁ → fBound (n + 2) F B₂)
    (K D e : ℝ) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (he : 0 < e) (hA : 0 ≤ majorant (n + 2)) (hcost : 2 * K * D ≤ e⁻¹)
    (hsolve : ∀ g B, 0 ≤ B → gBound g B → CechCoboundary S U g →
      ∃ b, IsCechPrimitive S U g b ∧ aBound b (K * B))
    (hextend : ∀ (x : LocalSystem C) (hx : InIdeal C x), Agree C 2 x s →
      ∀ b B, 0 ≤ B → aBound b B →
      ∃ F : A, ∃ hF : HomogeneousDegree C (n + 2) (encode F),
        R.localPart (Eval C (encode F) x)
          (eval_mem_order C (n + 2) (encode F)
            (homogeneous_degree_atLeast C _ (encode F) hF) x hx) = b ∧
        fBound (n + 2) F (D * B))
    (hg : ∀ (x : LocalSystem C) (hx : InIdeal C x),
      SolvesInverseMod C (n + 2) (coefficientPrefix C encode p.coefficient) x s →
      ∀ ht : HasType C (n + 1) x,
        gBound (R.discrepancyPart x ht) (2 * (e * majorant (n + 2)))) :
    ∃ q : BoundedPrefixState C encode fBound majorant s hs (n + 1),
      ∀ k : Fin n, q.coefficient k.castSucc = p.coefficient k := by
  let P := coefficientPrefix C encode p.coefficient
  have hP := coefficientPrefix_nonlinear C encode p.coefficient p.homogeneous
  obtain ⟨x, hx, hxe, htx, _⟩ := exists_typed_original_inverse_mod C
    (n + 1) (n + 2) (n + 1) (by omega) le_rfl P hP s hs p.typed
  have hxs := inverse_mod_first_order C (n + 2) (by omega) P hP x s hx hxe
  have hboundary' := hboundary x hx hxe htx
  let wordBound : LocalPolynomial C → ℝ → Prop :=
    fun Q B => ∃ F : A, encode F = Q ∧ fBound (n + 2) F B
  have hwordmono : ∀ F B₁ B₂, B₁ ≤ B₂ → wordBound F B₁ → wordBound F B₂ := by
    intro Q B₁ B₂ hB hQ
    obtain ⟨F, rfl, hF⟩ := hQ
    exact ⟨F, rfl, hfmono F B₁ B₂ hB hF⟩
  have hwordextend : ∀ b B, 0 ≤ B → aBound b B →
      ∃ F : LocalPolynomial C, ∃ hF : HomogeneousDegree C (n + 2) F,
        R.localPart (Eval C F x)
          (eval_mem_order C (n + 2) F (homogeneous_degree_atLeast C _ F hF) x hx) = b ∧
        wordBound F (D * B) := by
    intro b B hB hb
    obtain ⟨F, hF, hrep, hnorm⟩ := hextend x hx hxs b B hB hb
    exact ⟨encode F, hF, hrep, F, rfl, hnorm⟩
  obtain ⟨b, Fword, y, _hb, hFword, hFbound, hy, hye, hty, _hkeep⟩ :=
    bounded_original_polynomial_step_of_coboundary S U C s hs P hP (n + 1)
      (by omega) x hx hxe htx R hfaith aBound gBound wordBound hwordmono
      K D e (majorant (n + 2)) hK hD he hA hcost hsolve hwordextend
      hboundary' (hg x hx hxe htx)
  obtain ⟨F, hencode, hFbound⟩ := hFbound
  rw [← hencode] at hFword hye
  let f : Fin (n + 1) → A := Fin.snoc p.coefficient F
  have hhom : ∀ k, HomogeneousDegree C (k.val + 2) (encode (f k)) := by
    intro k
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simpa only [f, Fin.snoc_last, Fin.val_last] using hFword
    · simpa only [f, Fin.snoc_castSucc, Fin.val_castSucc] using p.homogeneous i
  have hbounded : ∀ k, fBound (k.val + 2) (f k) (majorant (k.val + 2)) := by
    intro k
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simpa only [f, Fin.snoc_last, Fin.val_last] using hFbound
    · simpa only [f, Fin.snoc_castSucc, Fin.val_castSucc] using p.bounded i
  have hnewP : NonlinearPrefix C (coefficientPrefix C encode f) :=
    coefficientPrefix_nonlinear C encode f hhom
  have hye' : SolvesInverseMod C (n + 2) (coefficientPrefix C encode f) y s := by
    simpa only [f, coefficientPrefix_snoc] using hye
  have hnewtype := canonical_jet_has_type_of_mod C (n + 2) (n + 2)
    (coefficientPrefix C encode f) hnewP s y hs hy hye' hty
  refine ⟨⟨f, hhom, hbounded, ?_⟩, ?_⟩
  · simpa only [Nat.add_assoc] using hnewtype
  · intro k
    change f k.castSucc = p.coefficient k
    simp only [f, Fin.snoc_castSucc]

/-- A single coefficient sequence, with actual ambient choices preserved,
from arbitrary independent higher-type systems on refinements. The class
vanishing at every current prefix is derived inside the proof. -/
public theorem exists_coherent_bounded_coefficients_of_refined_witnesses
    (C : RingCover.{u, v, w} J ι) (encode : A → LocalPolynomial C)
    (fBound : ℕ → A → ℝ → Prop) (majorant : ℕ → ℝ)
    (s : LocalSystem C) (hs : InIdeal C s) (hts : HasType C 1 s)
    (S : ℕ → SectionSheaf.{u, z} X) (U : J → TopologicalSpace.Opens X)
    (R : ∀ n, PrincipalRealization (S n) U C (n + 1))
    (hfaith : ∀ n, FaithfulPrincipalParts (S n) U C (n + 1) (R n))
    (hwitness : ∀ n, RefinedHigherTypeWitness (S n) U C s hs (n + 1) (R n))
    (hcocycle : ∀ n (x : LocalSystem C) (ht : HasType C (n + 1) x),
      IsCechCocycle (S n) U ((R n).discrepancyPart x ht))
    (aBound : ∀ n, CechZero (S n) U → ℝ → Prop)
    (gBound : ∀ n, CechOne (S n) U → ℝ → Prop)
    (hfmono : ∀ n F B₁ B₂, B₁ ≤ B₂ →
      fBound (n + 2) F B₁ → fBound (n + 2) F B₂)
    (K D e : ℕ → ℝ) (hK : ∀ n, 0 ≤ K n) (hD : ∀ n, 0 ≤ D n)
    (he : ∀ n, 0 < e n) (hA : ∀ n, 0 ≤ majorant (n + 2))
    (hcost : ∀ n, 2 * K n * D n ≤ (e n)⁻¹)
    (hsolve : ∀ n g B, 0 ≤ B → gBound n g B → CechCoboundary (S n) U g →
      ∃ b, IsCechPrimitive (S n) U g b ∧ aBound n b (K n * B))
    (hextend : ∀ n (x : LocalSystem C) (hx : InIdeal C x), Agree C 2 x s →
      ∀ b B, 0 ≤ B → aBound n b B →
      ∃ F : A, ∃ hF : HomogeneousDegree C (n + 2) (encode F),
        (R n).localPart (Eval C (encode F) x)
          (eval_mem_order C (n + 2) (encode F)
            (homogeneous_degree_atLeast C _ (encode F) hF) x hx) = b ∧
        fBound (n + 2) F (D n * B))
    (hg : ∀ n (p : BoundedPrefixState C encode fBound majorant s hs n)
      (x : LocalSystem C) (hx : InIdeal C x),
      SolvesInverseMod C (n + 2) (coefficientPrefix C encode p.coefficient) x s →
      ∀ ht : HasType C (n + 1) x,
        gBound n ((R n).discrepancyPart x ht)
          (2 * (e n * majorant (n + 2)))) :
    ∃ f : ℕ → A,
      (∀ n, HomogeneousDegree C (n + 2) (encode (f n))) ∧
      (∀ n, fBound (n + 2) (f n) (majorant (n + 2))) ∧
      ∀ n, ∃ hP : NonlinearPrefix C (coefficientPrefix C encode (fun k : Fin n => f k.val)),
        HasType (quotientRingCover C (n + 1)) (n + 1)
          (canonicalJetInverse C (n + 1)
            (coefficientPrefix C encode (fun k : Fin n => f k.val)) hP s hs) := by
  let State := fun n => BoundedPrefixState C encode fBound majorant s hs n
  let initial : State 0 := initialBoundedPrefixState C encode fBound majorant s hs hts
  let Step := fun n (p : State n) (q : State (n + 1)) =>
    ∀ k : Fin n, q.coefficient k.castSucc = p.coefficient k
  have extend : ∀ n p, ∃ q, Step n p q := by
    intro n p
    have hb : ∀ (x : LocalSystem C) (hx : InIdeal C x),
        SolvesInverseMod C (n + 2) (coefficientPrefix C encode p.coefficient) x s →
        ∀ ht : HasType C (n + 1) x,
          CechCoboundary (S n) U ((R n).discrepancyPart x ht) := by
      intro x hx hxe ht
      have hxs := inverse_mod_first_order C (n + 2) (by omega)
        (coefficientPrefix C encode p.coefficient)
        (coefficientPrefix_nonlinear C encode p.coefficient p.homogeneous) x s hx hxe
      exact current_boundary_of_refined_higher_witness (S n) U C s hs
        (n + 1) (by omega) (R n) (hwitness n) x hx hxs ht (hcocycle n x ht)
    exact extend_bounded_coefficient_prefix_of_coboundaries C encode fBound majorant s hs n p
      (S n) U (R n) (hfaith n) hb (aBound n) (gBound n) (hfmono n)
      (K n) (D n) (e n) (hK n) (hD n) (he n) (hA n) (hcost n)
      (hsolve n) (hextend n) (hg n p)
  let states := correctionStates State initial Step extend
  have hnext (n : ℕ) : Step n (states n) (states (n + 1)) :=
    correctionStates_step State initial Step extend n
  let f := fun n => (states (n + 1)).coefficient ⟨n, Nat.lt_succ_self n⟩
  have hstable (k n : ℕ) (hkn : k < n) :
      (states n).coefficient ⟨k, hkn⟩ = f k := by
    have hle : k + 1 ≤ n := hkn
    induction hle with
    | refl => rfl
    | @step n hle ih =>
      have hlt : k < n := hle
      exact (hnext n ⟨k, hlt⟩).trans (ih hlt)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro n
    exact (states (n + 1)).homogeneous ⟨n, Nat.lt_succ_self n⟩
  · intro n
    exact (states (n + 1)).bounded ⟨n, Nat.lt_succ_self n⟩
  · intro n
    have heq : (states n).coefficient = fun k : Fin n => f k.val := by
      funext k
      exact hstable k.val n k.isLt
    have hhom : ∀ k : Fin n, HomogeneousDegree C (k.val + 2) (encode (f k.val)) := by
      intro k
      exact (states (k.val + 1)).homogeneous ⟨k.val, Nat.lt_succ_self k.val⟩
    refine ⟨coefficientPrefix_nonlinear C encode _ hhom, ?_⟩
    have ht := (states n).typed
    change HasType (quotientRingCover C (n + 1)) (n + 1)
      (canonicalJetInverse C (n + 1) (coefficientPrefix C encode (states n).coefficient)
        (coefficientPrefix_nonlinear C encode (states n).coefficient
          (states n).homogeneous) s hs) at ht
    have hpre : coefficientPrefix C encode (states n).coefficient =
        coefficientPrefix C encode (fun k : Fin n => f k.val) := congrArg _ heq
    convert ht using 1
    congr 1
    exact hpre.symm

end Ueda

end Component_RefinedBoundedTower

/- Component: SectionCoefficientData.lean -/
section Component_SectionCoefficientData

/-!
# Fixed ambient coefficients, regular projections, and the specified degree cost

The same actual ambient polynomial carries its degree, bound and regular
base-only property through the induction. The finite-dimensional extension
constant may be any valid D_q from the manuscript. The scalar Condition III
fallback is proved with its explicit square-root dimension cost; it is not
silently substituted for a smaller D_q in the small-divisor assumption.
-/

open scoped Topology Manifold ContDiff
open Set Filter TopologicalSpace

namespace Ueda

noncomputable section

variable {X E H J ι : Type} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
  (I : ModelWithCorners ℂ E H) [ChartedSpace H X]
  [Fintype ι] [DecidableEq ι]
  (Z : Set X) (V : J → Set X) (regular : J → Prop)
  (r : ∀ j, regular j → HolomorphicRetraction I (Z ∩ V j) (V j))

/-- Literal dependence only on the base projection on every regular chart. -/
@[expose] public def AmbientPolynomialFamily.BaseOnly {q : ℕ}
    (F : AmbientPolynomialFamily (ι := ι) I V q) : Prop :=
  ∀ j (hj : regular j) x, x ∈ V j →
    F.polynomial j x = F.polynomial j ((r j hj).toFun x)

/-- The precise extension assertion defining the allowed constant D_q.
It concerns arbitrary bounded holomorphic center coefficients, not Ueda
classes, corrections, or any particular already chosen prefix. -/
@[expose] public def DegreePolynomialExtension (q : ℕ) (Dq : ℝ) : Prop :=
  ∀ (P : J → X → ι → MvPolynomial ι ℂ),
    (∀ j x, x ∈ Z ∩ V j → VectorHomogeneous q (P j x)) →
    (∀ j i d, LocallyHolomorphicOnSubset I (Z ∩ V j)
      (fun x => (P j x i).coeff d)) →
    ∀ B : ℝ, 0 ≤ B →
      (∀ j x, x ∈ Z ∩ V j → fischerNorm q (P j x) ≤ B) →
      ∃ F : AmbientPolynomialFamily (ι := ι) I V q,
        (∀ j, EqOn (F.polynomial j) (P j) (Z ∩ V j)) ∧
        F.Bounded (Dq * B) ∧ F.BaseOnly I Z V regular r

public theorem degreePolynomialExtension_of_scalar [Nonempty ι]
    [DecidablePred regular] (D : ℝ) (hD : 1 ≤ D)
    (hExt : ∀ j, ¬regular j → ScalarBoundedHolomorphicExtension I (Z ∩ V j) (V j) D)
    (q : ℕ) :
    DegreePolynomialExtension (ι := ι) I Z V regular r q
      (D * Real.sqrt ((Fintype.card ι *
        (Fintype.card ι + q - 1).choose q : ℕ) : ℝ)) := by
  intro P hP hhol B hB hbound
  obtain ⟨F, hEq, hnorm, hreg, _⟩ := exists_mixed_ambient_polynomial_family I
    (fun j => Z ∩ V j) V regular r D hD hExt q P hP hhol B hB hbound
  refine ⟨F, hEq, hnorm, ?_⟩
  intro j hj x hx
  exact (hreg j hj x hx).trans (hEq j ((r j hj).mapsTo_center hx)).symm

/-- Bound predicate for the single degree-independent ambient carrier.
The degree equality also ensures no zero polynomial can masquerade as a
coefficient of the wrong declared degree. -/
@[expose] public def sectionAmbientBound (q : ℕ)
    (F : Σ d, AmbientPolynomialFamily (ι := ι) I V d) (B : ℝ) : Prop :=
  F.1 = q ∧ F.2.Bounded B ∧ F.2.BaseOnly I Z V regular r

public theorem sectionAmbientBound_mono (q : ℕ)
    (F : Σ d, AmbientPolynomialFamily (ι := ι) I V d) (B₁ B₂ : ℝ)
    (h : B₁ ≤ B₂) (hF : sectionAmbientBound I Z V regular r q F B₁) :
    sectionAmbientBound I Z V regular r q F B₂ := by
  exact ⟨hF.1, fun j x hx => (hF.2.1 j x hx).trans h, hF.2.2⟩

variable {Y : Type} [TopologicalSpace Y]
  (S : SectionSheaf Y) (W : J → Opens Y)
  (hV : ∀ j, IsOpen (V j))
  (T : ∀ j k, StalkOverlapPoints Z V j k → Matrix ι ι ℂ)

/-- The same coefficient section is extended at exactly its prescribed
D_q cost and read back as the principal part at any current inverse with
the same first-order frame. The principal equality is proved from the
universal lci evaluation law and the literal equality on the center. -/
public theorem section_primitive_lift_at_prescribed_cost
    (m : ℕ) (Dq : ℝ)
    (hExt : DegreePolynomialExtension (ι := ι) I Z V regular r (m + 1) Dq)
    (s : LocalSystem (fixedSectionStalkCover I Z V hV T))
    (hs : InIdeal (fixedSectionStalkCover I Z V hV T) s)
    (R : PrincipalRealization S W (fixedSectionStalkCover I Z V hV T) m)
    (A : PolynomialSectionCharts (ι := ι) I S W (fun j => Z ∩ V j) (m + 1))
    (L : SectionLciCoefficientEvaluation I S W Z V hV T m s hs R A)
    (x : LocalSystem (fixedSectionStalkCover I Z V hV T))
    (hx : InIdeal (fixedSectionStalkCover I Z V hV T) x)
    (hxs : Agree (fixedSectionStalkCover I Z V hV T) 2 x s)
    (b : CechZero S W) (B : ℝ) (hB : 0 ≤ B) (hb : A.Bounded b B) :
    ∃ F : Σ d, AmbientPolynomialFamily (ι := ι) I V d,
      ∃ hF : HomogeneousDegree (fixedSectionStalkCover I Z V hV T) (m + 1)
          (F.2.toSectionPolynomial Z hV T),
        R.localPart (Eval (fixedSectionStalkCover I Z V hV T)
          (F.2.toSectionPolynomial Z hV T) x)
          (eval_mem_order _ _ _ (homogeneous_degree_atLeast _ _ _ hF) x hx) = b ∧
        sectionAmbientBound I Z V regular r (m + 1) F (Dq * B) := by
  obtain ⟨F, hEq, hnorm, hbase⟩ := hExt (fun j => A.coordinates j (b j))
    (fun j => A.homogeneous j (b j)) (fun j => A.holomorphic j (b j)) B hB hb
  refine ⟨⟨m + 1, F⟩, F.toSectionPolynomial_homogeneous Z hV T, ?_, rfl, hnorm, hbase⟩
  funext j
  apply A.injective j
  intro p hp
  exact (L.evaluate_at_inverse F x hx hxs j p hp).trans (hEq j hp)

end

end Ueda

end Component_SectionCoefficientData

/- Component: SectionBoundedTower.lean -/
section Component_SectionBoundedTower

/-!
# The refined obstruction induction with actual fixed-domain coefficients

The induction retains actual bounded holomorphic coefficient functions on
V_j, their base-only property on regular charts, and the prescribed D_q.
Independent higher-type witnesses may live on refinements. This assembly
still displays the quantitative hg premise explicitly; the next layer
must prove it from the original Taylor/Cauchy data and whole cocycle law.
-/

open scoped Topology Manifold ContDiff
open Set TopologicalSpace

namespace Ueda

noncomputable section

variable {E X J ι Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [TopologicalSpace Y] [Fintype ι] [DecidableEq ι]
  (Z : Set X) (V : J → Set X) (hV : ∀ j, IsOpen (V j))
  (T : ∀ j k, StalkOverlapPoints Z V j k → Matrix ι ι ℂ)
  (regular : J → Prop)
  (r : ∀ j, regular j → HolomorphicRetraction 𝓘(ℂ, E) (Z ∩ V j) (V j))

public theorem sigma_cast_second_eq {F : ℕ → Type} (a : Σ q, F q)
    (q : ℕ) (h : a.1 = q) : a = ⟨q, h ▸ a.2⟩ := by
  rcases a with ⟨d, P⟩
  cases h
  rfl

/-- Construct one coherent sequence of actual bounded coefficients on the
fixed V_j. No coefficient is replaced by an unrelated representative, and
no prescribed-prefix extendibility assumption is used. -/
public theorem exists_bounded_section_coefficient_tower
    (majorant : ℕ → ℝ)
    (s : LocalSystem (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T))
    (hs : InIdeal (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) s)
    (hts : HasType (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) 1 s)
    (S : ℕ → SectionSheaf Y) (W : J → Opens Y)
    (R : ∀ n, PrincipalRealization (S n) W
      (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) (n + 1))
    (hfaith : ∀ n, FaithfulPrincipalParts (S n) W
      (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) (n + 1) (R n))
    (hwitness : ∀ n, RefinedHigherTypeWitness (S n) W
      (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) s hs (n + 1) (R n))
    (hcocycle : ∀ n (x : LocalSystem (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T))
      (ht : HasType (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) (n + 1) x),
      IsCechCocycle (S n) W ((R n).discrepancyPart x ht))
    (charts : ∀ n, PolynomialSectionCharts (ι := ι) 𝓘(ℂ, E)
      (S n) W (fun j => Z ∩ V j) (n + 2))
    (lci : ∀ n, SectionLciCoefficientEvaluation 𝓘(ℂ, E) (S n) W Z V hV T
      (n + 1) s hs (R n) (charts n))
    (gBound : ∀ n, CechOne (S n) W → ℝ → Prop)
    (K D e : ℕ → ℝ) (hK : ∀ n, 0 ≤ K n) (hD : ∀ n, 0 ≤ D n)
    (he : ∀ n, 0 < e n) (hA : ∀ n, 0 ≤ majorant (n + 2))
    (hcost : ∀ n, 2 * K n * D n ≤ (e n)⁻¹)
    (hsolve : ∀ n g B, 0 ≤ B → gBound n g B → CechCoboundary (S n) W g →
      ∃ b, IsCechPrimitive (S n) W g b ∧ (charts n).Bounded b (K n * B))
    (hExt : ∀ n, DegreePolynomialExtension (ι := ι) 𝓘(ℂ, E) Z V regular r (n + 2) (D n))
    (hg : ∀ n (p : BoundedPrefixState (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T)
        (sectionCoefficientEncoding Z V hV T)
        (sectionAmbientBound 𝓘(ℂ, E) Z V regular r) majorant s hs n)
      (x : LocalSystem (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T))
      (hx : InIdeal (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) x),
      SolvesInverseMod (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) (n + 2)
        (coefficientPrefix _ (sectionCoefficientEncoding Z V hV T) p.coefficient) x s →
      ∀ ht : HasType (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) (n + 1) x,
        gBound n ((R n).discrepancyPart x ht) (2 * (e n * majorant (n + 2)))) :
    ∃ F : ∀ n, AmbientPolynomialFamily (ι := ι) 𝓘(ℂ, E) V (n + 2),
      (∀ n, (F n).Bounded (majorant (n + 2))) ∧
      (∀ n, (F n).BaseOnly 𝓘(ℂ, E) Z V regular r) ∧
      ∀ n, HasType (quotientRingCover (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T)
        (n + 1)) (n + 1)
        (canonicalJetInverse (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) (n + 1)
          (sectionCoefficientPrefix Z V hV T F n)
          (sectionCoefficientPrefix_nonlinear Z V hV T F n) s hs) := by
  let C := fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T
  let encode := sectionCoefficientEncoding (E := E) Z V hV T
  let bound := sectionAmbientBound (ι := ι) 𝓘(ℂ, E) Z V regular r
  have hext : ∀ n (x : LocalSystem C) (hx : InIdeal C x), Agree C 2 x s →
      ∀ b B, 0 ≤ B → (charts n).Bounded b B →
      ∃ F : Σ d, AmbientPolynomialFamily (ι := ι) 𝓘(ℂ, E) V d,
        ∃ hF : HomogeneousDegree C (n + 2) (encode F),
          (R n).localPart (Eval C (encode F) x)
            (eval_mem_order C (n + 2) (encode F)
              (homogeneous_degree_atLeast C _ (encode F) hF) x hx) = b ∧
          bound (n + 2) F (D n * B) := by
    intro n x hx hxs b B hB hb
    exact section_primitive_lift_at_prescribed_cost 𝓘(ℂ, E) Z V regular r
      (S n) W hV T (n + 1) (D n) (hExt n) s hs (R n) (charts n)
      (lci n) x hx hxs b B hB hb
  obtain ⟨f, _, hbound, htyped⟩ := exists_coherent_bounded_coefficients_of_refined_witnesses
    C encode bound majorant s hs hts S W R hfaith hwitness hcocycle
    (fun n => (charts n).Bounded) gBound
    (fun n => sectionAmbientBound_mono 𝓘(ℂ, E) Z V regular r (n + 2))
    K D e hK hD he hA hcost hsolve hext hg
  have hdegree (n : ℕ) : (f n).1 = n + 2 := (hbound n).1
  let F (n : ℕ) : AmbientPolynomialFamily (ι := ι) 𝓘(ℂ, E) V (n + 2) :=
    hdegree n ▸ (f n).2
  have hpack (n : ℕ) : f n = ⟨n + 2, F n⟩ := sigma_cast_second_eq (f n) _ (hdegree n)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro n
    have hb := hbound n
    rw [hpack n] at hb
    exact hb.2.1
  · intro n
    have hb := hbound n
    rw [hpack n] at hb
    exact hb.2.2
  · intro n
    obtain ⟨hP, ht⟩ := htyped n
    have hpre : (fun k : Fin n => f k.val) =
        (fun k : Fin n => (⟨k.val + 2, F k.val⟩ :
          Σ d, AmbientPolynomialFamily (ι := ι) 𝓘(ℂ, E) V d)) :=
      funext (fun k => hpack k.val)
    have hp : coefficientPrefix C encode (fun k : Fin n => f k.val) =
        sectionCoefficientPrefix Z V hV T F n := congrArg _ hpre
    convert ht using 1
    congr 1
    exact hp.symm

end

end Ueda

end Component_SectionBoundedTower

/- Component: TaylorBoundedTower.lean -/
section Component_TaylorBoundedTower

/-!
# The actual coefficient tower with the whole-cocycle bound discharged

This assembly derives the numerical discrepancy estimate, vanishing of the
current obstruction, the bounded primitive, and the coherent coefficient
tower. Original finite Taylor models are fixed before a prefix is chosen.
The raw-data interface must be supplied by restrictions of the SAME
ambient coefficient functions and ordinary Taylor/Cauchy theorems; it is
explicit here and is not yet identified with bare Conditions I--V.
-/

open scoped Topology Manifold ContDiff
open Set TopologicalSpace SiegelMajorant

namespace Ueda

noncomputable section

variable {E X J ι Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [TopologicalSpace Y] [Fintype ι] [DecidableEq ι]
  (Z : Set X) (V : J → Set X) (hV : ∀ j, IsOpen (V j))
  (T : ∀ j k, StalkOverlapPoints Z V j k → Matrix ι ι ℂ)
  (regular : J → Prop)
  (r : ∀ j, regular j → HolomorphicRetraction 𝓘(ℂ, E) (Z ∩ V j) (V j))

public theorem exists_section_coefficient_tower_from_original_taylor
    (e : ℕ → ℝ) (M R₀ η : ℝ)
    (he : ∀ n, 0 < n → 0 < e n)
    (hM : 0 ≤ M) (hR₀ : 0 ≤ R₀) (hη : 0 < η)
    (hRη : Real.sqrt (Fintype.card ι : ℝ) / η ≤ R₀)
    (s : LocalSystem (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T))
    (hs : InIdeal (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) s)
    (hts : HasType (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) 1 s)
    (S : ℕ → SectionSheaf Y) (W : J → Opens Y)
    (R : ∀ n, PrincipalRealization (S n) W
      (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) (n + 1))
    (hfaith : ∀ n, FaithfulPrincipalParts (S n) W
      (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) (n + 1) (R n))
    (hwitness : ∀ n, RefinedHigherTypeWitness (S n) W
      (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) s hs (n + 1) (R n))
    (hcocycle : ∀ n (x : LocalSystem (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T))
      (ht : HasType (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) (n + 1) x),
      IsCechCocycle (S n) W ((R n).discrepancyPart x ht))
    (charts : ∀ n, PolynomialSectionCharts (ι := ι) 𝓘(ℂ, E)
      (S n) W (fun j => Z ∩ V j) (n + 2))
    (lci : ∀ n, SectionLciCoefficientEvaluation 𝓘(ℂ, E) (S n) W Z V hV T
      (n + 1) s hs (R n) (charts n))
    (overlap : ∀ n, PolynomialOverlapCoordinates (ι := ι) (X := X) (S n) W (n + 2))
    (Tunit : J → J → X → Matrix.unitaryGroup ι ℂ)
    (star : J → Set X)
    (hsmall : ∀ j, star j ⊆ Z ∩ V j)
    (hcover : ∀ j x, x ∈ Z ∩ V j → ∃ k, x ∈ star k)
    (hsing_star : ∀ j, ¬regular j → star j = Z ∩ V j)
    (hsing_disjoint : ∀ j k, ¬regular j → ¬regular k → j ≠ k →
      Disjoint (Z ∩ V j) (Z ∩ V k))
    (hcoordinate_cocycle : ∀ n (x : LocalSystem (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T))
      (ht : HasType (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) (n + 1) x),
      (overlap n).Cocycle (fun j => Z ∩ V j) Tunit ((R n).discrepancyPart x ht))
    (K D : ℕ → ℝ) (hK : ∀ n, 0 ≤ K n) (hD : ∀ n, 0 ≤ D n)
    (hcost : ∀ n, 2 * K n * D n ≤ (e (n + 1))⁻¹)
    (hsolve : ∀ n g B, 0 ≤ B → (overlap n).Bounded (fun j => Z ∩ V j) g B → CechCoboundary (S n) W g →
      ∃ b, IsCechPrimitive (S n) W g b ∧ (charts n).Bounded b (K n * B))
    (hExt : ∀ n, DegreePolynomialExtension (ι := ι) 𝓘(ℂ, E) Z V regular r (n + 2) (D n))
    (L : ∀ n j k z, regular j → z ∈ Z ∩ V j → z ∈ star k →
      OriginalRegularTaylorModel.{0} (ι := ι) (n + 2))
    (hraw : ∀ n (p : BoundedPrefixState (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T)
        (sectionCoefficientEncoding Z V hV T)
        (sectionAmbientBound 𝓘(ℂ, E) Z V regular r) (majorantSolutionSequence e (M * R₀ ^ 2 + R₀) R₀) s hs n)
      (x : LocalSystem (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T))
      (hx : InIdeal (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) x),
      SolvesInverseMod (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) (n + 2)
        (coefficientPrefix _ (sectionCoefficientEncoding Z V hV T) p.coefficient) x s →
      ∀ ht : HasType (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) (n + 1) x,
        ∀ j k z (hj : regular j) (hzj : z ∈ Z ∩ V j) (hzk : z ∈ star k),
        ∃ data : RegularTaylorPrefixData (L n j k z hj hzj hzk) (Tunit j k z)
          (fun a : Fin n => a.val + 2)
          (fun a => majorantSolutionSequence e (M * R₀ ^ 2 + R₀) R₀ (a.val + 2)) M η,
          (overlap n).value ((R n).discrepancyPart x ht) j k z = data.principal) :
    ∃ F : ∀ n, AmbientPolynomialFamily (ι := ι) 𝓘(ℂ, E) V (n + 2),
      (∀ n, (F n).Bounded ((majorantSolutionSequence e (M * R₀ ^ 2 + R₀) R₀) (n + 2))) ∧
      (∀ n, (F n).BaseOnly 𝓘(ℂ, E) Z V regular r) ∧
      ∀ n, HasType (quotientRingCover (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T)
        (n + 1)) (n + 1)
        (canonicalJetInverse (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) (n + 1)
          (sectionCoefficientPrefix Z V hV T F n)
          (sectionCoefficientPrefix_nonlinear Z V hV T F n) s hs) := by
  let A := majorantSolutionSequence e (M * R₀ ^ 2 + R₀) R₀
  have hA (n : ℕ) : 0 ≤ A (n + 2) :=
    Theorem38.scalar_coeff_nonneg e (M * R₀ ^ 2 + R₀) R₀ he
      (add_nonneg (mul_nonneg hM (sq_nonneg R₀)) hR₀) hR₀ (n + 2)
  apply exists_bounded_section_coefficient_tower Z V hV T regular r A s hs hts
    S W R hfaith hwitness hcocycle charts lci
    (fun n => (overlap n).Bounded (fun j => Z ∩ V j))
    K D (fun n => e (n + 1)) hK hD (fun n => he (n + 1) (by omega)) hA
    hcost hsolve hExt
  intro n p x hx hxe ht
  have hex := hraw n p x hx hxe ht
  choose data hprincipal using hex
  have hb := whole_cocycle_majorant_from_original_taylor
    (n + 2) (by omega) (fun a : Fin n => a.val + 2) (fun a => A (a.val + 2))
    (fun a => by omega) (fun a => by omega)
    (overlap n) (fun j => Z ∩ V j) star regular Tunit ((R n).discrepancyPart x ht)
    (hcoordinate_cocycle n x ht) hsmall hcover hsing_star hsing_disjoint
    M R₀ η hM hR₀ hη hRη e he
    (finite_scalar_prefix_matches_majorant n e M R₀) (L n) data hprincipal
  simpa only [show n + 2 - 1 = n + 1 by omega, A] using hb

end

end Ueda

end Component_TaylorBoundedTower

/- Component: SectionLinearization.lean -/
section Component_SectionLinearization

/-!
# Actual normalized linearization from explicit local inputs

This is an assembly theorem over the actual fixed O(V_j)/point-stalk
model. It constructs the coefficient tower, proves its scalar convergence,
constructs actual holomorphic functions, and proves exact local transition
equations, ideal generation, and first-order normalization.

The local lci/coefficient-sheaf and raw Taylor interfaces remain explicit
in this theorem's signature. They must be instantiated from the accepted
classical inputs to call this a formalization of the manuscript theorem.
There is no assumed coefficient tower, no presumed current obstruction
vanishing, no supplied discrepancy bound, and no analytic realization
hypothesis. The source s, all polynomial coefficients, and final u are
actual holomorphic functions on the SAME ambient complex manifold.
-/

open scoped Topology Manifold ContDiff
open Set TopologicalSpace Filter SiegelMajorant

namespace Ueda

noncomputable section

variable {E X J ι Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [TopologicalSpace Y] [Fintype ι] [DecidableEq ι]
  (Z : Set X) (V : J → Set X) (hV : ∀ j, IsOpen (V j))
  (T : ∀ j k, StalkOverlapPoints Z V j k → Matrix ι ι ℂ)
  (regular : J → Prop)
  (r : ∀ j, regular j → HolomorphicRetraction 𝓘(ℂ, E) (Z ∩ V j) (V j))
  (s : J → X → EuclideanSpace ℂ ι)
  (hs : ∀ j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ (s j) (V j))
  (hs0 : ∀ j x, x ∈ Z ∩ V j → s j x = 0)
  (hgen : ∀ (j : J) (p : X) (hp : p ∈ Z ∩ V j),
    Ideal.span (Set.range (manifoldPointCoordinates (V j) (hV j) (s j) (hs j) p hp.2)) =
      centerStalkIdeal 𝓘(ℂ, E) Z p)
  (hnoeth : ∀ p ∈ Z, IsNoetherianRing (HolomorphicAlong 𝓘(ℂ, E) ({p} : Set X)))

local notation "sSection" => sectionPolynomialSystem Z V hV T s hs
local notation "hsSection" => sectionPolynomialSystem_inIdeal Z V hV T s hs hs0

include hgen hnoeth in
public theorem local_linearization_of_original_taylor_inputs
    (e : ℕ → ℝ) (M R₀ η : ℝ)
    (he : ∀ n, 0 < n → 0 < e n)
    (Bdiv α : ℝ) (hBdiv : 0 < Bdiv) (hα : 0 < α)
    (hpoly : ∀ n, 0 < n → (e n)⁻¹ ≤ Bdiv * (n : ℝ) ^ α)
    (hsub : ∀ p q, q < p → 0 < q → e (p - q) ≤ e p + e q)
    (hM : 0 ≤ M) (hR₀ : 0 < R₀) (hη : 0 < η)
    (hRη : Real.sqrt (Fintype.card ι : ℝ) / η ≤ R₀)
    (hts : HasType (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) 1 sSection)
    (S : ℕ → SectionSheaf Y) (W : J → Opens Y)
    (R : ∀ n, PrincipalRealization (S n) W
      (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) (n + 1))
    (hfaith : ∀ n, FaithfulPrincipalParts (S n) W
      (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) (n + 1) (R n))
    (hwitness : ∀ n, RefinedHigherTypeWitness (S n) W
      (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) sSection hsSection (n + 1) (R n))
    (hcocycle : ∀ n (x : LocalSystem (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T))
      (ht : HasType (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) (n + 1) x),
      IsCechCocycle (S n) W ((R n).discrepancyPart x ht))
    (charts : ∀ n, PolynomialSectionCharts (ι := ι) 𝓘(ℂ, E)
      (S n) W (fun j => Z ∩ V j) (n + 2))
    (lci : ∀ n, SectionLciCoefficientEvaluation 𝓘(ℂ, E) (S n) W Z V hV T
      (n + 1) sSection hsSection (R n) (charts n))
    (overlap : ∀ n, PolynomialOverlapCoordinates (ι := ι) (X := X) (S n) W (n + 2))
    (Tunit : J → J → X → Matrix.unitaryGroup ι ℂ)
    (star : J → Set X)
    (hsmall : ∀ j, star j ⊆ Z ∩ V j)
    (hcover : ∀ j x, x ∈ Z ∩ V j → ∃ k, x ∈ star k)
    (hsing_star : ∀ j, ¬regular j → star j = Z ∩ V j)
    (hsing_disjoint : ∀ j k, ¬regular j → ¬regular k → j ≠ k →
      Disjoint (Z ∩ V j) (Z ∩ V k))
    (hcoordinate_cocycle : ∀ n (x : LocalSystem (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T))
      (ht : HasType (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) (n + 1) x),
      (overlap n).Cocycle (fun j => Z ∩ V j) Tunit ((R n).discrepancyPart x ht))
    (K D : ℕ → ℝ) (hK : ∀ n, 0 ≤ K n) (hD : ∀ n, 0 ≤ D n)
    (hcost : ∀ n, 2 * K n * D n ≤ (e (n + 1))⁻¹)
    (hsolve : ∀ n g B, 0 ≤ B → (overlap n).Bounded (fun j => Z ∩ V j) g B → CechCoboundary (S n) W g →
      ∃ b, IsCechPrimitive (S n) W g b ∧ (charts n).Bounded b (K n * B))
    (hExt : ∀ n, DegreePolynomialExtension (ι := ι) 𝓘(ℂ, E) Z V regular r (n + 2) (D n))
    (L : ∀ n j k z, regular j → z ∈ Z ∩ V j → z ∈ star k →
      OriginalRegularTaylorModel.{0} (ι := ι) (n + 2))
    (hraw : ∀ n (p : BoundedPrefixState (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T)
        (sectionCoefficientEncoding Z V hV T)
        (sectionAmbientBound 𝓘(ℂ, E) Z V regular r) (majorantSolutionSequence e (M * R₀ ^ 2 + R₀) R₀) sSection hsSection n)
      (x : LocalSystem (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T))
      (hx : InIdeal (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) x),
      SolvesInverseMod (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) (n + 2)
        (coefficientPrefix _ (sectionCoefficientEncoding Z V hV T) p.coefficient) x sSection →
      ∀ ht : HasType (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) (n + 1) x,
        ∀ j k z (hj : regular j) (hzj : z ∈ Z ∩ V j) (hzk : z ∈ star k),
        ∃ data : RegularTaylorPrefixData (L n j k z hj hzj hzk) (Tunit j k z)
          (fun a : Fin n => a.val + 2)
          (fun a => majorantSolutionSequence e (M * R₀ ^ 2 + R₀) R₀ (a.val + 2)) M η,
          (overlap n).value ((R n).discrepancyPart x ht) j k z = data.principal) :
    ∃ (V' : J → Set X) (u : J → X → EuclideanSpace ℂ ι)
        (hV' : ∀ j, IsOpen (V' j)) (hZV' : ∀ j, Z ∩ V j ⊆ V' j)
        (_hV'V : ∀ j, V' j ⊆ V j)
        (hu : ∀ j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ (u j) (V' j)),
      (∀ j x, x ∈ V' j → (u j x = 0 ↔ s j x = 0)) ∧
      (∀ (j : J) (p : X) (hp : p ∈ Z ∩ V j),
        Ideal.span (Set.range (manifoldPointCoordinates (V' j) (hV' j) (u j) (hu j) p
          (hZV' j hp))) = centerStalkIdeal 𝓘(ℂ, E) Z p ∧
        ∀ i, manifoldPointCoordinates (V' j) (hV' j) (u j) (hu j) p (hZV' j hp) i -
          manifoldPointCoordinates (V j) (hV j) (s j) (hs j) p hp.2 i ∈
            centerStalkIdeal 𝓘(ℂ, E) Z p ^ 2) ∧
      ∀ (j k : J) (p : StalkOverlapPoints Z V j k),
        ∀ᶠ x in 𝓝 (p : X), (fun i => u j x i) = (T j k p).mulVec (fun i => u k x i) := by
  obtain ⟨F, hF, _hbase, ht⟩ := exists_section_coefficient_tower_from_original_taylor
    Z V hV T regular r e M R₀ η he hM hR₀.le hη hRη sSection hsSection hts
    S W R hfaith hwitness hcocycle charts lci overlap Tunit star hsmall hcover
    hsing_star hsing_disjoint hcoordinate_cocycle K D hK hD hcost hsolve hExt L hraw
  obtain ⟨ρ, hρ, hsum⟩ := Theorem38.scalar_coeff_summable e Bdiv α (M * R₀ ^ 2 + R₀) R₀
    he hpoly hsub hBdiv hα (add_pos_of_nonneg_of_pos (mul_nonneg hM (sq_nonneg R₀)) hR₀) hR₀
  have hsum' : Summable (fun n =>
      majorantSolutionSequence e (M * R₀ ^ 2 + R₀) R₀ (n + 2) * ρ ^ (n + 2)) :=
    hsum.comp_injective (fun a b h => Nat.add_right_cancel h)
  obtain ⟨V', u, B, hV', hZV', hV'V, hu, _hB, _hur, _heq, _hfac, hzero,
    _hcenter, hnewgen, hlinear⟩ := exists_defining_system_of_typed_section_coefficients
      Z V hV T F s hs hs0 hgen ρ hρ
      (fun n => majorantSolutionSequence e (M * R₀ ^ 2 + R₀) R₀ (n + 2))
      hsum' hF ht hnoeth
  exact ⟨V', u, hV', hZV', hV'V, hu, fun j x hx => (hzero j x hx).1, hnewgen, hlinear⟩

end

end Ueda

end Component_SectionLinearization

/- Component: TensorFrameNorm.lean -/
section Component_TensorFrameNorm

/-!
# The exact norm of the transported target coefficient array

This file estimates the SAME explicit `transportedRingTensor` used in the
ordinary Taylor residual formula.  Both unitary actions preserve its raw
Euclidean array norm, without a symmetry hypothesis.  For the canonical
coefficient tensor that norm is precisely the modified Fischer norm.
Consequently ordinary vector-valued Cauchy estimates apply to the retained
coefficient array with no loss depending on its homogeneous degree.
-/

namespace Ueda

open scoped BigOperators Matrix

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

public theorem transportedRingTensor_matrix_factorization (q : ℕ)
    (T S : Matrix ι ι ℂ) (a : ι → (Fin q → ι) → ℂ) (o : ι) (v : Fin q → ι) :
    transportedRingTensor q T S a o v =
      T.mulVec (fun j => (wordMatrix q S.transpose).mulVec (a j) v) o := by
  simp only [transportedRingTensor, Matrix.mulVec_apply_eq_sum,
    wordMatrix, Matrix.transpose_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro w hw
  ring

/-- Exact Hilbert tensor invariance, before any symmetrization or polynomial
reconstruction.  No tensor symmetry or degree-dependent constant is needed. -/
public theorem transportedRingTensor_energy (q : ℕ)
    (T S : Matrix.unitaryGroup ι ℂ) (a : ι → (Fin q → ι) → ℂ) :
    (∑ o, ∑ v : Fin q → ι, ‖transportedRingTensor q T.val S.val a o v‖ ^ 2) =
      ∑ o, ∑ v : Fin q → ι, ‖a o v‖ ^ 2 := by
  simp only [transportedRingTensor_matrix_factorization]
  rw [Finset.sum_comm]
  have hinput := wordMatrix_unitary q (Matrix.UnitaryGroup.transpose S)
  calc
    _ = ∑ v : Fin q → ι, ∑ o, ‖(wordMatrix q S.val.transpose).mulVec (a o) v‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro v hv
      exact unitary_mulVec_energy T _
    _ = ∑ o, ∑ v : Fin q → ι, ‖(wordMatrix q S.val.transpose).mulVec (a o) v‖ ^ 2 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro o ho
      exact unitary_mulVec_energy ⟨wordMatrix q S.val.transpose, hinput⟩ (a o)

/-- The very same target coefficient transport, as a Euclidean array. -/
@[expose] public def transportedTensorL2 (q : ℕ) (T S : Matrix ι ι ℂ)
    (a : EuclideanSpace ℂ (ι × (Fin q → ι))) :
    EuclideanSpace ℂ (ι × (Fin q → ι)) :=
  WithLp.toLp 2 (fun ov => transportedRingTensor q T S (fun j w => a (j, w)) ov.1 ov.2)

public theorem transportedTensorL2_norm (q : ℕ)
    (T S : Matrix.unitaryGroup ι ℂ) (a : EuclideanSpace ℂ (ι × (Fin q → ι))) :
    ‖transportedTensorL2 q T.val S.val a‖ = ‖a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fintype.sum_prod_type, transportedTensorL2, WithLp.ofLp_toLp]
  exact transportedRingTensor_energy q T S (fun j w => a (j, w))

/-- Exact equality with the norm of the original ambient polynomial
coefficient; this is the array to which vector-valued Cauchy is applied. -/
public theorem transported_polynomialTensor_norm (q : ℕ)
    (T S : Matrix.unitaryGroup ι ℂ) (P : ι → MvPolynomial ι ℂ) :
    ‖transportedTensorL2 q T.val S.val (polynomialTensorL2 q P)‖ =
      fischerNorm q P := by
  rw [transportedTensorL2_norm, norm_polynomialTensorL2]

/-- Actual ambient coefficient bounds pass to the transported retained
Hilbert array with exactly the same bound, uniformly in degree. -/
public theorem transported_polynomialTensor_bound (q : ℕ)
    (T S : Matrix.unitaryGroup ι ℂ) (P : ι → MvPolynomial ι ℂ)
    (A : ℝ) (h : fischerNorm q P ≤ A) :
    ‖transportedTensorL2 q T.val S.val (polynomialTensorL2 q P)‖ ≤ A := by
  rw [transported_polynomialTensor_norm]
  exact h


/-- The exact coefficient-array transport is complex linear. -/
@[expose] public def tensorFrameLinear (q : ℕ) (T S : Matrix ι ι ℂ) :
    EuclideanSpace ℂ (ι × (Fin q → ι)) →ₗ[ℂ]
      EuclideanSpace ℂ (ι × (Fin q → ι)) where
  toFun := transportedTensorL2 q T S
  map_add' a b := by
    ext ov
    simp [transportedTensorL2, transportedRingTensor, mul_add, add_mul,
      Finset.sum_add_distrib]
  map_smul' c a := by
    ext ov
    simp [transportedTensorL2, transportedRingTensor, Finset.mul_sum,
      mul_assoc, mul_left_comm]

/-- Both frame changes together are a genuine linear isometry of the raw
coefficient Hilbert space. -/
@[expose] public def tensorFrameIsometry (q : ℕ) (T S : Matrix.unitaryGroup ι ℂ) :
    EuclideanSpace ℂ (ι × (Fin q → ι)) →ₗᵢ[ℂ]
      EuclideanSpace ℂ (ι × (Fin q → ι)) where
  toLinearMap := tensorFrameLinear q T.val S.val
  norm_map' := transportedTensorL2_norm q T S

/-- Holomorphic dependence of the actual polynomial coefficients gives
holomorphic dependence of this SAME transported tensor array. -/
public theorem contDiffOn_transported_polynomialTensor
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : WithTop ℕ∞} (q : ℕ) (T S : Matrix.unitaryGroup ι ℂ)
    (P : E → ι → MvPolynomial ι ℂ) (U : Set E)
    (hP : ∀ o d, ContDiffOn ℂ n (fun p => (P p o).coeff d) U) :
    ContDiffOn ℂ n
      (fun p => transportedTensorL2 q T.val S.val (polynomialTensorL2 q (P p))) U := by
  have hTensor : ContDiffOn ℂ n (fun p => polynomialTensorL2 q (P p)) U := by
    apply (contDiffOn_piLp 2).mpr
    intro ov
    change ContDiffOn ℂ n (fun p => (P p ov.1).coeff (wordExponent ov.2) /
      ((wordExponent ov.2).multinomial : ℂ)) U
    exact (hP ov.1 (wordExponent ov.2)).div_const _
  exact (tensorFrameIsometry q T S).toContinuousLinearMap.contDiff.comp_contDiffOn hTensor






end

end Ueda

end Component_TensorFrameNorm

/- Component: OriginalCoefficientTaylor.lean -/
section Component_OriginalCoefficientTaylor

/-!
# Original Taylor data for the same chosen ambient coefficients

The remaining ordinary Taylor/Cauchy input in this file is quantified over
individual actual ambient coefficient families, before any inverse system
or type is chosen.  Target tensors are the canonical normalized tensors of
those SAME coefficient functions, not independent representatives.

The source restriction identity concerns only coefficients constant on the
regular transverse fibers.  The builder applies the recorded BaseOnly
property, derives their bounds from the bounded prefix, and proves all
inverse/type statements by restricting the actual tower equations.
-/

open scoped Topology Manifold ContDiff BigOperators
open Set Filter TopologicalSpace SiegelMajorant

namespace Ueda

open Theorem38

noncomputable section

variable {E X J ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [Fintype ι] [DecidableEq ι]

/-- The actual degree-q coefficient polynomial over the fixed section ring. -/
@[expose] public def AmbientPolynomialFamily.sectionCoefficientPolynomial
    {V : J → Set X} {q : ℕ} (F : AmbientPolynomialFamily (ι := ι) 𝓘(ℂ, E) V q)
    (hV : ∀ j, IsOpen (V j)) (j : J) (i : ι) :
    MvPolynomial ι (HolomorphicAlong 𝓘(ℂ, E) (V j)) :=
  homogeneousGermPolynomial 𝓘(ℂ, E) q (fun x => F.polynomial j x i)
    (fun d => contMDiffOn_near_subset 𝓘(ℂ, E) (hV j) (Subset.refl (V j)) _
      (F.holomorphic j i d))

public theorem AmbientPolynomialFamily.sectionCoefficientPolynomial_value
    {V : J → Set X} {q : ℕ} (F : AmbientPolynomialFamily (ι := ι) 𝓘(ℂ, E) V q)
    (hV : ∀ j, IsOpen (V j)) (j : J) (i : ι) (x : X) (hx : x ∈ V j) :
    MvPolynomial.map (holomorphicValue 𝓘(ℂ, E) x hx)
      (F.sectionCoefficientPolynomial hV j i) = F.polynomial j x i := by
  ext d
  rw [MvPolynomial.coeff_map, AmbientPolynomialFamily.sectionCoefficientPolynomial,
    homogeneousGermPolynomial_coeff]
  split_ifs with hd
  · rfl
  · rw [map_zero]
    symm
    by_contra hn
    exact hd (F.homogeneous j x i d hn)

/-- The canonical ordered tensor of the SAME actual coefficient sections.
Its multinomial normalization is the one used in the exact Fischer norm. -/
@[expose] public def AmbientPolynomialFamily.sectionTensor
    {V : J → Set X} {q : ℕ} (F : AmbientPolynomialFamily (ι := ι) 𝓘(ℂ, E) V q)
    (hV : ∀ j, IsOpen (V j)) (j : J) (o : ι) (v : Fin q → ι) :
    HolomorphicAlong 𝓘(ℂ, E) (V j) :=
  (F.sectionCoefficientPolynomial hV j o).coeff (wordExponent v) *
    holomorphicConstant 𝓘(ℂ, E) (V j) (((wordExponent v).multinomial : ℂ)⁻¹)

public theorem AmbientPolynomialFamily.sectionTensor_value
    {V : J → Set X} {q : ℕ} (F : AmbientPolynomialFamily (ι := ι) 𝓘(ℂ, E) V q)
    (hV : ∀ j, IsOpen (V j)) (j : J) (o : ι) (v : Fin q → ι)
    (x : X) (hx : x ∈ V j) :
    holomorphicValue 𝓘(ℂ, E) x hx (F.sectionTensor hV j o v) =
      polynomialTensor q (F.polynomial j x) o v := by
  have hc := congrArg (fun P : MvPolynomial ι ℂ => P.coeff (wordExponent v))
    (F.sectionCoefficientPolynomial_value hV j o x hx)
  rw [MvPolynomial.coeff_map] at hc
  rw [AmbientPolynomialFamily.sectionTensor, map_mul, hc]
  rfl

/-- The canonical tensor reconstructs the original actual coefficient
polynomial, as an identity over the section ring. -/
public theorem AmbientPolynomialFamily.sectionCoefficientPolynomial_tensor
    {V : J → Set X} {q : ℕ} (F : AmbientPolynomialFamily (ι := ι) 𝓘(ℂ, E) V q)
    (hV : ∀ j, IsOpen (V j)) (j : J) (o : ι) :
    F.sectionCoefficientPolynomial hV j o = ringTensorPolynomial q (F.sectionTensor hV j o) := by
  apply MvPolynomial.ext
  intro d
  apply holomorphic_open_section_ext 𝓘(ℂ, E) (V j) (hV j)
  intro x hx
  have ht : MvPolynomial.map (holomorphicValue 𝓘(ℂ, E) x hx)
      (ringTensorPolynomial q (F.sectionTensor hV j o)) =
        tensorPolynomial q (polynomialTensor q (F.polynomial j x) o) := by
    simp only [ringTensorPolynomial, tensorPolynomial, map_sum, MvPolynomial.map_monomial,
      F.sectionTensor_value hV j o _ x hx]
  have he := (F.sectionCoefficientPolynomial_value hV j o x hx).trans
    ((tensorPolynomial_polynomialTensor q (F.polynomial j x)
      (F.homogeneous j x) o).symm.trans ht.symm)
  simpa only [MvPolynomial.coeff_map] using congrArg (fun P : MvPolynomial ι ℂ => P.coeff d) he

private theorem polynomialValue_as_sum {R : Type*} [CommRing R]
    (p : List (R × List ι)) (x : ι → R) :
    polynomialValue p x = (p.map fun t => t.1 * wordValue x t.2).sum := by
  induction p with
  | nil => simp [polynomialValue]
  | cons t p ih => simp [polynomialValue, ih]

/-- Evaluation of a restricted word polynomial agrees with actual
multivariate polynomial evaluation, even when mapped coefficients vanish. -/
public theorem polynomialWords_mapped_eval {R Q : Type*} [CommRing R] [CommRing Q]
    (f : R →+* Q) (P : MvPolynomial ι R) (x : ι → Q) :
    polynomialValue (polyMap f (polynomialWords P)) x = MvPolynomial.eval₂Hom f x P := by
  simp [polyMap, polynomialWords, polynomialValue_as_sum, List.map_map,
    exponentWord_eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq, Finsupp.prod]

/-- Restricting the canonical section tensors gives exactly the target
coefficient polynomial used in the finite inverse equation. -/
public theorem AmbientPolynomialFamily.sectionTensor_restricted_eval
    {V : J → Set X} {q : ℕ} (F : AmbientPolynomialFamily (ι := ι) 𝓘(ℂ, E) V q)
    (Z : Set X) (hV : ∀ j, IsOpen (V j))
    (T : ∀ j k, StalkOverlapPoints Z V j k → Matrix ι ι ℂ)
    (j : J) {Q : Type*} [CommRing Q]
    (ρ : HolomorphicAlong 𝓘(ℂ, E) (V j) →+* Q) (i : ι) (x : ι → Q) :
    polynomialValue (polyMap ρ (F.toSectionPolynomial Z hV T j i)) x =
      MvPolynomial.eval x (ringTensorPolynomial q (fun v => ρ (F.sectionTensor hV j i v))) := by
  change polynomialValue (polyMap ρ (polynomialWords (F.sectionCoefficientPolynomial hV j i))) x = _
  rw [polynomialWords_mapped_eval, F.sectionCoefficientPolynomial_tensor hV j i]
  simp only [ringTensorPolynomial, map_sum, MvPolynomial.eval₂Hom_monomial,
    MvPolynomial.eval_monomial]


/-- Restriction of a base-only actual coefficient polynomial is its value
at the fixed base point. The hypothesis is coefficientwise restriction of
ordinary holomorphic functions, independent of any inverse or type. -/
public theorem AmbientPolynomialFamily.sectionPolynomial_source_eval
    {V : J → Set X} {q : ℕ} (F : AmbientPolynomialFamily (ι := ι) 𝓘(ℂ, E) V q)
    (Z : Set X) (hV : ∀ j, IsOpen (V j))
    (T : ∀ j k, StalkOverlapPoints Z V j k → Matrix ι ι ℂ)
    (j : J) (z : X) {Q : Type*} [CommRing Q]
    (ρ : HolomorphicAlong 𝓘(ℂ, E) (V j) →+* Q) (c : ℂ →+* Q)
    (hc : ∀ i α, ρ ((F.sectionCoefficientPolynomial hV j i).coeff α) =
      c ((F.polynomial j z i).coeff α)) (i : ι) (x : ι → Q) :
    polynomialValue (polyMap ρ (F.toSectionPolynomial Z hV T j i)) x =
      MvPolynomial.eval₂Hom c x (F.polynomial j z i) := by
  change polynomialValue (polyMap ρ (polynomialWords (F.sectionCoefficientPolynomial hV j i))) x = _
  rw [polynomialWords_mapped_eval]
  have hm : MvPolynomial.map ρ (F.sectionCoefficientPolynomial hV j i) =
      MvPolynomial.map c (F.polynomial j z i) := by
    apply MvPolynomial.ext
    intro α
    simpa only [MvPolynomial.coeff_map] using hc i α
  simpa only [MvPolynomial.eval_map, MvPolynomial.coe_eval₂Hom] using
    congrArg (MvPolynomial.eval x) hm

/-- Ordinary finite Taylor coefficients of the canonical tensor of one
actual ambient homogeneous polynomial. The input retains all original
normal tensor slots. It neither mentions a current inverse nor bounds a
composed polynomial or an Ueda discrepancy. -/
public structure ActualCoefficientTaylorData
    {V : J → Set X} {q N : ℕ}
    (F : AmbientPolynomialFamily (ι := ι) 𝓘(ℂ, E) V q)
    (hV : ∀ j, IsOpen (V j)) (k : J)
    (L : OriginalRegularTaylorModel.{0} (ι := ι) N)
    (T : Matrix.unitaryGroup ι ℂ)
    (ρ : HolomorphicAlong 𝓘(ℂ, E) (V k) →+* L.Ring) (B η : ℝ) where
  b : ι → (Fin q → ι) → ℂ
  G : ℕ → (ι × (Fin q → ι)) → MvPolynomial ι ℂ
  homogeneous : ∀ m, m ≤ N - q → VectorHomogeneous (m + 1) (G m)
  residual : ∀ o v,
    transportedRingTensor q (L.scalar.mapMatrix T.val)
        (L.scalar.mapMatrix (T⁻¹).val) (fun i w => ρ (F.sectionTensor hV k i w)) o v -
      L.scalar (b o v) -
      (∑ m ∈ Finset.range (N - q + 1),
        MvPolynomial.eval₂Hom L.scalar L.source (G m (o, v))) ∈
          L.ideal ^ (N - q + 1)
  cauchy : ∀ m, m ≤ N - q → ∀ α, α.degree = m + 1 →
    ‖coefficientVector (G m) α‖ ≤ B / η ^ (m + 1)

/-- Classical original-coordinate Taylor input, universal in the actual
ambient coefficient family. The original transition data and restriction
maps are fixed before any bounded prefix or inverse is selected. The
source identity applies only to coefficients with the recorded BaseOnly
property; the target input is an ordinary Hilbert-valued Cauchy estimate
for their SAME canonically normalized coefficient sections. -/
public structure OriginalCoefficientTaylorData
    (Z : Set X) (V : J → Set X) (hV : ∀ j, IsOpen (V j))
    (T : ∀ j k, StalkOverlapPoints Z V j k → Matrix ι ι ℂ)
    (regular : J → Prop)
    (r : ∀ j, regular j → HolomorphicRetraction 𝓘(ℂ, E) (Z ∩ V j) (V j))
    (s : LocalSystem (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T))
    (j k : J) (z : X) {N : ℕ}
    (L : OriginalRegularTaylorModel.{0} (ι := ι) N)
    (Tunit : Matrix.unitaryGroup ι ℂ)
    (ρ : RegularSliceRestriction (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) j k s L Tunit)
    (M η : ℝ) where
  P : ℕ → ι → MvPolynomial ι ℂ
  homogeneous : ∀ m, VectorHomogeneous (m + 2) (P m)
  transition_residual : ∀ o,
    ((L.scalar.mapMatrix Tunit.val).mulVec L.target o - L.source o) -
      (∑ m ∈ Finset.range (N + 1), MvPolynomial.eval₂Hom L.scalar L.source (P m o)) ∈
        L.ideal ^ (N + 1)
  transition_cauchy : ∀ m α, α.degree = m + 2 →
    ‖coefficientVector (P m) α‖ ≤ M / η ^ (m + 2)
  source_coefficient : ∀ {q : ℕ} (F : AmbientPolynomialFamily (ι := ι) 𝓘(ℂ, E) V q),
    F.BaseOnly 𝓘(ℂ, E) Z V regular r → ∀ i α,
      ρ.left ((F.sectionCoefficientPolynomial hV j i).coeff α) =
        L.scalar ((F.polynomial j z i).coeff α)
  target : ∀ {q : ℕ} (F : AmbientPolynomialFamily (ι := ι) 𝓘(ℂ, E) V q),
    2 ≤ q → q < N → ∀ B : ℝ, 0 ≤ B → F.Bounded B →
      ActualCoefficientTaylorData F hV k L Tunit ρ.right B η


/-- Apply the universal ordinary coefficient input to a bounded prefix of
actual ambient functions. Every source H bound comes from `p.bounded`;
the target tensor is defined from the SAME chosen coefficient. Restricting
the actual inverse/type equations proves all current-system fields. -/
public theorem OriginalCoefficientTaylorData.prefix_data
    {Z : Set X} {V : J → Set X} {hV : ∀ j, IsOpen (V j)}
    {T : ∀ j k, StalkOverlapPoints Z V j k → Matrix ι ι ℂ}
    {regular : J → Prop}
    {r : ∀ j, regular j → HolomorphicRetraction 𝓘(ℂ, E) (Z ∩ V j) (V j)}
    {s : LocalSystem (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T)}
    {n : ℕ} {j k : J} {z : X}
    {L : OriginalRegularTaylorModel.{0} (ι := ι) (n + 2)}
    {Tunit : Matrix.unitaryGroup ι ℂ}
    {ρ : RegularSliceRestriction (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) j k s L Tunit}
    {M η : ℝ}
    (raw : OriginalCoefficientTaylorData Z V hV T regular r s j k z L Tunit ρ M η)
    (hz : z ∈ V j) (A : ℕ → ℝ) (hA : ∀ l, 0 ≤ A (l + 2))
    (hs : InIdeal (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) s)
    (p : BoundedPrefixState (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T)
      (sectionCoefficientEncoding Z V hV T)
      (sectionAmbientBound 𝓘(ℂ, E) Z V regular r) A s hs n)
    (x : LocalSystem (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T))
    (hx : InIdeal (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) x)
    (hxe : SolvesInverseMod (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) (n + 2)
      (coefficientPrefix _ (sectionCoefficientEncoding Z V hV T) p.coefficient) x s)
    (ht : HasType (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) (n + 1) x) :
    ∃ data : RegularTaylorPrefixData L Tunit (fun a : Fin n => a.val + 2)
        (fun a => A (a.val + 2)) M η,
      ρ.principal x = data.principal := by
  let C := fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T
  let encode := sectionCoefficientEncoding (E := E) Z V hV T
  have hdegree (l : Fin n) : (p.coefficient l).1 = l.val + 2 := (p.bounded l).1
  let F (l : Fin n) : AmbientPolynomialFamily (ι := ι) 𝓘(ℂ, E) V (l.val + 2) :=
    hdegree l ▸ (p.coefficient l).2
  have hpack (l : Fin n) : p.coefficient l = ⟨l.val + 2, F l⟩ :=
    sigma_cast_second_eq (p.coefficient l) _ (hdegree l)
  have hFbound (l : Fin n) : (F l).Bounded (A (l.val + 2)) := by
    have hb := p.bounded l
    rw [hpack l] at hb
    exact hb.2.1
  have hFbase (l : Fin n) : (F l).BaseOnly 𝓘(ℂ, E) Z V regular r := by
    have hb := p.bounded l
    rw [hpack l] at hb
    exact hb.2.2
  let H (l : Fin n) : ι → MvPolynomial ι ℂ := (F l).polynomial j z
  let a (l : Fin n) (o : ι) (v : Fin (l.val + 2) → ι) : L.Ring :=
    ρ.right ((F l).sectionTensor hV k o v)
  let taylor (l : Fin n) : ActualCoefficientTaylorData (F l) hV k L Tunit
      ρ.right (A (l.val + 2)) η :=
    raw.target (F l) (by omega) (by omega) _ (hA l.val) (hFbound l)
  have hsource : ∀ i y,
      polynomialValue (polyMap ρ.left (coefficientPrefix C encode p.coefficient j i)) y =
        MvPolynomial.eval₂Hom L.scalar y (∑ l, H l i) := by
    apply source_prefix_presentation_of_coefficients C encode p.coefficient j ρ.left L.scalar H
    intro l i y
    rw [hpack l]
    exact (F l).sectionPolynomial_source_eval Z hV T j z ρ.left L.scalar
      (raw.source_coefficient (F l) (hFbase l)) i y
  have htarget : ∀ i y,
      polynomialValue (polyMap ρ.right (coefficientPrefix C encode p.coefficient k i)) y =
        MvPolynomial.eval y (ringTensorPrefix (fun l : Fin n => l.val + 2) a i) := by
    apply target_prefix_presentation_of_coefficients C encode p.coefficient k ρ.right
      (fun l : Fin n => l.val + 2) a
    intro l i y
    rw [hpack l]
    exact (F l).sectionTensor_restricted_eval Z hV T k ρ.right i y
  let data := RegularTaylorPrefixData.of_restricted_prefix ρ (by omega)
    (coefficientPrefix C encode p.coefficient) x hx hxe
    (by simpa only [show n + 2 - 1 = n + 1 by omega] using ht)
    (fun l : Fin n => l.val + 2) (fun l => A (l.val + 2)) M η
    H (fun l => (F l).homogeneous j z) (fun l => hFbound l j z hz)
    raw.P raw.homogeneous a (fun l => (taylor l).b) (fun l => (taylor l).G)
    (fun l => (taylor l).homogeneous) hsource htarget raw.transition_residual
    (fun l => (taylor l).residual) raw.transition_cauchy (fun l => (taylor l).cauchy)
  exact ⟨data, ρ.principal_eq_data x data rfl rfl⟩


/-- Discharge the whole `hraw` factory of `TaylorBoundedTower` from fixed
original restriction maps and universal Taylor data for individual actual
coefficients. The remaining point-principal compatibility is the ordinary
geometric identification of the coefficient-sheaf frame with the original
normal Taylor frame; it contains no estimate and no chosen-prefix data. -/
public theorem original_coefficient_taylor_builds_raw
    {Y : Type} [TopologicalSpace Y]
    (Z : Set X) (V : J → Set X) (hV : ∀ j, IsOpen (V j))
    (T : ∀ j k, StalkOverlapPoints Z V j k → Matrix ι ι ℂ)
    (regular : J → Prop)
    (r : ∀ j, regular j → HolomorphicRetraction 𝓘(ℂ, E) (Z ∩ V j) (V j))
    (A : ℕ → ℝ) (hA : ∀ l, 0 ≤ A (l + 2))
    (s : LocalSystem (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T))
    (hs : InIdeal (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) s)
    (S : ℕ → SectionSheaf Y) (W : J → Opens Y)
    (R : ∀ n, PrincipalRealization (S n) W
      (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) (n + 1))
    (overlap : ∀ n, PolynomialOverlapCoordinates (ι := ι) (X := X) (S n) W (n + 2))
    (Tunit : J → J → X → Matrix.unitaryGroup ι ℂ) (star : J → Set X)
    (M η : ℝ)
    (L : ∀ n j k z, regular j → z ∈ Z ∩ V j → z ∈ star k →
      OriginalRegularTaylorModel.{0} (ι := ι) (n + 2))
    (ρ : ∀ n j k z (hj : regular j) (hzj : z ∈ Z ∩ V j) (hzk : z ∈ star k),
      RegularSliceRestriction (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) j k s
        (L n j k z hj hzj hzk) (Tunit j k z))
    (raw : ∀ n j k z (hj : regular j) (hzj : z ∈ Z ∩ V j) (hzk : z ∈ star k),
      OriginalCoefficientTaylorData Z V hV T regular r s j k z
        (L n j k z hj hzj hzk) (Tunit j k z) (ρ n j k z hj hzj hzk) M η)
    (hprincipal : ∀ n (x : LocalSystem (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T))
      (ht : HasType (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) (n + 1) x),
      ∀ j k z (hj : regular j) (hzj : z ∈ Z ∩ V j) (hzk : z ∈ star k),
        (overlap n).value ((R n).discrepancyPart x ht) j k z =
          (ρ n j k z hj hzj hzk).principal x) :
    ∀ n (p : BoundedPrefixState (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T)
        (sectionCoefficientEncoding Z V hV T)
        (sectionAmbientBound 𝓘(ℂ, E) Z V regular r) A s hs n)
      (x : LocalSystem (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T))
      (hx : InIdeal (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) x),
      SolvesInverseMod (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) (n + 2)
        (coefficientPrefix _ (sectionCoefficientEncoding Z V hV T) p.coefficient) x s →
      ∀ ht : HasType (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) (n + 1) x,
        ∀ j k z (hj : regular j) (hzj : z ∈ Z ∩ V j) (hzk : z ∈ star k),
        ∃ data : RegularTaylorPrefixData (L n j k z hj hzj hzk) (Tunit j k z)
          (fun a : Fin n => a.val + 2) (fun a => A (a.val + 2)) M η,
          (overlap n).value ((R n).discrepancyPart x ht) j k z = data.principal := by
  intro n p x hx hxe ht j k z hj hzj hzk
  obtain ⟨data, hdata⟩ := (raw n j k z hj hzj hzk).prefix_data hzj.2 A hA hs p x hx hxe ht
  exact ⟨data, (hprincipal n x ht j k z hj hzj hzk).trans hdata⟩

end

end Ueda

end Component_OriginalCoefficientTaylor

/- Component: FiniteTransitionRealization.lean -/
section Component_FiniteTransitionRealization

/-!
# Actual locally constant transitions on a finite shrunk cover

A center transition is extended only near a compact overlap core.  It has
finite image there; the compact fibers have pairwise disjoint open
neighborhoods.  These neighborhoods are chosen inside both the local
equation neighborhoods and the relative center fibers.  A simultaneous
finite shrinking then puts every new overlap inside the constructed domain.
No global transition extension is assumed.
-/

open scoped Topology BigOperators
open Set Filter

namespace Ueda

universe u v

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

noncomputable section

variable {X J : Type u} {M : Type v} [TopologicalSpace X] [T2Space X]

/-- Extend a locally constant center function near a compact subset,
retaining any actual local property supplied near each center point.
The extension also agrees with the original function on every center
point in its new domain, not just on the compact core. -/
public theorem locallyConstant_extension_near_compact [Nonempty M]
    (S K : Set X) (hK : IsCompact K) (hKS : K ⊆ S)
    (f : S → M) (hf : IsLocallyConstant f)
    (P : M → X → Prop) (hP : ∀ p : S, ∀ᶠ x in 𝓝 (p : X), P (f p) x) :
    ∃ (N : Set X) (g : X → M), IsOpen N ∧ K ⊆ N ∧
      IsLocallyConstant (fun x : N => g x) ∧
      (∀ (x : X) (hxS : x ∈ S), x ∈ N → g x = f ⟨x, hxS⟩) ∧
      ∀ x ∈ N, P (g x) x := by
  classical
  let fK : K → M := fun p => f ⟨p, hKS p.property⟩
  have hfK : IsLocallyConstant fK :=
    hf.comp_continuous (continuous_subtypeVal.subtype_mk (fun p => hKS p.property))
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hfinite : (Set.range fK).Finite := hfK.range_finite
  let A := Set.range fK
  letI : Fintype A := hfinite.fintype
  let L : A → Set X := fun a => Subtype.val '' {p : K | fK p = a.val}
  have hLc (a : A) : IsCompact (L a) :=
    (hfK.isClosed_fiber a.val).isCompact.image continuous_subtypeVal
  have hLS (a : A) : L a ⊆ S := by
    rintro x ⟨p, _, rfl⟩
    exact hKS p.property
  have hLf (a : A) (x : X) (hx : x ∈ L a) : f ⟨x, hLS a hx⟩ = a.val := by
    obtain ⟨p, hp, rfl⟩ := hx
    exact hp
  have hcoverK : K ⊆ ⋃ a, L a := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨fK ⟨x, hx⟩, mem_range_self _⟩, ⟨x, hx⟩, rfl, rfl⟩
  have hlocal (a : A) : ∃ O : Set X, IsOpen O ∧ L a ⊆ O ∧
      (∀ x ∈ O, P a.val x) ∧
      ∀ (x : X) (hxS : x ∈ S), x ∈ O → f ⟨x, hxS⟩ = a.val := by
    obtain ⟨W, hWo, hWpre⟩ := isOpen_induced_iff.mp (hf.isOpen_fiber a.val)
    have he : ∀ᶠ x in 𝓝ˢ (L a), P a.val x := by
      rw [eventually_nhdsSet_iff_forall]
      intro x hx
      rw [← hLf a x hx]
      exact hP ⟨x, hLS a hx⟩
    obtain ⟨O, hOo, hLO, hOP⟩ := eventually_nhdsSet_iff_exists.mp he
    refine ⟨O ∩ W, hOo.inter hWo, ?_, fun x hx => hOP x hx.1, ?_⟩
    · intro x hx
      refine ⟨hLO hx, ?_⟩
      exact (Set.ext_iff.mp hWpre ⟨x, hLS a hx⟩).mpr (hLf a x hx)
    · intro x hxS hx
      exact (Set.ext_iff.mp hWpre ⟨x, hxS⟩).mp hx.2
  choose O hOo hLO hOP hOf using hlocal
  let W : A → A → Set X := fun a b => if a = b then Set.univ else ∅
  have hWo (a b : A) : IsOpen (W a b) := by
    by_cases hab : a = b <;> simp [W, hab]
  have hLW (a b : A) : L a ∩ L b ⊆ W a b := by
    intro x hx
    have heq : a = b := Subtype.ext ((hLf a x hx.1).symm.trans (hLf b x hx.2))
    simp [W, heq]
  obtain ⟨V, hVo, hLV, hVO, hVW⟩ :=
    SiegelMajorant.Theorem38.finite_neighborhood_shrink L O W hLc hOo hLO hWo hLW
  let N : Set X := ⋃ a, V a
  let g : X → M := fun x => if h : ∃ a, x ∈ V a then (Classical.choose h).val
    else Classical.choice (inferInstance : Nonempty M)
  have hgeq (a : A) (x : X) (hx : x ∈ V a) : g x = a.val := by
    have hex : ∃ a, x ∈ V a := ⟨a, hx⟩
    have heq : Classical.choose hex = a := by
      by_contra hne
      have hm := hVW (Classical.choose hex) a ⟨Classical.choose_spec hex, hx⟩
      simpa [W, hne] using hm
    simp only [g, dite_eq_left hex, heq]
  refine ⟨N, g, isOpen_iUnion hVo, hcoverK.trans (iUnion_mono hLV), ?_, ?_, ?_⟩
  · apply (IsLocallyConstant.iff_exists_open _).mpr
    intro x
    obtain ⟨a, ha⟩ := mem_iUnion.mp x.property
    refine ⟨Subtype.val ⁻¹' V a, (hVo a).preimage continuous_subtypeVal, ha, ?_⟩
    intro y hy
    exact (hgeq a y hy).trans (hgeq a x ha).symm
  · intro x hxS hxN
    obtain ⟨a, ha⟩ := mem_iUnion.mp hxN
    exact (hgeq a x ha).trans (hOf a x hxS (hVO a ha)).symm
  · intro x hxN
    obtain ⟨a, ha⟩ := mem_iUnion.mp hxN
    rw [hgeq a x ha]
    exact hOP a x (hVO a ha)

/-- Actual locally constant transition matrices exist on a finite smaller
open cover and satisfy the actual coordinate equations everywhere on its
overlaps.  They agree with the prescribed transitions at every remaining
center point.  Their values are values of the original center transitions,
so any pointwise matrix property, such as unitarity, is retained. -/
public theorem finite_cover_locally_constant_transitions
    {ι : Type*} [Fintype J] [Fintype ι]
    (Z : Set X) (hZ : IsCompact Z)
    (U : J → Set X) (hU : ∀ j, IsOpen (U j)) (hcover : Z ⊆ ⋃ j, U j)
    (T : ∀ (j k : J), StalkOverlapPoints Z U j k → Matrix ι ι ℂ)
    (hT : ∀ (j k : J), IsLocallyConstant (T j k))
    (u : J → X → ι → ℂ)
    (heq : ∀ (j k : J) (p : StalkOverlapPoints Z U j k),
      ∀ᶠ x in 𝓝 (p : X), u j x = (T j k p).mulVec (u k x)) :
    ∃ (V : J → Set X) (T' : J → J → X → Matrix ι ι ℂ),
      (∀ j, IsOpen (V j)) ∧ (∀ j, V j ⊆ U j) ∧ Z ⊆ ⋃ j, V j ∧
      (∀ j k, IsLocallyConstant (fun x : ↥(V j ∩ V k) => T' j k x)) ∧
      (∀ j k x, x ∈ V j ∩ V k → T' j k x ∈ Set.range (T j k)) ∧
      (∀ (j k : J) (p : StalkOverlapPoints Z U j k),
        (p : X) ∈ V j ∩ V k → T' j k (p : X) = T j k p) ∧
      ∀ j k x, x ∈ V j ∩ V k → u j x = (T' j k x).mulVec (u k x) := by
  classical
  obtain ⟨L, hL, hLU, hZL⟩ := hZ.finite_compact_cover Finset.univ U
    (fun j _ => hU j) (by simpa only [Finset.mem_univ, iUnion_true] using hcover)
  have hcoverL : Z ⊆ ⋃ j, L j := by
    rw [hZL]
    simp only [Finset.mem_univ, iUnion_true, subset_refl]
  have hLZ (j : J) : L j ⊆ Z := by
    rw [hZL]
    exact subset_iUnion_of_subset j (subset_iUnion_of_subset (Finset.mem_univ j) subset_rfl)
  have hex (j k : J) : ∃ (N : Set X) (g : X → Matrix ι ι ℂ),
      IsOpen N ∧ L j ∩ L k ⊆ N ∧
      IsLocallyConstant (fun x : N => g x) ∧
      (∀ (x : X) (hxS : x ∈ Z ∩ (U j ∩ U k)), x ∈ N → g x = T j k ⟨x, hxS⟩) ∧
      ∀ x ∈ N, g x ∈ Set.range (T j k) ∧ u j x = (g x).mulVec (u k x) := by
    apply locallyConstant_extension_near_compact
      (Z ∩ (U j ∩ U k)) (L j ∩ L k) ((hL j).inter (hL k))
      (fun x hx => ⟨hLZ j hx.1, hLU j hx.1, hLU k hx.2⟩) (T j k) (hT j k)
      (fun M x => M ∈ Set.range (T j k) ∧ u j x = M.mulVec (u k x))
    intro p
    exact (heq j k p).mono (fun _ hx => ⟨mem_range_self p, hx⟩)
  choose N T' hNo hLN hloc hmatch hprop using hex
  obtain ⟨V, hVo, _, hVU, hVN, hcoverV⟩ :=
    SiegelMajorant.Theorem38.finite_compact_cover_shrink Z L U N
      hcoverL hL hU hLU hNo hLN
  refine ⟨V, T', hVo, hVU, hcoverV, ?_, ?_, ?_, ?_⟩
  · intro j k
    exact (hloc j k).comp_continuous
      (continuous_subtypeVal.subtype_mk (fun x => hVN j k x.property))
  · intro j k x hx
    exact (hprop j k x (hVN j k hx)).1
  · intro j k p hp
    exact hmatch j k p p.property (hVN j k hp)
  · intro j k x hx
    exact (hprop j k x (hVN j k hx)).2

/-- The elementary three-set version of compact neighborhood shrinking.
It is obtained by applying the proved two-set lemma twice. -/
public theorem open_triple_shrink {L K C W : Set X}
    (hL : IsCompact L) (hK : IsCompact K) (hC : IsCompact C)
    (hW : IsOpen W) (hLKC : L ∩ K ∩ C ⊆ W) :
    ∃ A B D : Set X, IsOpen A ∧ IsOpen B ∧ IsOpen D ∧
      L ⊆ A ∧ K ⊆ B ∧ C ⊆ D ∧ A ∩ B ∩ D ⊆ W := by
  obtain ⟨N, D, hNo, hDo, hLKN, hCD, hNDW⟩ :=
    SiegelMajorant.Theorem38.open_pair_shrink (hL.inter hK) hC hW hLKC
  obtain ⟨A, B, hAo, hBo, hLA, hKB, hABN⟩ :=
    SiegelMajorant.Theorem38.open_pair_shrink hL hK hNo hLKN
  exact ⟨A, B, D, hAo, hBo, hDo, hLA, hKB, hCD,
    fun x hx => hNDW ⟨hABN hx.1, hx.2⟩⟩

/-- Simultaneously enforce finitely many germwise triple relations on
actual triple overlaps, retaining a finite open cover of the center. -/
public theorem finite_open_gluing_of_eventual_triple_properties [Fintype J]
    (Z : Set X) (hZ : IsCompact Z)
    (U : J → Set X) (hU : ∀ j, IsOpen (U j)) (hcover : Z ⊆ ⋃ j, U j)
    (P : J → J → J → X → Prop)
    (hP : ∀ j k l, ∀ᶠ x in 𝓝ˢ (Z ∩ (U j ∩ U k ∩ U l)), P j k l x) :
    ∃ V : J → Set X, (∀ j, IsOpen (V j)) ∧
      (∀ j, V j ⊆ U j) ∧ Z ⊆ ⋃ j, V j ∧
      ∀ j k l x, x ∈ V j ∩ V k ∩ V l → P j k l x := by
  classical
  obtain ⟨L, hL, hLU, hZL⟩ := hZ.finite_compact_cover Finset.univ U
    (fun j _ => hU j) (by simpa only [Finset.mem_univ, iUnion_true] using hcover)
  have hcoverL : Z ⊆ ⋃ j, L j := by
    rw [hZL]
    simp only [Finset.mem_univ, iUnion_true, subset_refl]
  have hLZ (j : J) : L j ⊆ Z := by
    rw [hZL]
    exact subset_iUnion_of_subset j (subset_iUnion_of_subset (Finset.mem_univ j) subset_rfl)
  choose W hWo hZW hWP using
    (fun j k l => eventually_nhdsSet_iff_exists.mp (hP j k l))
  have hLW (j k l : J) : L j ∩ L k ∩ L l ⊆ W j k l := by
    intro x hx
    exact hZW j k l ⟨hLZ j hx.1.1, ⟨hLU j hx.1.1, hLU k hx.1.2⟩, hLU l hx.2⟩
  choose A B C hAo hBo hCo hLA hLB hLC hABC using
    (fun j k l => open_triple_shrink (hL j) (hL k) (hL l) (hWo j k l) (hLW j k l))
  let V : J → Set X := fun i => U i ∩
    ((⋂ j, ⋂ k, A i j k) ∩ ((⋂ j, ⋂ k, B j i k) ∩ (⋂ j, ⋂ k, C j k i)))
  have hVo (i : J) : IsOpen (V i) :=
    (hU i).inter ((isOpen_iInter_of_finite (fun j => isOpen_iInter_of_finite (hAo i j))).inter
      ((isOpen_iInter_of_finite (fun j => isOpen_iInter_of_finite (fun k => hBo j i k))).inter
        (isOpen_iInter_of_finite (fun j => isOpen_iInter_of_finite (fun k => hCo j k i)))))
  have hLV (i : J) : L i ⊆ V i := by
    intro x hx
    exact ⟨hLU i hx, mem_iInter.mpr (fun j => mem_iInter.mpr (fun k => hLA i j k hx)),
      mem_iInter.mpr (fun j => mem_iInter.mpr (fun k => hLB j i k hx)),
      mem_iInter.mpr (fun j => mem_iInter.mpr (fun k => hLC j k i hx))⟩
  refine ⟨V, hVo, fun _ _ hx => hx.1, hcoverL.trans (iUnion_mono hLV), ?_⟩
  intro i j k x hx
  have hxi := hx.1.1
  have hxj := hx.1.2
  have hxk := hx.2
  exact hWP i j k x (hABC i j k
    ⟨⟨mem_iInter.mp (mem_iInter.mp hxi.2.1 j) k,
        mem_iInter.mp (mem_iInter.mp hxj.2.2.1 i) k⟩,
      mem_iInter.mp (mem_iInter.mp hxk.2.2.2 i) j⟩)

/-- A locally constant function on an open set is actually constant on
an ambient neighborhood of each point of that set. -/
public theorem locallyConstant_on_open_eventually_eq
    (V : Set X) (hV : IsOpen V) (f : X → M)
    (hf : IsLocallyConstant (fun x : V => f x)) (p : X) (hp : p ∈ V) :
    ∀ᶠ x in 𝓝 p, f x = f p := by
  rw [← hV.isOpenEmbedding_subtypeVal.map_nhds_eq (⟨p, hp⟩ : V)]
  exact hf.eventually_eq ⟨p, hp⟩

/-- If the original locally constant center transitions satisfy the
identity and cocycle laws, the actual extensions can be chosen to satisfy
those laws on the whole new overlaps, as well as the actual coordinate
equations.  A second finite shrinking enforces the triple cocycle laws. -/
public theorem finite_cover_coherent_locally_constant_transitions
    {ι : Type*} [Fintype J] [Fintype ι] [DecidableEq ι]
    (Z : Set X) (hZ : IsCompact Z)
    (U : J → Set X) (hU : ∀ j, IsOpen (U j)) (hcover : Z ⊆ ⋃ j, U j)
    (T : ∀ (j k : J), StalkOverlapPoints Z U j k → Matrix ι ι ℂ)
    (hT : ∀ j k, IsLocallyConstant (T j k))
    (hdiag : ∀ (j : J) (p : StalkOverlapPoints Z U j j), T j j p = 1)
    (hcocycle : ∀ (j k l : J) (p : X) (hp : p ∈ Z ∩ (U j ∩ U k ∩ U l)),
      T j k ⟨p, hp.1, hp.2.1.1, hp.2.1.2⟩ *
        T k l ⟨p, hp.1, hp.2.1.2, hp.2.2⟩ = T j l ⟨p, hp.1, hp.2.1.1, hp.2.2⟩)
    (u : J → X → ι → ℂ)
    (heq : ∀ (j k : J) (p : StalkOverlapPoints Z U j k),
      ∀ᶠ x in 𝓝 (p : X), u j x = (T j k p).mulVec (u k x)) :
    ∃ (V : J → Set X) (T' : J → J → X → Matrix ι ι ℂ),
      (∀ j, IsOpen (V j)) ∧ (∀ j, V j ⊆ U j) ∧ Z ⊆ ⋃ j, V j ∧
      (∀ j k, IsLocallyConstant (fun x : ↥(V j ∩ V k) => T' j k x)) ∧
      (∀ j k x, x ∈ V j ∩ V k → T' j k x ∈ Set.range (T j k)) ∧
      (∀ (j k : J) (p : StalkOverlapPoints Z U j k),
        (p : X) ∈ V j ∩ V k → T' j k (p : X) = T j k p) ∧
      (∀ j k x, x ∈ V j ∩ V k → u j x = (T' j k x).mulVec (u k x)) ∧
      (∀ j x, x ∈ V j → T' j j x = 1) ∧
      ∀ j k l x, x ∈ V j ∩ V k ∩ V l → T' j k x * T' k l x = T' j l x := by
  obtain ⟨V₀, T', hV₀, hV₀U, hcover₀, hloc, hrange, hmatch, heq₀⟩ :=
    finite_cover_locally_constant_transitions Z hZ U hU hcover T hT u heq
  have hP (j k l : J) : ∀ᶠ x in 𝓝ˢ (Z ∩ (V₀ j ∩ V₀ k ∩ V₀ l)),
      T' j k x * T' k l x = T' j l x := by
    rw [eventually_nhdsSet_iff_forall]
    intro p hp
    have hjk := locallyConstant_on_open_eventually_eq (V₀ j ∩ V₀ k)
      ((hV₀ j).inter (hV₀ k)) (T' j k) (hloc j k) p ⟨hp.2.1.1, hp.2.1.2⟩
    have hkl := locallyConstant_on_open_eventually_eq (V₀ k ∩ V₀ l)
      ((hV₀ k).inter (hV₀ l)) (T' k l) (hloc k l) p ⟨hp.2.1.2, hp.2.2⟩
    have hjl := locallyConstant_on_open_eventually_eq (V₀ j ∩ V₀ l)
      ((hV₀ j).inter (hV₀ l)) (T' j l) (hloc j l) p ⟨hp.2.1.1, hp.2.2⟩
    have hjU := hV₀U j hp.2.1.1
    have hkU := hV₀U k hp.2.1.2
    have hlU := hV₀U l hp.2.2
    have hpc : T' j k p * T' k l p = T' j l p := by
      rw [hmatch j k ⟨p, hp.1, hjU, hkU⟩ ⟨hp.2.1.1, hp.2.1.2⟩,
        hmatch k l ⟨p, hp.1, hkU, hlU⟩ ⟨hp.2.1.2, hp.2.2⟩,
        hmatch j l ⟨p, hp.1, hjU, hlU⟩ ⟨hp.2.1.1, hp.2.2⟩]
      exact hcocycle j k l p ⟨hp.1, ⟨hjU, hkU⟩, hlU⟩
    filter_upwards [hjk, hkl, hjl] with x hxjk hxkl hxjl
    rw [hxjk, hxkl, hxjl]
    exact hpc
  obtain ⟨V, hV, hVV₀, hcoverV, hcocycleV⟩ :=
    finite_open_gluing_of_eventual_triple_properties Z hZ V₀ hV₀ hcover₀
      (fun j k l x => T' j k x * T' k l x = T' j l x) hP
  refine ⟨V, T', hV, fun j => (hVV₀ j).trans (hV₀U j), hcoverV, ?_, ?_, ?_, ?_, ?_, hcocycleV⟩
  · intro j k
    exact (hloc j k).comp_continuous
      (continuous_subtypeVal.subtype_mk (fun x => ⟨hVV₀ j x.property.1, hVV₀ k x.property.2⟩))
  · intro j k x hx
    exact hrange j k x ⟨hVV₀ j hx.1, hVV₀ k hx.2⟩
  · intro j k p hp
    exact hmatch j k p ⟨hVV₀ j hp.1, hVV₀ k hp.2⟩
  · intro j k x hx
    exact heq₀ j k x ⟨hVV₀ j hx.1, hVV₀ k hx.2⟩
  · intro j x hx
    obtain ⟨p, hp⟩ := hrange j j x ⟨hVV₀ j hx, hVV₀ j hx⟩
    exact hp.symm.trans (hdiag j p)

end

end Ueda

end Component_FiniteTransitionRealization

/- Component: GeometricLinearizationConclusion.lean -/
section Component_GeometricLinearizationConclusion

/-!
# Actual holomorphic defining systems on a finite linearized cover

This final helper takes the already constructed actual local functions and
their genuine center-ideal framing.  The center transition functions are
extended by proved finite compact-fiber separation and finite shrinking.
Intersecting that cover with the analytic domains preserves the center
cover and all ideal, holomorphicity, equation, and transition conclusions.
-/

open scoped Topology Manifold ContDiff BigOperators
open Set Filter

namespace Ueda

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

noncomputable section

variable {E X J ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ, E) ∞ X] [Fintype J] [Fintype ι] [DecidableEq ι]

/-- The actual finite-cover conclusion from the local analytic
normalization.  The output matrices are locally constant, agree with the
given center transitions, obey identity and cocycle laws, and take values
from the original transition ranges.  In particular any supplied pointwise
unitarity of the original transitions is retained without a new estimate.

The transition extension and the finite shrinking are constructed here.
The local defining-ideal and framing statements are passed explicitly as
the previously proved analytic conclusion. -/
public theorem finite_geometric_linearization_of_local_system
    (Z : Set X) (hZ : IsCompact Z)
    (U : J → Set X) (hU : ∀ j, IsOpen (U j)) (hcover : Z ⊆ ⋃ j, U j)
    (T : ∀ (j k : J), StalkOverlapPoints Z U j k → Matrix ι ι ℂ)
    (hT : ∀ j k, IsLocallyConstant (T j k))
    (hdiag : ∀ (j : J) (p : StalkOverlapPoints Z U j j), T j j p = 1)
    (hcocycle : ∀ (j k l : J) (p : X) (hp : p ∈ Z ∩ (U j ∩ U k ∩ U l)),
      T j k ⟨p, hp.1, hp.2.1.1, hp.2.1.2⟩ *
        T k l ⟨p, hp.1, hp.2.1.2, hp.2.2⟩ = T j l ⟨p, hp.1, hp.2.1.1, hp.2.2⟩)
    (s : J → X → EuclideanSpace ℂ ι)
    (hs : ∀ j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ (s j) (U j))
    (Va : J → Set X) (hVa : ∀ j, IsOpen (Va j)) (hZVa : ∀ j, Z ∩ U j ⊆ Va j)
    (u : J → X → EuclideanSpace ℂ ι)
    (hu : ∀ j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ (u j) (Va j))
    (hframe : ∀ (j : J) (p : X) (hp : p ∈ Z ∩ U j),
      Ideal.span (Set.range (manifoldPointCoordinates (Va j) (hVa j) (u j) (hu j) p (hZVa j hp))) =
        centerStalkIdeal 𝓘(ℂ, E) Z p ∧
      ∀ i, manifoldPointCoordinates (Va j) (hVa j) (u j) (hu j) p (hZVa j hp) i -
        manifoldPointCoordinates (U j) (hU j) (s j) (hs j) p hp.2 i ∈
          centerStalkIdeal 𝓘(ℂ, E) Z p ^ 2)
    (heq : ∀ (j k : J) (p : StalkOverlapPoints Z U j k),
      ∀ᶠ x in 𝓝 (p : X), (fun i => u j x i) = (T j k p).mulVec (fun i => u k x i)) :
    ∃ (W : J → Set X) (T' : J → J → X → Matrix ι ι ℂ)
        (hW : ∀ j, IsOpen (W j)) (hWU : ∀ j, W j ⊆ U j)
        (huW : ∀ j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ (u j) (W j)),
      Z ⊆ ⋃ j, W j ∧ (∀ j, W j ⊆ Va j) ∧
      (∀ (j : J) (p : X) (hp : p ∈ Z ∩ W j),
        Ideal.span (Set.range (manifoldPointCoordinates (W j) (hW j) (u j) (huW j) p hp.2)) =
          centerStalkIdeal 𝓘(ℂ, E) Z p ∧
        ∀ i, manifoldPointCoordinates (W j) (hW j) (u j) (huW j) p hp.2 i -
          manifoldPointCoordinates (U j) (hU j) (s j) (hs j) p (hWU j hp.2) i ∈
            centerStalkIdeal 𝓘(ℂ, E) Z p ^ 2) ∧
      (∀ j k, IsLocallyConstant (fun x : ↥(W j ∩ W k) => T' j k x)) ∧
      (∀ j k x, x ∈ W j ∩ W k → T' j k x ∈ Set.range (T j k)) ∧
      (∀ (j k : J) (p : StalkOverlapPoints Z U j k),
        (p : X) ∈ W j ∩ W k → T' j k (p : X) = T j k p) ∧
      (∀ j k x, x ∈ W j ∩ W k →
        (fun i => u j x i) = (T' j k x).mulVec (fun i => u k x i)) ∧
      (∀ j x, x ∈ W j → T' j j x = 1) ∧
      ∀ j k l x, x ∈ W j ∩ W k ∩ W l → T' j k x * T' k l x = T' j l x := by
  obtain ⟨W₀, T', hW₀, hW₀U, hcover₀, hloc, hrange, hmatch, heq₀, hdiag₀, hcocycle₀⟩ :=
    finite_cover_coherent_locally_constant_transitions Z hZ U hU hcover T hT hdiag hcocycle
      (fun j x i => u j x i) heq
  let W : J → Set X := fun j => W₀ j ∩ Va j
  have hW (j : J) : IsOpen (W j) := (hW₀ j).inter (hVa j)
  have hWU (j : J) : W j ⊆ U j := fun _ hx => hW₀U j hx.1
  have hWVa (j : J) : W j ⊆ Va j := inter_subset_right
  have huW (j : J) : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ (u j) (W j) :=
    (hu j).mono (hWVa j)
  have hcoverW : Z ⊆ ⋃ j, W j := by
    intro x hxZ
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover₀ hxZ)
    exact mem_iUnion.mpr ⟨j, hj, hZVa j ⟨hxZ, hW₀U j hj⟩⟩
  refine ⟨W, T', hW, hWU, huW, hcoverW, hWVa, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j p hp
    exact hframe j p ⟨hp.1, hWU j hp.2⟩
  · intro j k
    exact (hloc j k).comp_continuous
      (continuous_subtypeVal.subtype_mk (fun x => ⟨x.property.1.1, x.property.2.1⟩))
  · intro j k x hx
    exact hrange j k x ⟨hx.1.1, hx.2.1⟩
  · intro j k p hp
    exact hmatch j k p ⟨hp.1.1, hp.2.1⟩
  · intro j k x hx
    exact heq₀ j k x ⟨hx.1.1, hx.2.1⟩
  · intro j x hx
    exact hdiag₀ j x hx.1
  · intro j k l x hx
    exact hcocycle₀ j k l x ⟨⟨hx.1.1.1, hx.1.2.1⟩, hx.2.1⟩

end

end Ueda

end Component_GeometricLinearizationConclusion

/- Component: ClassicalTaylorLinearization.lean -/
section Component_ClassicalTaylorLinearization

/-!
# Actual linearization relative to explicit classical local inputs

Ordinary original-coordinate Taylor/Cauchy inputs are universal in each
actual ambient homogeneous coefficient and fixed before any inverse or
prefix is selected. All current inverse/type relations and all discrepancy
bounds are derived in the proof. This file also proves the exact finite
open-cover conclusion using the constructed transition extensions.

The lci principal interpretation and refinement/flat-section background
remain named mathematical inputs; see their separately derived models.
-/

open scoped Topology Manifold ContDiff
open Set TopologicalSpace Filter SiegelMajorant

namespace Ueda

noncomputable section

variable {E X J ι Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [TopologicalSpace Y] [Fintype ι] [DecidableEq ι]
  (Z : Set X) (V : J → Set X) (hV : ∀ j, IsOpen (V j))
  (T : ∀ j k, StalkOverlapPoints Z V j k → Matrix ι ι ℂ)
  (regular : J → Prop)
  (r : ∀ j, regular j → HolomorphicRetraction 𝓘(ℂ, E) (Z ∩ V j) (V j))
  (s : J → X → EuclideanSpace ℂ ι)
  (hs : ∀ j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ (s j) (V j))
  (hs0 : ∀ j x, x ∈ Z ∩ V j → s j x = 0)
  (hgen : ∀ (j : J) (p : X) (hp : p ∈ Z ∩ V j),
    Ideal.span (Set.range (manifoldPointCoordinates (V j) (hV j) (s j) (hs j) p hp.2)) =
      centerStalkIdeal 𝓘(ℂ, E) Z p)
  (hnoeth : ∀ p ∈ Z, IsNoetherianRing (HolomorphicAlong 𝓘(ℂ, E) ({p} : Set X)))

local notation "sSection" => sectionPolynomialSystem Z V hV T s hs
local notation "hsSection" => sectionPolynomialSystem_inIdeal Z V hV T s hs hs0

include hgen hnoeth in
public theorem local_linearization_of_classical_coefficient_inputs
    (e : ℕ → ℝ) (M R₀ η : ℝ)
    (he : ∀ n, 0 < n → 0 < e n)
    (Bdiv α : ℝ) (hBdiv : 0 < Bdiv) (hα : 0 < α)
    (hpoly : ∀ n, 0 < n → (e n)⁻¹ ≤ Bdiv * (n : ℝ) ^ α)
    (hsub : ∀ p q, q < p → 0 < q → e (p - q) ≤ e p + e q)
    (hM : 0 ≤ M) (hR₀ : 0 < R₀) (hη : 0 < η)
    (hRη : Real.sqrt (Fintype.card ι : ℝ) / η ≤ R₀)
    (hts : HasType (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) 1 sSection)
    (S : ℕ → SectionSheaf Y) (W : J → Opens Y)
    (R : ∀ n, PrincipalRealization (S n) W
      (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) (n + 1))
    (hfaith : ∀ n, FaithfulPrincipalParts (S n) W
      (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) (n + 1) (R n))
    (hwitness : ∀ n, RefinedHigherTypeWitness (S n) W
      (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) sSection hsSection (n + 1) (R n))
    (hcocycle : ∀ n (x : LocalSystem (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T))
      (ht : HasType (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) (n + 1) x),
      IsCechCocycle (S n) W ((R n).discrepancyPart x ht))
    (charts : ∀ n, PolynomialSectionCharts (ι := ι) 𝓘(ℂ, E)
      (S n) W (fun j => Z ∩ V j) (n + 2))
    (lci : ∀ n, SectionLciCoefficientEvaluation 𝓘(ℂ, E) (S n) W Z V hV T
      (n + 1) sSection hsSection (R n) (charts n))
    (overlap : ∀ n, PolynomialOverlapCoordinates (ι := ι) (X := X) (S n) W (n + 2))
    (Tunit : J → J → X → Matrix.unitaryGroup ι ℂ)
    (star : J → Set X)
    (hsmall : ∀ j, star j ⊆ Z ∩ V j)
    (hcover : ∀ j x, x ∈ Z ∩ V j → ∃ k, x ∈ star k)
    (hsing_star : ∀ j, ¬regular j → star j = Z ∩ V j)
    (hsing_disjoint : ∀ j k, ¬regular j → ¬regular k → j ≠ k →
      Disjoint (Z ∩ V j) (Z ∩ V k))
    (hcoordinate_cocycle : ∀ n (x : LocalSystem (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T))
      (ht : HasType (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) (n + 1) x),
      (overlap n).Cocycle (fun j => Z ∩ V j) Tunit ((R n).discrepancyPart x ht))
    (K D : ℕ → ℝ) (hK : ∀ n, 0 ≤ K n) (hD : ∀ n, 0 ≤ D n)
    (hcost : ∀ n, 2 * K n * D n ≤ (e (n + 1))⁻¹)
    (hsolve : ∀ n g B, 0 ≤ B → (overlap n).Bounded (fun j => Z ∩ V j) g B → CechCoboundary (S n) W g →
      ∃ b, IsCechPrimitive (S n) W g b ∧ (charts n).Bounded b (K n * B))
    (hExt : ∀ n, DegreePolynomialExtension (ι := ι) 𝓘(ℂ, E) Z V regular r (n + 2) (D n))
    (L : ∀ n j k z, regular j → z ∈ Z ∩ V j → z ∈ star k →
      OriginalRegularTaylorModel.{0} (ι := ι) (n + 2))
    (restriction : ∀ n j k z (hj : regular j) (hzj : z ∈ Z ∩ V j) (hzk : z ∈ star k),
      RegularSliceRestriction (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) j k sSection
        (L n j k z hj hzj hzk) (Tunit j k z))
    (ordinary : ∀ n j k z (hj : regular j) (hzj : z ∈ Z ∩ V j) (hzk : z ∈ star k),
      OriginalCoefficientTaylorData Z V hV T regular r sSection j k z
        (L n j k z hj hzj hzk) (Tunit j k z) (restriction n j k z hj hzj hzk) M η)
    (hprincipal : ∀ n (x : LocalSystem (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T))
      (ht : HasType (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) (n + 1) x),
      ∀ j k z (hj : regular j) (hzj : z ∈ Z ∩ V j) (hzk : z ∈ star k),
        (overlap n).value ((R n).discrepancyPart x ht) j k z =
          (restriction n j k z hj hzj hzk).principal x) :
    ∃ (V' : J → Set X) (u : J → X → EuclideanSpace ℂ ι)
        (hV' : ∀ j, IsOpen (V' j)) (hZV' : ∀ j, Z ∩ V j ⊆ V' j)
        (_hV'V : ∀ j, V' j ⊆ V j)
        (hu : ∀ j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ (u j) (V' j)),
      (∀ j x, x ∈ V' j → (u j x = 0 ↔ s j x = 0)) ∧
      (∀ (j : J) (p : X) (hp : p ∈ Z ∩ V j),
        Ideal.span (Set.range (manifoldPointCoordinates (V' j) (hV' j) (u j) (hu j) p
          (hZV' j hp))) = centerStalkIdeal 𝓘(ℂ, E) Z p ∧
        ∀ i, manifoldPointCoordinates (V' j) (hV' j) (u j) (hu j) p (hZV' j hp) i -
          manifoldPointCoordinates (V j) (hV j) (s j) (hs j) p hp.2 i ∈
            centerStalkIdeal 𝓘(ℂ, E) Z p ^ 2) ∧
      ∀ (j k : J) (p : StalkOverlapPoints Z V j k),
        ∀ᶠ x in 𝓝 (p : X), (fun i => u j x i) = (T j k p).mulVec (fun i => u k x i) := by
  have hA (n : ℕ) : 0 ≤ majorantSolutionSequence e (M * R₀ ^ 2 + R₀) R₀ (n + 2) :=
    Theorem38.scalar_coeff_nonneg e (M * R₀ ^ 2 + R₀) R₀ he
      (add_nonneg (mul_nonneg hM (sq_nonneg R₀)) hR₀.le) hR₀.le (n + 2)
  exact local_linearization_of_original_taylor_inputs Z V hV T regular r s hs hs0 hgen hnoeth
    e M R₀ η he Bdiv α hBdiv hα hpoly hsub hM hR₀ hη hRη hts S W R hfaith hwitness
    hcocycle charts lci overlap Tunit star hsmall hcover hsing_star hsing_disjoint
    hcoordinate_cocycle K D hK hD hcost hsolve hExt L
    (original_coefficient_taylor_builds_raw Z V hV T regular r
      (majorantSolutionSequence e (M * R₀ ^ 2 + R₀) R₀) hA sSection hsSection
      S W R overlap Tunit star M η L restriction ordinary hprincipal)

include hgen hnoeth in
public theorem finite_linearization_of_classical_coefficient_inputs
    [T2Space X] [Fintype J]
    (hZ : IsCompact Z) (hZcover : Z ⊆ ⋃ j, V j)
    (hTlocal : ∀ j k, IsLocallyConstant (T j k))
    (hTdiag : ∀ (j : J) (p : StalkOverlapPoints Z V j j), T j j p = 1)
    (hTcocycle : ∀ (j k l : J) (p : X) (hp : p ∈ Z ∩ (V j ∩ V k ∩ V l)),
      T j k ⟨p, hp.1, hp.2.1.1, hp.2.1.2⟩ *
        T k l ⟨p, hp.1, hp.2.1.2, hp.2.2⟩ = T j l ⟨p, hp.1, hp.2.1.1, hp.2.2⟩)
    (hTunitary : ∀ j k p, ∃ U : Matrix.unitaryGroup ι ℂ, U.val = T j k p)
    (hszero : ∀ j x, x ∈ V j → (s j x = 0 ↔ x ∈ Z))
    (e : ℕ → ℝ) (M R₀ η : ℝ)
    (he : ∀ n, 0 < n → 0 < e n)
    (Bdiv α : ℝ) (hBdiv : 0 < Bdiv) (hα : 0 < α)
    (hpoly : ∀ n, 0 < n → (e n)⁻¹ ≤ Bdiv * (n : ℝ) ^ α)
    (hsub : ∀ p q, q < p → 0 < q → e (p - q) ≤ e p + e q)
    (hM : 0 ≤ M) (hR₀ : 0 < R₀) (hη : 0 < η)
    (hRη : Real.sqrt (Fintype.card ι : ℝ) / η ≤ R₀)
    (hts : HasType (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) 1 sSection)
    (S : ℕ → SectionSheaf Y) (W : J → Opens Y)
    (R : ∀ n, PrincipalRealization (S n) W
      (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) (n + 1))
    (hfaith : ∀ n, FaithfulPrincipalParts (S n) W
      (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) (n + 1) (R n))
    (hwitness : ∀ n, RefinedHigherTypeWitness (S n) W
      (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) sSection hsSection (n + 1) (R n))
    (hcocycle : ∀ n (x : LocalSystem (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T))
      (ht : HasType (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) (n + 1) x),
      IsCechCocycle (S n) W ((R n).discrepancyPart x ht))
    (charts : ∀ n, PolynomialSectionCharts (ι := ι) 𝓘(ℂ, E)
      (S n) W (fun j => Z ∩ V j) (n + 2))
    (lci : ∀ n, SectionLciCoefficientEvaluation 𝓘(ℂ, E) (S n) W Z V hV T
      (n + 1) sSection hsSection (R n) (charts n))
    (overlap : ∀ n, PolynomialOverlapCoordinates (ι := ι) (X := X) (S n) W (n + 2))
    (Tunit : J → J → X → Matrix.unitaryGroup ι ℂ)
    (star : J → Set X)
    (hsmall : ∀ j, star j ⊆ Z ∩ V j)
    (hcover : ∀ j x, x ∈ Z ∩ V j → ∃ k, x ∈ star k)
    (hsing_star : ∀ j, ¬regular j → star j = Z ∩ V j)
    (hsing_disjoint : ∀ j k, ¬regular j → ¬regular k → j ≠ k →
      Disjoint (Z ∩ V j) (Z ∩ V k))
    (hcoordinate_cocycle : ∀ n (x : LocalSystem (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T))
      (ht : HasType (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) (n + 1) x),
      (overlap n).Cocycle (fun j => Z ∩ V j) Tunit ((R n).discrepancyPart x ht))
    (K D : ℕ → ℝ) (hK : ∀ n, 0 ≤ K n) (hD : ∀ n, 0 ≤ D n)
    (hcost : ∀ n, 2 * K n * D n ≤ (e (n + 1))⁻¹)
    (hsolve : ∀ n g B, 0 ≤ B → (overlap n).Bounded (fun j => Z ∩ V j) g B → CechCoboundary (S n) W g →
      ∃ b, IsCechPrimitive (S n) W g b ∧ (charts n).Bounded b (K n * B))
    (hExt : ∀ n, DegreePolynomialExtension (ι := ι) 𝓘(ℂ, E) Z V regular r (n + 2) (D n))
    (L : ∀ n j k z, regular j → z ∈ Z ∩ V j → z ∈ star k →
      OriginalRegularTaylorModel.{0} (ι := ι) (n + 2))
    (restriction : ∀ n j k z (hj : regular j) (hzj : z ∈ Z ∩ V j) (hzk : z ∈ star k),
      RegularSliceRestriction (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) j k sSection
        (L n j k z hj hzj hzk) (Tunit j k z))
    (ordinary : ∀ n j k z (hj : regular j) (hzj : z ∈ Z ∩ V j) (hzk : z ∈ star k),
      OriginalCoefficientTaylorData Z V hV T regular r sSection j k z
        (L n j k z hj hzj hzk) (Tunit j k z) (restriction n j k z hj hzj hzk) M η)
    (hprincipal : ∀ n (x : LocalSystem (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T))
      (ht : HasType (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) (n + 1) x),
      ∀ j k z (hj : regular j) (hzj : z ∈ Z ∩ V j) (hzk : z ∈ star k),
        (overlap n).value ((R n).discrepancyPart x ht) j k z =
          (restriction n j k z hj hzj hzk).principal x) :
    ∃ (V' : J → Set X) (u : J → X → EuclideanSpace ℂ ι)
        (T' : J → J → X → Matrix ι ι ℂ)
        (hV' : ∀ j, IsOpen (V' j)) (hV'V : ∀ j, V' j ⊆ V j)
        (hu : ∀ j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ (u j) (V' j)),
      Z ⊆ ⋃ j, V' j ∧
      (∀ j x, x ∈ V' j → (u j x = 0 ↔ x ∈ Z)) ∧
      (∀ (j : J) (p : X) (hp : p ∈ Z ∩ V' j),
        Ideal.span (Set.range (manifoldPointCoordinates (V' j) (hV' j) (u j) (hu j) p hp.2)) =
          centerStalkIdeal 𝓘(ℂ, E) Z p ∧
        ∀ i, manifoldPointCoordinates (V' j) (hV' j) (u j) (hu j) p hp.2 i -
          manifoldPointCoordinates (V j) (hV j) (s j) (hs j) p (hV'V j hp.2) i ∈
            centerStalkIdeal 𝓘(ℂ, E) Z p ^ 2) ∧
      (∀ j k, IsLocallyConstant (fun x : ↥(V' j ∩ V' k) => T' j k x)) ∧
      (∀ j k x, x ∈ V' j ∩ V' k → ∃ U : Matrix.unitaryGroup ι ℂ, U.val = T' j k x) ∧
      (∀ (j k : J) (p : StalkOverlapPoints Z V j k),
        (p : X) ∈ V' j ∩ V' k → T' j k (p : X) = T j k p) ∧
      (∀ j k x, x ∈ V' j ∩ V' k →
        (fun i => u j x i) = (T' j k x).mulVec (fun i => u k x i)) ∧
      (∀ j x, x ∈ V' j → T' j j x = 1) ∧
      ∀ j k l x, x ∈ V' j ∩ V' k ∩ V' l → T' j k x * T' k l x = T' j l x := by
  obtain ⟨Va, u, hVa, hZVa, hVaV, hu, hzero, hframe, heq⟩ :=
    local_linearization_of_classical_coefficient_inputs Z V hV T regular r s hs hs0 hgen hnoeth
      e M R₀ η he Bdiv α hBdiv hα hpoly hsub hM hR₀ hη hRη hts S W R hfaith hwitness
      hcocycle charts lci overlap Tunit star hsmall hcover hsing_star hsing_disjoint
      hcoordinate_cocycle K D hK hD hcost hsolve hExt L restriction ordinary hprincipal
  obtain ⟨V', T', hV', hV'V, hu', hcover', hV'Va, hframe', hlocal, hrange, hmatch,
    heq', hdiag', hcocycle'⟩ := finite_geometric_linearization_of_local_system
      Z hZ V hV hZcover T hTlocal hTdiag hTcocycle s hs Va hVa hZVa u hu hframe heq
  refine ⟨V', u, T', hV', hV'V, hu', hcover', ?_, hframe', hlocal, ?_, hmatch,
    heq', hdiag', hcocycle'⟩
  · intro j x hx
    exact (hzero j x (hV'Va j hx)).trans (hszero j x (hV'V j hx))
  · intro j k x hx
    obtain ⟨p, hp⟩ := hrange j k x hx
    obtain ⟨U, hU⟩ := hTunitary j k p
    exact ⟨U, hU.trans hp⟩

end

end Ueda

end Component_ClassicalTaylorLinearization

/- Component: GeometricUedaWellDefined.lean -/
section Component_GeometricUedaWellDefined

/-!
# Well-definedness in the actual coefficient sheaf

The difference of the coefficient-sheaf cocycles of any two actual
type-m systems with the prescribed first-order frame is a coboundary.
The flat-leading-lift interface is derived from the explicit universal
classical coefficient-cover inputs. No chosen higher coefficient is
required to agree. The independent refined higher-type witness then
forces the current class to vanish, as proved in RawHigherTypeSystems.
-/

open scoped Topology Manifold ContDiff
open Set TopologicalSpace

namespace Ueda

universe u v w

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {X : Type u} [TopologicalSpace X]
  {E H : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace H] (I : ModelWithCorners ℂ E H) [ChartedSpace H X]
  {Z : Set X} {J ι : Type u} [Fintype ι] [DecidableEq ι]
  (V : J → Set X) (hV : ∀ j, IsOpen (V j))
  (T : ∀ j k, StalkOverlapPoints Z V j k → Matrix ι ι ℂ)

public theorem hasType_sub {m : ℕ}
    (x y : LocalSystem (fixedSectionStalkCover I Z V hV T))
    (hx : HasType (fixedSectionStalkCover I Z V hV T) m x)
    (hy : HasType (fixedSectionStalkCover I Z V hV T) m y) :
    HasType (fixedSectionStalkCover I Z V hV T) m (x - y) := by
  intro j k i
  rw [discrepancy_sub]
  exact ((fixedSectionStalkCover I Z V hV T).overlapIdeal j k ^ (m+1)).sub_mem
    (hx j k i) (hy j k i)

public theorem CoherentGradedPrincipal.discrepancyPart_sub
    {hT : CenterTransitionLaw V T} {S : SectionSheaf.{u, w} ↥Z} {m : ℕ}
    (M : CoherentGradedPrincipal (I := I) V hV T hT S (m+1))
    (x y : LocalSystem (fixedSectionStalkCover I Z V hV T))
    (hx : HasType (fixedSectionStalkCover I Z V hV T) m x)
    (hy : HasType (fixedSectionStalkCover I Z V hV T) m y) :
    M.discrepancyPart V hV T (x-y) (hasType_sub I V hV T x y hx hy) =
      M.discrepancyPart V hV T x hx - M.discrepancyPart V hV T y hy := by
  funext j k
  change M.principal j _ inf_le_left _ = M.principal j _ inf_le_left _ -
    M.principal j _ inf_le_left _
  rw [← map_sub]
  apply congrArg
  apply Subtype.ext
  funext i p
  change regionDiscrepancy V hV T j k _ inf_le_left inf_le_right (x-y) i p =
    regionDiscrepancy V hV T j k _ inf_le_left inf_le_right x i p -
      regionDiscrepancy V hV T j k _ inf_le_left inf_le_right y i p
  rw [regionDiscrepancy_apply, regionDiscrepancy_apply, regionDiscrepancy_apply,
    discrepancy_sub]
  rfl

/-- Same first-order comparison, arbitrary higher coefficients: the
actual coefficient-sheaf cocycles differ by an actual Čech coboundary. -/
public theorem ueda_coefficient_class_well_defined
    (hT : CenterTransitionLaw V T)
    (S : ℕ → SectionSheaf.{u, w} ↥Z)
    (M : ∀ q, 2 ≤ q → CoherentGradedPrincipal (I := I) V hV T hT (S q) q)
    (s : LocalSystem (fixedSectionStalkCover I Z V hV T))
    (hs : InIdeal (fixedSectionStalkCover I Z V hV T) s)
    (B : ClassicalCoefficientCover I V hV T hT S M s hs)
    (hcover : ∀ p : Z, ∃ j, (p : X) ∈ V j)
    (m : ℕ) (hm : 1 ≤ m)
    (x y : LocalSystem (fixedSectionStalkCover I Z V hV T))
    (hx : InIdeal (fixedSectionStalkCover I Z V hV T) x)
    (hy : InIdeal (fixedSectionStalkCover I Z V hV T) y)
    (hxs : Agree (fixedSectionStalkCover I Z V hV T) 2 x s)
    (hys : Agree (fixedSectionStalkCover I Z V hV T) 2 y s)
    (htx : HasType (fixedSectionStalkCover I Z V hV T) m x)
    (hty : HasType (fixedSectionStalkCover I Z V hV T) m y) :
    CechCoboundary (S (m+1)) (fun j => centerOpen Z (V j) (hV j))
      ((M (m+1) (by omega)).discrepancyPart V hV T x htx -
       (M (m+1) (by omega)).discrepancyPart V hV T y hty) := by
  let C := fixedSectionStalkCover I Z V hV T
  let R := (M (m+1) (by omega)).toPrincipalRealization V hV T
  have hflat := B.flat I V hV T hcover
  obtain ⟨a, ha, hdiff⟩ := ueda_obstruction_well_defined C s hs hflat m hm
    x y hx hy hxs hys htx hty
  have hvan : ObstructionVanishes C m (x-y) := by
    refine ⟨a, ha, ?_⟩
    intro j k i
    simpa only [discrepancy_sub, discrepancy_zero, sub_zero] using hdiff j k i
  have hb := realize_obstruction_vanishing (S (m+1))
    (fun j => centerOpen Z (V j) (hV j)) C m R (x-y)
    (hasType_sub I V hV T x y htx hty) hvan
  change CechCoboundary _ _
    ((M (m+1) (by omega)).discrepancyPart V hV T (x-y)
      (hasType_sub I V hV T x y htx hty)) at hb
  rwa [(M (m+1) (by omega)).discrepancyPart_sub I V hV T x y htx hty] at hb

end

end Ueda

end Component_GeometricUedaWellDefined

/- Component: OriginalPrincipalCoordinates.lean -/
section Component_OriginalPrincipalCoordinates

/-!
# Original Taylor symbols and the ordinary associated-graded coordinates

The only compatibility input here concerns arbitrary coherent vectors of
actual holomorphic point germs of a given ideal order. It identifies the
usual associated-graded coefficient frame with the homogeneous Taylor
symbol in a fixed original transverse slice. There is no current inverse,
Ueda discrepancy, type improvement, or numerical estimate in that input.

The identification needed by the coefficient tower is proved by applying
this universal identity to its actual coherent discrepancy. Arbitrary
unrelated product-stalk families are never declared to be coherent.
-/

open scoped Topology Manifold ContDiff BigOperators
open Set TopologicalSpace

namespace Ueda

universe u v w r

noncomputable section

variable {X : Type u} [TopologicalSpace X]
  {E H : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace H] {I : ModelWithCorners ℂ E H} [ChartedSpace H X]
  {Z : Set X} {J ι : Type u} [Fintype ι] [DecidableEq ι]
  (V : J → Set X) (hV : ∀ j, IsOpen (V j))
  (T : ∀ j k, StalkOverlapPoints Z V j k → Matrix ι ι ℂ)

/-- View the SAME coherent-region germ values in the actual product-stalk
overlap ring. This is only a reindexing of points, not an extension or a
choice of new holomorphic representatives. -/
@[expose] public def regionVectorToOverlap (j k : J)
    (f : RegionVector (I := I) (Z := Z) (ι := ι)
      (centerOpen Z (V j) (hV j) ⊓ centerOpen Z (V k) (hV k))) :
    ι → (fixedSectionStalkCover I Z V hV T).Overlap j k :=
  fun i p => f i ⟨⟨p.val, p.property.1⟩, p.property.2⟩

/-- Reindexing the actual coherent discrepancy gives precisely the
original ring-cover discrepancy, component by component. -/
public theorem regionVectorToOverlap_discrepancy (j k : J)
    (x : LocalSystem (fixedSectionStalkCover I Z V hV T)) :
    regionVectorToOverlap V hV T j k
      (regionDiscrepancy V hV T j k _ inf_le_left inf_le_right x) =
        fun i => Discrepancy (fixedSectionStalkCover I Z V hV T) x j k i := by
  funext i p
  change regionDiscrepancy V hV T j k _ inf_le_left inf_le_right x i
    ⟨⟨p.val, p.property.1⟩, p.property.2⟩ = _
  rw [regionDiscrepancy_apply]

/-- Universal local compatibility of the ordinary lci associated-graded
map and the original transverse Taylor symbol. The input is a coherent
order-q germ vector, not a current defining system or obstruction. There
is no pointwise injectivity claim here. -/
public structure OriginalPrincipalCoordinateCompatibility
    {hT : CenterTransitionLaw V T} {S : SectionSheaf.{u, w} ↥Z} {q : ℕ}
    (M : CoherentGradedPrincipal (I := I) V hV T hT S q)
    {Tunit : J → J → X → Matrix.unitaryGroup ι ℂ}
    (F : PolynomialFrameSheaf I Z V hV S Tunit q)
    (j k : J) (z : X)
    {s : LocalSystem (fixedSectionStalkCover I Z V hV T)}
    {L : OriginalRegularTaylorModel.{r} (ι := ι) q}
    (ρ : RegularSliceRestriction (fixedSectionStalkCover I Z V hV T) j k s L (Tunit j k z)) : Prop where
  evaluate : ∀ f : coherentOrderVectors (I := I) (ι := ι)
      (centerOpen Z (V j) (hV j) ⊓ centerOpen Z (V k) (hV k)) q,
    F.coordinates j _ inf_le_left (M.principal j _ inf_le_left f) z =
      normalPrincipalPolynomial L.taylor
        (fun i => ρ.restrict (regionVectorToOverlap V hV T j k f.val i))

/-- The tower's actual point-principal identification is a consequence of
universal associated-graded/Taylor compatibility. No discrepancy-specific
identification premise is needed. -/
public theorem OriginalPrincipalCoordinateCompatibility.discrepancy
    {hT : CenterTransitionLaw V T} {S : SectionSheaf.{u, w} ↥Z} {m : ℕ}
    {M : CoherentGradedPrincipal (I := I) V hV T hT S (m + 1)}
    {Tunit : J → J → X → Matrix.unitaryGroup ι ℂ}
    {F : PolynomialFrameSheaf I Z V hV S Tunit (m + 1)}
    {j k : J} {z : X}
    {s : LocalSystem (fixedSectionStalkCover I Z V hV T)}
    {L : OriginalRegularTaylorModel.{r} (ι := ι) (m + 1)}
    {ρ : RegularSliceRestriction (fixedSectionStalkCover I Z V hV T) j k s L (Tunit j k z)}
    (h : OriginalPrincipalCoordinateCompatibility V hV T M F j k z ρ)
    (x : LocalSystem (fixedSectionStalkCover I Z V hV T))
    (hx : HasType (fixedSectionStalkCover I Z V hV T) m x) :
    F.toOverlapCoordinates.value ((M.toPrincipalRealization V hV T).discrepancyPart x hx) j k z =
      ρ.principal x := by
  have he := h.evaluate
    (coherentDiscrepancy V hV T hT j k _ inf_le_left inf_le_right m x hx)
  change F.toOverlapCoordinates.value
    ((M.toPrincipalRealization V hV T).discrepancyPart x hx) j k z =
      normalPrincipalPolynomial L.taylor
        (fun i => ρ.restrict (regionVectorToOverlap V hV T j k
          (regionDiscrepancy V hV T j k _ inf_le_left inf_le_right x) i)) at he
  rw [regionVectorToOverlap_discrepancy] at he
  exact he

end

end Ueda

end Component_OriginalPrincipalCoordinates

/- Component: Theorem38Minimal.lean -/
section Component_Theorem38Minimal

/-!
# Theorem 3.8 relative to explicit universal classical inputs

This is the connected geometric endpoint of the minimal strategy.  The
coefficient sheaf and its frames, the lci graded map, Stein section powers,
compact-flat global section constancy, bounded primitive and extension
constants, and original-coordinate Taylor/Cauchy facts are explicit inputs.
They contain no Ueda vanishing, current-prefix extension, discrepancy norm,
coefficient tower, inverse realization, or positive convergence radius.

Infinite type is represented by INDEPENDENT actual higher-type systems on
admissible refinements. No agreement with chosen higher coefficients is
part of that input. Their comparison with every current system, actual
coefficient induction, convergence, defining ideals and finite-overlap
linearization are proved.

This is not an instantiation of a complete Lean complex-space/Stein
library from the printed Conditions I--V alone. The external classical
boundary is explicit in the arguments and supporting structure fields.
-/

open scoped Topology Manifold ContDiff
open Set TopologicalSpace Filter SiegelMajorant

namespace Ueda

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

section ClassicalLocalLaws

variable {X E H J ι : Type} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
  (I : ModelWithCorners ℂ E H) [ChartedSpace H X]
  [Fintype ι] [DecidableEq ι]
  (Z : Set X) (V : J → Set X) (hV : ∀ j, IsOpen (V j))
  (T : ∀ j k, StalkOverlapPoints Z V j k → Matrix ι ι ℂ)
  (hT : CenterTransitionLaw V T)
  (S : ℕ → SectionSheaf ↥Z)
  (graded : ∀ q, 2 ≤ q → CoherentGradedPrincipal (I := I) V hV T hT (S q) q)
  (Tunit : J → J → X → Matrix.unitaryGroup ι ℂ)
  (frames : ∀ q, 2 ≤ q → PolynomialFrameSheaf I Z V hV (S q) Tunit q)
  (s : LocalSystem (fixedSectionStalkCover I Z V hV T))
  (hs : InIdeal (fixedSectionStalkCover I Z V hV T) s)

/-- Ordinary local laws on arbitrary subordinate admissible covers.
They are fixed before the independent infinite-type witnesses or current
prefixes are chosen. Cartan reflection is restricted to the stipulated
Stein chart category; monomial evaluation is a universal local identity. -/
public structure ClassicalSubordinateCoefficientLaws (admissible : Set X → Prop) where
  steinPower : ∀ {K : Type} (W : K → Set X) (hW : ∀ a, IsOpen (W a))
    (ρ : K → J) (hWV : ∀ a, W a ⊆ V (ρ a)),
    (∀ a, admissible (W a)) → SteinSectionPowerReflection (I := I) (Z := Z) W hW
  monomial : ∀ {K : Type} (W : K → Set X) (hW : ∀ a, IsOpen (W a))
    (ρ : K → J) (hWV : ∀ a, W a ⊆ V (ρ a)) (q : ℕ) (hq : 2 ≤ q),
    PrincipalPolynomialEvaluation I W hW
      (refinedSectionStalkTransition Z V W ρ hWV T) (S q) q
      ((frames q hq).refine W hW ρ hWV).toSectionCharts
      ((graded q hq).refine V W hV hW ρ hWV T)
      ((fixedSectionStalkPullback I Z V W hV hW ρ hWV T).system s)
      ((fixedSectionStalkPullback I Z V W hV hW ρ hWV T).system_inIdeal s hs)

end ClassicalLocalLaws

section Transition

variable {X J ι : Type} [TopologicalSpace X] [Fintype ι]
  {Z : Set X} (V : J → Set X)
  (T : ∀ j k, StalkOverlapPoints Z V j k → Matrix ι ι ℂ)

public theorem CenterTransitionLaw.isLocallyConstant (hT : CenterTransitionLaw V T)
    (j k : J) : IsLocallyConstant (T j k) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro p
  obtain ⟨B, hB, hpB, hc⟩ := hT.locally_constant j k p
  exact ⟨Subtype.val ⁻¹' B, hB.preimage continuous_subtypeVal, hpB, hc⟩

end Transition

variable {E X J ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [Fintype J] [Fintype ι] [DecidableEq ι]
  (Z : Set X) (V : J → Set X) (hV : ∀ j, IsOpen (V j))
  (T : ∀ j k, StalkOverlapPoints Z V j k → Matrix ι ι ℂ)
  (regular : J → Prop)
  (r : ∀ j, regular j → HolomorphicRetraction 𝓘(ℂ, E) (Z ∩ V j) (V j))
  (s : J → X → EuclideanSpace ℂ ι)
  (hs : ∀ j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ (s j) (V j))
  (hs0 : ∀ j x, x ∈ Z ∩ V j → s j x = 0)
  (hgen : ∀ (j : J) (p : X) (hp : p ∈ Z ∩ V j),
    Ideal.span (Set.range (manifoldPointCoordinates (V j) (hV j) (s j) (hs j) p hp.2)) =
      centerStalkIdeal 𝓘(ℂ, E) Z p)
  (hnoeth : ∀ p ∈ Z, IsNoetherianRing (HolomorphicAlong 𝓘(ℂ, E) ({p} : Set X)))

local notation "sSection" => sectionPolynomialSystem Z V hV T s hs
local notation "hsSection" => sectionPolynomialSystem_inIdeal Z V hV T s hs hs0

include hgen hnoeth in
public theorem theorem38_relative
    (hZ : IsCompact Z) (hZcover : Z ⊆ ⋃ j, V j)
    (hT : CenterTransitionLaw V T)
    (hTdiag : ∀ (j : J) (p : StalkOverlapPoints Z V j j), T j j p = 1)
    (Tunit : J → J → X → Matrix.unitaryGroup ι ℂ)
    (hTunit : ∀ j k (p : StalkOverlapPoints Z V j k), (Tunit j k (p : X)).val = T j k p)
    (hszero : ∀ j x, x ∈ V j → (s j x = 0 ↔ x ∈ Z))
    (e : ℕ → ℝ) (M R₀ η : ℝ)
    (he : ∀ n, 0 < n → 0 < e n)
    (Bdiv α : ℝ) (hBdiv : 0 < Bdiv) (hα : 0 < α)
    (hpoly : ∀ n, 0 < n → (e n)⁻¹ ≤ Bdiv * (n : ℝ) ^ α)
    (hsub : ∀ p q, q < p → 0 < q → e (p - q) ≤ e p + e q)
    (hM : 0 ≤ M) (hR₀ : 0 < R₀) (hη : 0 < η)
    (hRη : Real.sqrt (Fintype.card ι : ℝ) / η ≤ R₀)
    (hts : HasType (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) 1 sSection)
    (S : ℕ → SectionSheaf ↥Z)
    (graded : ∀ q, 2 ≤ q → CoherentGradedPrincipal (I := 𝓘(ℂ, E)) V hV T hT (S q) q)
    (frames : ∀ q, 2 ≤ q → PolynomialFrameSheaf 𝓘(ℂ, E) Z V hV (S q) Tunit q)
    (parallel : ∀ q (hq : 2 ≤ q),
      GlobalParallelSectionConstants 𝓘(ℂ, E) V hV (S q) q (frames q hq))
    (evaluate : ∀ q (hq : 2 ≤ q), PrincipalPolynomialEvaluation 𝓘(ℂ, E) V hV T (S q) q
      (frames q hq).toSectionCharts (graded q hq) sSection hsSection)
    (admissible : Set X → Prop)
    (localLaws : ClassicalSubordinateCoefficientLaws 𝓘(ℂ, E) Z V hV T hT S graded
      Tunit frames sSection hsSection admissible)
    (infiniteType : ∀ n, Nonempty (RawHigherTypeSystem 𝓘(ℂ, E) V hV T admissible sSection (n + 1)))
    (star : J → Set X)
    (hsmall : ∀ j, star j ⊆ Z ∩ V j)
    (hcover : ∀ j x, x ∈ Z ∩ V j → ∃ k, x ∈ star k)
    (hsing_star : ∀ j, ¬regular j → star j = Z ∩ V j)
    (hsing_disjoint : ∀ j k, ¬regular j → ¬regular k → j ≠ k →
      Disjoint (Z ∩ V j) (Z ∩ V k))
    (K D : ℕ → ℝ) (hK : ∀ n, 0 ≤ K n) (hD : ∀ n, 0 ≤ D n)
    (hcost : ∀ n, 2 * K n * D n ≤ (e (n + 1))⁻¹)
    (hsolve : ∀ n g B, 0 ≤ B →
      (frames (n + 2) (by omega)).toOverlapCoordinates.Bounded (fun j => Z ∩ V j) g B →
      CechCoboundary (S (n + 2)) (fun j => centerOpen Z (V j) (hV j)) g →
      ∃ b, IsCechPrimitive (S (n + 2)) (fun j => centerOpen Z (V j) (hV j)) g b ∧
        (frames (n + 2) (by omega)).toSectionCharts.Bounded b (K n * B))
    (hExt : ∀ n, DegreePolynomialExtension (ι := ι) 𝓘(ℂ, E) Z V regular r (n + 2) (D n))
    (L : ∀ n j k z, regular j → z ∈ Z ∩ V j → z ∈ star k →
      OriginalRegularTaylorModel.{0} (ι := ι) (n + 2))
    (restriction : ∀ n j k z (hj : regular j) (hzj : z ∈ Z ∩ V j) (hzk : z ∈ star k),
      RegularSliceRestriction (fixedSectionStalkCover 𝓘(ℂ, E) Z V hV T) j k sSection
        (L n j k z hj hzj hzk) (Tunit j k z))
    (ordinary : ∀ n j k z (hj : regular j) (hzj : z ∈ Z ∩ V j) (hzk : z ∈ star k),
      OriginalCoefficientTaylorData Z V hV T regular r sSection j k z
        (L n j k z hj hzj hzk) (Tunit j k z) (restriction n j k z hj hzj hzk) M η)
    (coordinateMatch : ∀ n j k z (hj : regular j) (hzj : z ∈ Z ∩ V j) (hzk : z ∈ star k),
      OriginalPrincipalCoordinateCompatibility V hV T (graded (n + 2) (by omega))
        (frames (n + 2) (by omega)) j k z (restriction n j k z hj hzj hzk)) :
    ∃ (V' : J → Set X) (u : J → X → EuclideanSpace ℂ ι)
        (T' : J → J → X → Matrix ι ι ℂ)
        (hV' : ∀ j, IsOpen (V' j)) (hV'V : ∀ j, V' j ⊆ V j)
        (hu : ∀ j, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ ι) ∞ (u j) (V' j)),
      Z ⊆ ⋃ j, V' j ∧
      (∀ j x, x ∈ V' j → (u j x = 0 ↔ x ∈ Z)) ∧
      (∀ (j : J) (p : X) (hp : p ∈ Z ∩ V' j),
        Ideal.span (Set.range (manifoldPointCoordinates (V' j) (hV' j) (u j) (hu j) p hp.2)) =
          centerStalkIdeal 𝓘(ℂ, E) Z p ∧
        ∀ i, manifoldPointCoordinates (V' j) (hV' j) (u j) (hu j) p hp.2 i -
          manifoldPointCoordinates (V j) (hV j) (s j) (hs j) p (hV'V j hp.2) i ∈
            centerStalkIdeal 𝓘(ℂ, E) Z p ^ 2) ∧
      (∀ j k, IsLocallyConstant (fun x : ↥(V' j ∩ V' k) => T' j k x)) ∧
      (∀ j k x, x ∈ V' j ∩ V' k → ∃ U : Matrix.unitaryGroup ι ℂ, U.val = T' j k x) ∧
      (∀ (j k : J) (p : StalkOverlapPoints Z V j k),
        (p : X) ∈ V' j ∩ V' k → T' j k (p : X) = T j k p) ∧
      (∀ j k x, x ∈ V' j ∩ V' k →
        (fun i => u j x i) = (T' j k x).mulVec (fun i => u k x i)) ∧
      (∀ j x, x ∈ V' j → T' j j x = 1) ∧
      ∀ j k l x, x ∈ V' j ∩ V' k ∩ V' l → T' j k x * T' k l x = T' j l x := by
  let raw (n : ℕ) := Classical.choice (infiniteType n)
  let background (n : ℕ) :=
    (raw n).classicalDataOfLocalLaws 𝓘(ℂ, E) V hV T hsSection hT S graded Tunit hTunit
      frames parallel
      (localLaws.steinPower (raw n).neighborhood (raw n).isOpen (raw n).indexMap
        (raw n).subordinate (raw n).chartAdmissible)
      (localLaws.monomial (raw n).neighborhood (raw n).isOpen (raw n).indexMap
        (raw n).subordinate)
  have hgenSection : ∀ j k (p : StalkOverlapPoints Z V j k),
      Ideal.span (Set.range (fun i => sectionPointRestriction 𝓘(ℂ, E) (V j) (p : X)
        p.property.2.1 (sSection j i))) = centerStalkIdeal 𝓘(ℂ, E) Z (p : X) := by
    intro j k p
    exact hgen j p ⟨p.property.1, p.property.2.1⟩
  exact finite_linearization_of_classical_coefficient_inputs
    Z V hV T regular r s hs hs0 hgen hnoeth hZ hZcover
    (fun j k => hT.isLocallyConstant V T j k) hTdiag
    (fun j k l p hp => hT.cocycle j k l ⟨p, hp.1⟩ hp.2.1.1 hp.2.1.2 hp.2.2)
    (fun j k p => ⟨Tunit j k (p : X), hTunit j k p⟩) hszero
    e M R₀ η he Bdiv α hBdiv hα hpoly hsub hM hR₀ hη hRη hts
    (fun n => S (n + 2)) (fun j => centerOpen Z (V j) (hV j))
    (fun n => (graded (n + 2) (by omega)).toPrincipalRealization V hV T)
    (fun n => (graded (n + 2) (by omega)).faithful V hV T sSection hgenSection)
    (fun n => (raw n).toRefinedWitness 𝓘(ℂ, E) V hV T hsSection (by omega)
      hT S graded (background n))
    (fun n x ht => (graded (n + 2) (by omega)).cocycle V hV T x ht)
    (fun n => (frames (n + 2) (by omega)).toSectionCharts)
    (fun n => (graded (n + 2) (by omega)).sectionCoefficientEvaluation 𝓘(ℂ, E) V hV T
      (S (n + 2)) (frames (n + 2) (by omega)).toSectionCharts
      sSection hsSection (evaluate (n + 2) (by omega)))
    (fun n => (frames (n + 2) (by omega)).toOverlapCoordinates)
    Tunit star hsmall hcover hsing_star hsing_disjoint
    (fun n x ht => (frames (n + 2) (by omega)).overlap_cocycle _
      ((graded (n + 2) (by omega)).cocycle V hV T x ht))
    K D hK hD hcost hsolve hExt L restriction ordinary
    (fun n x ht j k z hj hzj hzk =>
      (coordinateMatch n j k z hj hzj hzk).discrepancy V hV T x ht)

end

end Ueda

end Component_Theorem38Minimal


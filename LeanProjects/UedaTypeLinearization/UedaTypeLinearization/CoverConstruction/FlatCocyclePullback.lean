module

public import UedaTypeLinearization.CoverConstruction.NormalizationGeometry
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.LocallyConstant.Algebra
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Actual locally constant unitary cocycles, modulo unitary changes of frame.
Overlap functions need not be constant on a disconnected overlap. -/

@[expose] public section
open Set
namespace Ueda.Flat
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {Z J : Type} [TopologicalSpace Z] (V : J → Set Z)

abbrev Cochain := ∀ j, LocallyConstant (V j) Circle
abbrev OverlapFamily := ∀ j k, LocallyConstant ↥(V j ∩ V k) Circle

def cocycleGroup : Subgroup (OverlapFamily V) where
  carrier := {t | ∀ j k l x (hj : x ∈ V j) (hk : x ∈ V k) (hl : x ∈ V l),
    t j k ⟨x, hj, hk⟩ * t k l ⟨x, hk, hl⟩ = t j l ⟨x, hj, hl⟩}
  one_mem' := by intros; simp
  mul_mem' := by
    intro t s ht hs j k l x hj hk hl
    change (t j k _ * s j k _) * (t k l _ * s k l _) = t j l _ * s j l _
    rw [mul_mul_mul_comm, ht j k l x hj hk hl, hs j k l x hj hk hl]
  inv_mem' := by
    intro t ht j k l x hj hk hl
    change (t j k _)⁻¹ * (t k l _)⁻¹ = (t j l _)⁻¹
    rw [← mul_inv, ht j k l x hj hk hl]

abbrev Cocycle := ↥(cocycleGroup V)

theorem Cocycle.law (t : Cocycle V) (j k l : J) (x : Z)
    (hj : x ∈ V j) (hk : x ∈ V k) (hl : x ∈ V l) :
    t.val j k ⟨x, hj, hk⟩ * t.val k l ⟨x, hk, hl⟩ = t.val j l ⟨x, hj, hl⟩ :=
  t.property j k l x hj hk hl

theorem Cocycle.diagonal (t : Cocycle V) (j : J) (x : Z) (hj : x ∈ V j) :
    t.val j j ⟨x, hj, hj⟩ = 1 := by
  have hh := t.law V j j j x hj hj hj
  exact mul_left_cancel (hh.trans (mul_one _).symm)

def Cocycle.ofComplex (τ : J → J → Z → ℂ)
    (hunit : ∀ j k x, x ∈ V j → x ∈ V k → ‖τ j k x‖ = 1)
    (hloc : ∀ j k, IsLocallyConstant (fun x : ↥(V j ∩ V k) => τ j k x.val))
    (hlaw : ∀ j k l x, x ∈ V j → x ∈ V k → x ∈ V l →
      τ j k x * τ k l x = τ j l x) : Cocycle V :=
  ⟨fun j k => ⟨fun x => ⟨τ j k x.val, by
      exact mem_sphere_zero_iff_norm.mpr
        (hunit j k x.val x.property.1 x.property.2)⟩,
    IsLocallyConstant.desc _ ((↑) : Circle → ℂ) (hloc j k) Circle.coe_injective⟩,
    by
      intro j k l x hj hk hl
      apply Circle.ext
      exact hlaw j k l x hj hk hl⟩

def Cocycle.toComplex (t : Cocycle V) (j k : J) (x : Z) : ℂ := by
  classical
  exact if h : x ∈ V j ∩ V k then (t.val j k ⟨x, h⟩ : ℂ) else 1

theorem Cocycle.toComplex_on (t : Cocycle V) (j k : J) (x : Z)
    (hj : x ∈ V j) (hk : x ∈ V k) :
    t.toComplex V j k x = (t.val j k ⟨x, hj, hk⟩ : ℂ) := by
  classical
  exact dif_pos ⟨hj, hk⟩

theorem Cocycle.toComplex_unit (t : Cocycle V) (j k : J) (x : Z) :
    ‖t.toComplex V j k x‖ = 1 := by
  classical
  unfold toComplex
  split_ifs <;> simp

def coboundary : Cochain V →* Cocycle V where
  toFun u := ⟨fun j k => ⟨fun x => u j ⟨x.val, x.property.1⟩ / u k ⟨x.val, x.property.2⟩,
    ((u j).isLocallyConstant.comp_continuous
      (continuous_subtype_val.subtype_mk (fun x => x.property.1))).comp₂
    ((u k).isLocallyConstant.comp_continuous
      (continuous_subtype_val.subtype_mk (fun x => x.property.2))) (· / ·)⟩,
    by intro j k l x hj hk hl; exact div_mul_div_cancel _ _ _⟩
  map_one' := by apply Subtype.ext; funext j k; apply LocallyConstant.ext; intro x; simp
  map_mul' u v := by
    apply Subtype.ext; funext j k; apply LocallyConstant.ext; intro x
    change (u j _ * v j _) / (u k _ * v k _) = (u j _ / u k _) * (v j _ / v k _)
    exact (div_mul_div_comm (u j ⟨x.val, x.property.1⟩)
      (u k ⟨x.val, x.property.2⟩) (v j ⟨x.val, x.property.1⟩)
      (v k ⟨x.val, x.property.2⟩)).symm

def gaugeSubgroup : Subgroup (Cocycle V) := (coboundary V).range

/-- The group of flat bundles trivialized by this cover, with flat frames
identified by locally constant unitary gauges. -/
abbrev Class := Cocycle V ⧸ gaugeSubgroup V

def classOf : Cocycle V →* Class V := QuotientGroup.mk' (gaugeSubgroup V)

theorem classOf_eq_one_iff (t : Cocycle V) :
    classOf V t = 1 ↔ ∃ u : Cochain V, coboundary V u = t := by
  exact QuotientGroup.eq_one_iff t

/-- Torsion supplies a gauge, rather than the false assertion that the
original transition functions are pointwise roots of unity. -/
theorem torsion_gauge (t : Cocycle V) (m : ℕ) (ht : classOf V t ^ m = 1) :
    ∃ u : Cochain V, ∀ j k (x : ↥(V j ∩ V k)),
      t.val j k x ^ m = u j ⟨x.val, x.property.1⟩ / u k ⟨x.val, x.property.2⟩ := by
  have hh : classOf V (t ^ m) = 1 := by rwa [map_pow]
  obtain ⟨u, hu⟩ := (classOf_eq_one_iff V (t ^ m)).mp hh
  refine ⟨u, ?_⟩
  intro j k x
  simpa only [Subgroup.coe_pow, Pi.pow_apply, LocallyConstant.pow_apply,
    coboundary, MonoidHom.coe_mk, OneHom.coe_mk, LocallyConstant.coe_mk] using
    (congrArg (fun s : Cocycle V => s.val j k x) hu).symm

theorem torsion_constant_gauge (t : Cocycle V) (m : ℕ)
    (ht : classOf V t ^ m = 1) (hconn : ∀ j, IsConnected (V j)) :
    ∃ u : J → Circle, ∀ j k (x : ↥(V j ∩ V k)), t.val j k x ^ m = u j / u k := by
  classical
  obtain ⟨u, hu⟩ := torsion_gauge V t m ht
  choose x hx using fun j => (hconn j).nonempty
  refine ⟨fun j => u j ⟨x j, hx j⟩, ?_⟩
  intro j k z
  rw [hu]
  have hj : u j ⟨z.val, z.property.1⟩ = u j ⟨x j, hx j⟩ := by
    letI : ConnectedSpace (V j) := isConnected_iff_connectedSpace.mp (hconn j)
    exact (u j).isLocallyConstant.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ _) (mem_univ _)
  have hk : u k ⟨z.val, z.property.2⟩ = u k ⟨x k, hx k⟩ := by
    letI : ConnectedSpace (V k) := isConnected_iff_connectedSpace.mp (hconn k)
    exact (u k).isLocallyConstant.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ _) (mem_univ _)
  rw [hj, hk]

variable {Y L : Type} [TopologicalSpace Y] (W : L → Set Y)

/-- A genuine continuous map and refinement, with no injectivity or
distance conclusion baked in. -/
structure Refinement where
  map : Y → Z
  continuous : Continuous map
  index : L → J
  subordinate : ∀ l y, y ∈ W l → map y ∈ V (index l)

def Refinement.pull (P : Refinement V W) : Cocycle V →* Cocycle W where
  toFun t := ⟨fun l m => LocallyConstant.comap
    ⟨fun y => ⟨P.map y.val, P.subordinate l y.val y.property.1,
      P.subordinate m y.val y.property.2⟩,
      (P.continuous.comp continuous_subtype_val).subtype_mk _⟩
      (t.val (P.index l) (P.index m)), by
        intro l m n y hl hm hn
        exact t.law V _ _ _ _ (P.subordinate l y hl) (P.subordinate m y hm)
          (P.subordinate n y hn)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def Refinement.pullCochain (P : Refinement V W) (u : Cochain V) : Cochain W :=
  fun l => LocallyConstant.comap
    ⟨fun y => ⟨P.map y.val, P.subordinate l y.val y.property⟩,
      (P.continuous.comp continuous_subtype_val).subtype_mk _⟩ (u (P.index l))

theorem Refinement.pull_coboundary (P : Refinement V W) (u : Cochain V) :
    P.pull V W (coboundary V u) = coboundary W (P.pullCochain V W u) := by
  apply Subtype.ext
  funext l m
  apply LocallyConstant.ext
  intro y
  rfl

def Refinement.pullClass (P : Refinement V W) : Class V →* Class W :=
  QuotientGroup.map _ _ (P.pull V W) (by
    rintro t ⟨u, rfl⟩
    exact ⟨P.pullCochain V W u, (P.pull_coboundary V W u).symm⟩)

@[simp] theorem Refinement.pullClass_mk (P : Refinement V W) (t : Cocycle V) :
    P.pullClass V W (classOf V t) = classOf W (P.pull V W t) := rfl

def homeoRefinement (e : Y ≃ₜ Z) : Refinement V (fun j => e ⁻¹' V j) where
  map := e
  continuous := e.continuous
  index := id
  subordinate := fun _ _ hy => hy

def inverseHomeoRefinement (e : Y ≃ₜ Z) : Refinement (fun j => e ⁻¹' V j) V where
  map := e.symm
  continuous := e.symm.continuous
  index := id
  subordinate := by intro j x hx; simpa using hx

/-- Homeomorphism induces an isomorphism on the actual cocycle quotient.
This applies to the normalization in the locally irreducible case. -/
def homeoClassEquiv (e : Y ≃ₜ Z) : Class V ≃* Class (fun j => e ⁻¹' V j) where
  toFun := (homeoRefinement V e).pullClass _ _
  invFun := (inverseHomeoRefinement V e).pullClass _ _
  left_inv := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H t =>
      change classOf V
        ((inverseHomeoRefinement V e).pull _ _ ((homeoRefinement V e).pull _ _ t)) = classOf V t
      apply congrArg (classOf V)
      apply Subtype.ext
      funext j k
      apply LocallyConstant.ext
      intro x
      change t.val j k ⟨e (e.symm x.val), _⟩ = t.val j k x
      congr 1
      exact Subtype.ext (e.apply_symm_apply x.val)
  right_inv := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H t =>
      change classOf (fun j => e ⁻¹' V j)
        ((homeoRefinement V e).pull _ _ ((inverseHomeoRefinement V e).pull _ _ t)) = _
      apply congrArg (classOf (fun j => e ⁻¹' V j))
      apply Subtype.ext
      funext j k
      apply LocallyConstant.ext
      intro x
      change t.val j k ⟨e.symm (e x.val), _⟩ = t.val j k x
      congr 1
      exact Subtype.ext (e.symm_apply_apply x.val)
  map_mul' := ((homeoRefinement V e).pullClass _ _).map_mul

@[simp] theorem homeoClassEquiv_mk (e : Y ≃ₜ Z) (t : Cocycle V) :
    homeoClassEquiv V e (classOf V t) =
      classOf (fun j => e ⁻¹' V j) ((homeoRefinement V e).pull _ _ t) := rfl

theorem locallyConstant_of_open_cover {S I B : Type} [TopologicalSpace S]
    (U : I → Set S) (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (f : S → B) (hf : ∀ i, IsLocallyConstant (fun x : U i => f x.val)) :
    IsLocallyConstant f := by
  intro A
  have he : f ⁻¹' A = ⋃ i, Subtype.val '' ((fun x : U i => f x.val) ⁻¹' A) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := hcover x
      exact mem_iUnion.mpr ⟨i, ⟨⟨x, hi⟩, hx, rfl⟩⟩
    · intro hx
      obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hx
      exact hy
  rw [he]
  exact isOpen_iUnion (fun i => (hU i).isOpenMap_subtypeVal _ (hf i A))

/-- Descent of a flat trivialization through an open refinement of a
homeomorphism. This is proved directly on locally constant functions. -/
theorem Refinement.descend_gauge (P : Refinement V W) (e : Y ≃ₜ Z)
    (he : ∀ y, P.map y = e y) (hW : ∀ l, IsOpen (W l)) (hcover : ∀ y, ∃ l, y ∈ W l)
    (t : Cocycle V) (v : Cochain W) (hv : P.pull V W t = coboundary W v) :
    ∃ u : Cochain V, coboundary V u = t := by
  classical
  have hsub (j : J) (x : V j) (l : L) (hl : e.symm x.val ∈ W l) :
      x.val ∈ V (P.index l) := by
    have hh := P.subordinate l (e.symm x.val) hl
    simpa only [he, e.apply_symm_apply] using hh
  let F (j : J) (x : V j) (l : L) (hl : e.symm x.val ∈ W l) : Circle :=
    t.val j (P.index l) ⟨x.val, x.property, hsub j x l hl⟩ * v l ⟨e.symm x.val, hl⟩
  have hind (j : J) (x : V j) (l m : L)
      (hl : e.symm x.val ∈ W l) (hm : e.symm x.val ∈ W m) : F j x l hl = F j x m hm := by
    have hvm := congrArg (fun s : Cocycle W => s.val l m ⟨e.symm x.val, hl, hm⟩) hv
    change t.val (P.index l) (P.index m) ⟨P.map (e.symm x.val),
      P.subordinate l _ hl, P.subordinate m _ hm⟩ =
      v l ⟨e.symm x.val, hl⟩ / v m ⟨e.symm x.val, hm⟩ at hvm
    simp only [he, e.apply_symm_apply] at hvm
    dsimp only [F]
    calc
      _ = t.val j (P.index l) ⟨x.val, x.property, hsub j x l hl⟩ *
          ((v l ⟨e.symm x.val, hl⟩ / v m ⟨e.symm x.val, hm⟩) *
            v m ⟨e.symm x.val, hm⟩) := by rw [div_mul_cancel]
      _ = _ := by
        rw [← hvm, ← mul_assoc, t.law V j (P.index l) (P.index m) x.val
          x.property (hsub j x l hl) (hsub j x m hm)]
  choose l hl using hcover
  let u (j : J) (x : V j) := F j x (l (e.symm x.val)) (hl (e.symm x.val))
  have hu (j : J) (x : V j) (m : L) (hm : e.symm x.val ∈ W m) :
      u j x = F j x m hm := hind j x _ m _ hm
  have huloc (j : J) : IsLocallyConstant (u j) := by
    let U (m : L) : Set (V j) := {x | e.symm x.val ∈ W m}
    apply locallyConstant_of_open_cover U
      (fun m => (hW m).preimage (e.symm.continuous.comp continuous_subtypeVal))
      (fun x => ⟨l (e.symm x.val), hl (e.symm x.val)⟩)
    intro m
    let f : U m → ↥(V j ∩ V (P.index m)) :=
      fun x => ⟨x.val.val, x.val.property, hsub j x.val m x.property⟩
    let g : U m → W m := fun x => ⟨e.symm x.val.val, x.property⟩
    have hf : Continuous f :=
      (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
    have hg : Continuous g :=
      (e.symm.continuous.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _
    have hmul := ((t.val j (P.index m)).isLocallyConstant.comp_continuous hf).mul
      ((v m).isLocallyConstant.comp_continuous hg)
    convert hmul using 1
    funext x
    exact hu j x.val m x.property
  refine ⟨fun j => ⟨u j, huloc j⟩, ?_⟩
  apply Subtype.ext
  funext j k
  apply LocallyConstant.ext
  intro x
  change u j ⟨x.val, x.property.1⟩ / u k ⟨x.val, x.property.2⟩ = t.val j k x
  rw [hu j _ (l (e.symm x.val)) (hl _), hu k _ (l (e.symm x.val)) (hl _)]
  dsimp only [F]
  apply (div_eq_iff_eq_mul).mpr
  rw [← mul_assoc]
  rw [t.law V j k (P.index (l (e.symm x.val))) x.val x.property.1 x.property.2
    (hsub j ⟨x.val, x.property.1⟩ _ (hl _))]

theorem Refinement.pullClass_injective (P : Refinement V W) (e : Y ≃ₜ Z)
    (he : ∀ y, P.map y = e y) (hW : ∀ l, IsOpen (W l)) (hcover : ∀ y, ∃ l, y ∈ W l) :
    Function.Injective (P.pullClass V W) := by
  have hker : ∀ q : Class V, P.pullClass V W q = 1 → q = 1 := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H t =>
      intro ht
      obtain ⟨v, hv⟩ := (classOf_eq_one_iff W (P.pull V W t)).mp ht
      exact (classOf_eq_one_iff V t).mpr (P.descend_gauge V W e he hW hcover t v hv.symm)
  intro q r h
  apply div_eq_one.mp
  apply hker
  rw [map_div, h]
  exact div_self' _

end
end Ueda.Flat

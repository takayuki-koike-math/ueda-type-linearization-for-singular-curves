module
public import UedaTypeLinearization.Background.SimplicialFlatCochains

/-! The character map from actual open-star cocycles, its gauge kernel,
and a closed finite-torus embedding for the original quotient topology. -/
@[expose] public section
open Set Topology
namespace Ueda.Simplicial
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n))

theorem edgeForm_one : edgeForm K 1 = 0 := by
  apply Finsupp.lhom_ext'
  intro e
  ext : 1
  simp [edgeForm, edgeValue]

theorem edgeForm_mul (t s : Flat.Cocycle (star K)) :
    edgeForm K (t*s) = edgeForm K t + edgeForm K s := by
  apply Finsupp.lhom_ext'
  intro e
  ext : 1
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, edgeForm_single,
    LinearMap.add_apply]
  rfl

theorem flatPeriods_one : flatPeriods K 1 = 0 := by
  apply LinearMap.ext
  intro q
  obtain ⟨c,rfl⟩ := (Boundaries K).mkQ_surjective q
  change edgeForm K 1 c.val = 0
  rw [edgeForm_one, LinearMap.zero_apply]

theorem flatPeriods_mul (t s : Flat.Cocycle (star K)) :
    flatPeriods K (t*s) = flatPeriods K t + flatPeriods K s := by
  apply LinearMap.ext
  intro q
  obtain ⟨c,rfl⟩ := (Boundaries K).mkQ_surjective q
  change edgeForm K (t*s) c.val = edgeForm K t c.val + edgeForm K s c.val
  rw [edgeForm_mul, LinearMap.add_apply]

def flatCharacter (t : Flat.Cocycle (star K)) : Multiplicative (H1 K) →* Circle where
  toFun c := Additive.toMul (flatPeriods K t c.toAdd)
  map_one' := by change Additive.toMul (flatPeriods K t 0) = 1; rw [map_zero]; rfl
  map_mul' c d := by
    change Additive.toMul (flatPeriods K t (c.toAdd+d.toAdd)) = _
    rw [map_add]
    rfl

theorem flatCharacter_eq_one_iff (t : Flat.Cocycle (star K)) :
    flatCharacter K t = 1 ↔ ∃ u : Flat.Cochain (star K), Flat.coboundary _ u = t := by
  rw [← flatPeriods_zero_iff_gauge]
  constructor
  · intro h
    apply LinearMap.ext
    intro c
    exact DFunLike.congr_fun h (Multiplicative.ofAdd c)
  · intro h
    apply MonoidHom.ext
    intro c
    change Additive.toMul (flatPeriods K t c.toAdd) = 1
    rw [h, LinearMap.zero_apply]
    rfl

variable {I : Type} (g : I → Multiplicative (H1 K))

def finitePeriods : Flat.Cocycle (star K) →* (I → Circle) where
  toFun t i := flatCharacter K t (g i)
  map_one' := by
    funext i
    change Additive.toMul (flatPeriods K 1 _) = 1
    rw [flatPeriods_one, LinearMap.zero_apply]
    rfl
  map_mul' t s := by
    funext i
    change Additive.toMul (flatPeriods K (t*s) _) = _
    rw [flatPeriods_mul, LinearMap.add_apply]
    rfl

theorem finitePeriods_kernel (hg : Subgroup.closure (Set.range g) = ⊤) :
    (finitePeriods K g).ker = Flat.gaugeSubgroup (star K) := by
  ext t
  change finitePeriods K g t = 1 ↔ ∃ u, Flat.coboundary (star K) u = t
  rw [← flatCharacter_eq_one_iff]
  constructor
  · intro h
    apply MonoidHom.eq_of_eqOn_dense hg
    rintro a ⟨i,rfl⟩
    exact congrFun h i
  · intro h
    funext i
    exact DFunLike.congr_fun h (g i)

theorem edgeValue_continuous (e : Edge K) :
    letI := Flat.cocycleTopology (star K)
    Continuous (fun t : Flat.Cocycle (star K) => edgeValue K t e) := by
  letI := Flat.cocycleTopology (star K)
  have h : Continuous (fun t : Flat.Cocycle (star K) =>
      fun i j (x : ↥(star K i ∩ star K j)) => t.val i j x) := continuous_induced_dom
  exact (continuous_apply (edgePoint K e)).comp
    ((continuous_apply e.val.2).comp ((continuous_apply e.val.1).comp h))

theorem edgeForm_continuous (c : OneChains K) :
    letI := Flat.cocycleTopology (star K)
    Continuous (fun t : Flat.Cocycle (star K) => edgeForm K t c) := by
  letI := Flat.cocycleTopology (star K)
  induction c using Finsupp.induction_linear with
  | zero => simpa only [map_zero] using
      (continuous_const : Continuous (fun _ : Flat.Cocycle (star K) => (0 : Additive Circle)))
  | add c d hc hd =>
    convert hc.add hd using 1
    funext t
    exact map_add (edgeForm K t) c d
  | single e a =>
    have h : Continuous (fun t : Flat.Cocycle (star K) =>
        Additive.ofMul (edgeValue K t e)) := edgeValue_continuous K e
    convert h.zsmul a using 1
    funext t
    exact Finsupp.linearCombination_single ℤ a e

theorem flatPeriods_continuous (c : H1 K) :
    letI := Flat.cocycleTopology (star K)
    Continuous (fun t : Flat.Cocycle (star K) => flatPeriods K t c) := by
  obtain ⟨z,rfl⟩ := (Boundaries K).mkQ_surjective c
  exact edgeForm_continuous K z.val

theorem finitePeriods_continuous :
    letI := Flat.cocycleTopology (star K)
    Continuous (finitePeriods K g) := by
  letI := Flat.cocycleTopology (star K)
  apply continuous_pi
  intro i
  exact flatPeriods_continuous K (g i).toAdd

def finiteClassPeriods (hg : Subgroup.closure (Set.range g) = ⊤) :
    Flat.Class (star K) →* (I → Circle) :=
  QuotientGroup.lift _ (finitePeriods K g) (finitePeriods_kernel K g hg).ge

theorem finiteClassPeriods_injective (hg : Subgroup.closure (Set.range g) = ⊤) :
    Function.Injective (finiteClassPeriods K g hg) := by
  have hz : ∀ q, finiteClassPeriods K g hg q = 1 → q = 1 := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H t =>
      intro ht
      apply (Flat.classOf_eq_one_iff (star K) t).mpr
      exact (finitePeriods_kernel K g hg ▸ ht : t ∈ Flat.gaugeSubgroup (star K))
  intro q r h
  apply div_eq_one.mp
  apply hz
  rw [map_div,h,div_self']

theorem finiteClassPeriods_continuous (hg : Subgroup.closure (Set.range g) = ⊤) :
    letI := Flat.classTopology (star K)
    Continuous (finiteClassPeriods K g hg) := by
  letI := Flat.classTopology (star K)
  exact continuous_coinduced_dom.mpr (finitePeriods_continuous K g)

theorem starClass_finiteTorus_embedding [LocallyConnectedSpace (Realization K)] :
    letI := Flat.classTopology (star K)
    ∃ (m : ℕ) (f : Flat.Class (star K) →* (Fin m → Circle)), IsClosedEmbedding f := by
  letI := Flat.classTopology (star K)
  letI := Flat.class_compactSpace (star K) (star_isOpen K)
  letI : Group.FG (Multiplicative (H1 K)) :=
    AddGroup.fg_iff_mul_fg.mp (h1_finitely_generated K)
  obtain ⟨S,hS⟩ := Group.exists_of_isMulFG (Multiplicative (H1 K))
  let e := (Fintype.equivFin S).symm
  let g : Fin (Fintype.card S) → Multiplicative (H1 K) := fun i => (e i).val
  have hr : Set.range g = (S : Set (Multiplicative (H1 K))) := by
    ext a
    constructor
    · rintro ⟨i,rfl⟩; exact (e i).property
    · intro ha
      obtain ⟨i,hi⟩ := e.surjective ⟨a,ha⟩
      exact ⟨i,congrArg Subtype.val hi⟩
  have hg : Subgroup.closure (Set.range g) = ⊤ := hr ▸ hS
  exact ⟨Fintype.card S,finiteClassPeriods K g hg,
    (finiteClassPeriods_continuous K g hg).isClosedEmbedding
      (finiteClassPeriods_injective K g hg)⟩

end
end Ueda.Simplicial

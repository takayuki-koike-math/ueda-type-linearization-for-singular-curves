module
public import UedaTypeLinearization.Background.FlatSimplyConnectedTriviality
public import UedaTypeLinearization.Background.FlatRefinementClosedEmbedding

/-! Change of open cover by actual local gauges. The gauges are obtained
from path lifting on simply connected members; their ratios are glued
as locally constant functions. No character or metric is assumed. -/
@[expose] public section
open Set Topology
namespace Ueda.Flat
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {Z J L : Type} [TopologicalSpace Z]
  (V : J → Set Z) (W : L → Set Z)

def restrictCover (S : Set Z) : J → Set S := fun j => Subtype.val ⁻¹' V j

def restrictRefinement (S : Set Z) : Refinement V (restrictCover V S) where
  map := Subtype.val
  continuous := continuous_subtypeVal
  index := id
  subordinate := fun _ _ h => h

def commonCover : L × J → Set Z := fun a => W a.1 ∩ V a.2

def commonLeft : Refinement V (commonCover V W) where
  map := id
  continuous := continuous_id
  index := Prod.snd
  subordinate := fun _ _ h => h.2

def commonRight : Refinement W (commonCover V W) where
  map := id
  continuous := continuous_id
  index := Prod.fst
  subordinate := fun _ _ h => h.1

structure LocalGauges (t : Cocycle V) where
  gauge : ∀ l, Cochain (restrictCover V (W l))
  equation : ∀ l, coboundary _ (gauge l) =
    (restrictRefinement V (W l)).pull _ _ t

variable {V : J → Set Z} {W : L → Set Z} {t : Cocycle V}

theorem LocalGauges.ratio (u : LocalGauges V W t) (l : L) (j k : J)
    (x : Z) (hl : x ∈ W l) (hj : x ∈ V j) (hk : x ∈ V k) :
    u.gauge l j ⟨⟨x, hl⟩, hj⟩ / u.gauge l k ⟨⟨x, hl⟩, hk⟩ =
      t.val j k ⟨x, hj, hk⟩ := by
  exact congrArg (fun s : Cocycle (restrictCover V (W l)) =>
    s.val j k ⟨⟨x, hl⟩, hj, hk⟩) (u.equation l)

theorem LocalGauges.ratio_independent (u : LocalGauges V W t) (l m : L) (j k : J)
    (x : Z) (hl : x ∈ W l) (hm : x ∈ W m) (hj : x ∈ V j) (hk : x ∈ V k) :
    u.gauge m j ⟨⟨x, hm⟩, hj⟩ / u.gauge l j ⟨⟨x, hl⟩, hj⟩ =
      u.gauge m k ⟨⟨x, hm⟩, hk⟩ / u.gauge l k ⟨⟨x, hl⟩, hk⟩ := by
  have h := (u.ratio m j k x hm hj hk).trans (u.ratio l j k x hl hj hk).symm
  apply (div_eq_iff_eq_mul).mpr
  have hh := (div_eq_iff_eq_mul).mp h
  calc
    _ = (u.gauge l j ⟨⟨x, hl⟩, hj⟩ / u.gauge l k ⟨⟨x, hl⟩, hk⟩) *
        u.gauge m k ⟨⟨x, hm⟩, hk⟩ := hh
    _ = _ := by simp only [div_eq_mul_inv]; ac_rfl

variable (hc : ∀ x, ∃ j, x ∈ V j)

def LocalGauges.transitionValue (u : LocalGauges V W t) (l m : L)
    (x : ↥(W l ∩ W m)) : Circle :=
  u.gauge m ((hc x.val).choose) ⟨⟨x.val, x.property.2⟩, (hc x.val).choose_spec⟩ /
    u.gauge l ((hc x.val).choose) ⟨⟨x.val, x.property.1⟩, (hc x.val).choose_spec⟩

theorem LocalGauges.transitionValue_eq (u : LocalGauges V W t) (l m : L)
    (x : ↥(W l ∩ W m)) (j : J) (hj : x.val ∈ V j) :
    u.transitionValue hc l m x =
      u.gauge m j ⟨⟨x.val, x.property.2⟩, hj⟩ /
        u.gauge l j ⟨⟨x.val, x.property.1⟩, hj⟩ :=
  u.ratio_independent l m _ j x.val x.property.1 x.property.2 _ hj

theorem LocalGauges.transitionValue_locallyConstant (hV : ∀ j, IsOpen (V j))
    (u : LocalGauges V W t) (l m : L) :
    IsLocallyConstant (u.transitionValue hc l m) := by
  let U (j : J) : Set ↥(W l ∩ W m) := Subtype.val ⁻¹' V j
  apply locallyConstant_of_open_cover U
    (fun j => (hV j).preimage continuous_subtypeVal)
    (fun x => hc x.val)
  intro j
  let f : U j → restrictCover V (W m) j :=
    fun x => ⟨⟨x.val.val, x.val.property.2⟩, x.property⟩
  let g : U j → restrictCover V (W l) j :=
    fun x => ⟨⟨x.val.val, x.val.property.1⟩, x.property⟩
  have hf : Continuous f := by fun_prop
  have hg : Continuous g := by fun_prop
  have h := ((u.gauge m j).isLocallyConstant.comp_continuous hf).div
    ((u.gauge l j).isLocallyConstant.comp_continuous hg)
  convert h using 1
  funext x
  exact u.transitionValue_eq hc l m x.val j x.property

def LocalGauges.transition (hV : ∀ j, IsOpen (V j))
    (u : LocalGauges V W t) : Cocycle W :=
  ⟨fun l m => ⟨u.transitionValue hc l m,
    u.transitionValue_locallyConstant hc hV l m⟩, by
      intro l m n x hl hm hn
      change u.transitionValue hc l m ⟨x, hl, hm⟩ *
        u.transitionValue hc m n ⟨x, hm, hn⟩ =
        u.transitionValue hc l n ⟨x, hl, hn⟩
      simp only [LocalGauges.transitionValue]
      rw [mul_comm]
      exact div_mul_div_cancel _ _ _⟩

def LocalGauges.commonGauge (u : LocalGauges V W t) : Cochain (commonCover V W) :=
  fun a => ⟨fun x => u.gauge a.1 a.2 ⟨⟨x.val, x.property.1⟩, x.property.2⟩,
    (u.gauge a.1 a.2).isLocallyConstant.comp_continuous (by fun_prop)⟩

theorem LocalGauges.common_equation (hV : ∀ j, IsOpen (V j))
    (u : LocalGauges V W t) :
    coboundary _ u.commonGauge = (commonLeft V W).pull _ _ t /
      (commonRight V W).pull _ _ (u.transition hc hV) := by
  apply Subtype.ext
  funext a b
  apply LocallyConstant.ext
  intro x
  change u.gauge a.1 a.2 ⟨⟨x.val, x.property.1.1⟩, x.property.1.2⟩ /
    u.gauge b.1 b.2 ⟨⟨x.val, x.property.2.1⟩, x.property.2.2⟩ =
    t.val a.2 b.2 ⟨x.val, x.property.1.2, x.property.2.2⟩ /
    u.transitionValue hc a.1 b.1 ⟨x.val, x.property.1.1, x.property.2.1⟩
  rw [u.transitionValue_eq hc _ _ _ b.2 x.property.2.2,
    ← u.ratio a.1 a.2 b.2 x.val x.property.1.1 x.property.1.2 x.property.2.2]
  exact (div_div_div_cancel_right _ _ _).symm

theorem LocalGauges.common_class_eq (hV : ∀ j, IsOpen (V j))
    (u : LocalGauges V W t) :
    (commonLeft V W).pullClass _ _ (classOf V t) =
      (commonRight V W).pullClass _ _ (classOf W (u.transition hc hV)) := by
  apply div_eq_one.mp
  rw [Refinement.pullClass_mk, Refinement.pullClass_mk, ← map_div]
  exact (classOf_eq_one_iff _ _).mpr ⟨u.commonGauge, u.common_equation hc hV⟩

variable (V W)

include hc in
theorem exists_localGauges_of_simplyConnected (hV : ∀ j, IsOpen (V j))
    (hW : ∀ l, IsOpen (W l)) [LocallyPathConnectedSpace Z]
    (hsc : ∀ l, SimplyConnectedSpace (W l)) (t : Cocycle V) :
    Nonempty (LocalGauges V W t) := by
  have he (l : L) : ∃ u : Cochain (restrictCover V (W l)), coboundary _ u =
      (restrictRefinement V (W l)).pull _ _ t := by
    letI := hsc l
    letI := (hW l).locallyPathConnectedSpace
    exact Cocycle.exists_gauge_of_simplyConnected _
      (fun j => (hV j).preimage continuous_subtypeVal) (fun x => hc x.val) _
  choose u hu using he
  exact ⟨⟨u, hu⟩⟩

end
end Ueda.Flat

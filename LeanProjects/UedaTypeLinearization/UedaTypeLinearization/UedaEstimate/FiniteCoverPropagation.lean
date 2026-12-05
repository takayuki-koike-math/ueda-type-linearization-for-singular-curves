module
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Tactic

/-! Uniform propagation along the nerve of a finite open cover.
The cover constant is constructed from finitely many actual overlap paths. -/

@[expose] public section
open Set
namespace Ueda.UedaEstimate
noncomputable section
variable {Y I : Type} (W : I → Set Y)

def DeficitTransfer (i j : I) (K : ℝ) : Prop :=
  ∀ (d : I → Y → ℝ) (b : ℝ), 0 ≤ b →
    (∀ i x, x ∈ W i → 0 ≤ d i x) →
    (∀ i x y, x ∈ W i → y ∈ W i → d i y ≤ 5 * d i x) →
    (∀ i j x, x ∈ W i → x ∈ W j → d j x ≤ d i x + b) →
    ∀ x y, x ∈ W i → y ∈ W j → d j y ≤ K * (d i x + b)

theorem path_deficit_transfer {i j : I}
    (hpath : Relation.TransGen (fun i j => (W i ∩ W j).Nonempty) i j) :
    ∃ K : ℝ, 1 ≤ K ∧ DeficitTransfer W i j K := by
  induction hpath with
  | @single j hij =>
    refine ⟨25, by norm_num, ?_⟩
    intro d b hb hd hl ho x y hx hy
    obtain ⟨z, hzi, hzj⟩ := hij
    have h1 := hl _ x z hx hzi
    have h2 := ho _ _ z hzi hzj
    have h3 := hl _ z y hzj hy
    linarith
  | @tail j k hij hjk ih =>
    obtain ⟨K, hK, htransfer⟩ := ih
    refine ⟨5 * (K + 1), by linarith, ?_⟩
    intro d b hb hd hl ho x y hx hy
    obtain ⟨z, hzj, hzk⟩ := hjk
    have h1 := htransfer d b hb hd hl ho x z hx hzj
    have h2 := ho _ _ z hzj hzk
    have h3 := hl _ z y hzk hy
    have h4 := hd _ x hx
    nlinarith

theorem finite_cover_deficit_constant [TopologicalSpace Y] [PreconnectedSpace Y]
    [Fintype I] (hW : ∀ i, IsOpen (W i)) (hne : ∀ i, (W i).Nonempty)
    (hcover : ∀ y, ∃ i, y ∈ W i) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ i j, DeficitTransfer W i j K := by
  classical
  have hunion : (⋃ i, W i) = univ := by ext y; simp [hcover y]
  have hconn : IsPreconnected (⋃ i, W i) := by rw [hunion]; exact isPreconnected_univ
  have hpath (i j : I) := hconn.transGen_of_iUnion hW i j (hne i) (hne j)
  choose K hK ht using fun i j => path_deficit_transfer W (hpath i j)
  let C := 1 + ∑ i : I, ∑ j : I, K i j
  have hpos (i j : I) : 0 ≤ K i j := le_trans (by norm_num) (hK i j)
  have hsum : 0 ≤ ∑ i : I, ∑ j : I, K i j :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hpos i j))
  refine ⟨C, by dsimp [C]; linarith, ?_⟩
  intro i j d b hb hd hl ho x y hx hy
  have hsmall : K i j ≤ C := by
    have h1 := Finset.single_le_sum (fun k _ => hpos i k) (Finset.mem_univ j)
    have h2 : (∑ k : I, K i k) ≤ ∑ l : I, ∑ k : I, K l k := Finset.single_le_sum
      (fun l _ => Finset.sum_nonneg (fun k _ => hpos l k)) (Finset.mem_univ i)
    dsimp [C]
    linarith
  exact (ht i j d b hb hd hl ho x y hx hy).trans
    (mul_le_mul_of_nonneg_right hsmall (add_nonneg (hd i x hx) hb))

end
end Ueda.UedaEstimate

module
public import UedaTypeLinearization.Normalization.BranchTopology

/-! The points of the global normalization: a curve point and one distinct
branch of a chosen local model. Local discs have actual maps into this set.
No topology or global normalization is assumed. -/
@[expose] public section
open Set Metric Filter Polynomial TopologicalSpace Topology
open scoped Topology Manifold ContDiff
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]

def curveModel (C : Set X) (hC : Geometry.ReducedAnalyticCurve C) (p : C) : SurfaceModel C p.val :=
  Classical.choose (exists_surfaceModel_within C hC p.val p.property univ isOpen_univ (mem_univ _))

def BranchSource (C : Set X) (hC : Geometry.ReducedAnalyticCurve C) :=
  (p : C) × (curveModel C hC p).model.BranchImage

namespace BranchSource
variable {C : Set X} (hC : Geometry.ReducedAnalyticCurve C)

def point (a : BranchSource C hC) : C := a.1

def defaultBranch (p : C) : (curveModel C hC p).model.BranchImage :=
  Classical.choose ((curveModel C hC p).model.distinctBranch_cover (curveModel C hC p).model.origin)

def localDisc (a : BranchSource C hC) (t : baseDisc 1) : BranchSource C hC := by
  classical
  let q := (curveModel C hC a.1).curveDisc a.2 t
  exact if h : q = a.1 then a else ⟨q,defaultBranch hC q⟩

theorem point_localDisc (a : BranchSource C hC) (t : baseDisc 1) :
    point hC (localDisc hC a t) = (curveModel C hC a.1).curveDisc a.2 t := by
  classical
  by_cases h : (curveModel C hC a.1).curveDisc a.2 t = a.1
  · simp [localDisc,h,point]
  · simp [localDisc,h,point]

theorem localDisc_zero (a : BranchSource C hC) :
    localDisc hC a ⟨0, mem_ball_self (by norm_num)⟩ = a := by
  have hq : (curveModel C hC a.1).curveDisc a.2 ⟨0, mem_ball_self (by norm_num)⟩ = a.1 :=
    Subtype.ext ((curveModel C hC a.1).branchDisc_zero a.2)
  simp [localDisc, hq]

theorem localDisc_injective (a : BranchSource C hC) : Function.Injective (localDisc hC a) := by
  intro t u he
  have h := congrArg (point hC) he
  rw [point_localDisc,point_localDisc] at h
  exact (curveModel C hC a.1).curveDisc_embedding a.2 |>.injective h

theorem eq_of_point_eq_of_prime (a b : BranchSource C hC) (he : point hC a = point hC b)
    (hp : (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C (point hC a).val).IsPrime) : a = b := by
  rcases a with ⟨p,a⟩
  rcases b with ⟨q,b⟩
  change p = q at he
  subst q
  have hs := (curveModel C hC p).unique_branch_of_prime hp
  exact congrArg (Sigma.mk p) (hs.elim a b)

theorem localDisc_base_mem (a : BranchSource C hC) (t : baseDisc 1) :
    (point hC (localDisc hC a t)).val ∈ C ∩ (curveModel C hC a.1).domain := by
  rw [point_localDisc]
  exact (curveModel C hC a.1).branchDisc_mem a.2 t.val t.property

theorem localDisc_same_center (a b : BranchSource C hC)
    (hp : point hC a = point hC b) (t u : baseDisc 1)
    (he : localDisc hC a t = localDisc hC b u) : a = b := by
  rcases a with ⟨p,a⟩
  rcases b with ⟨q,b⟩
  change p = q at hp
  subst q
  let S := curveModel C hC p
  have hv := congrArg (point hC) he
  rw [point_localDisc,point_localDisc] at hv
  by_cases h0 : (S.curveDisc a t).val = p.val
  · have ht0 : t.val = 0 := S.branchDisc_injective a t.property
      (mem_ball_self (by norm_num)) (h0.trans (S.branchDisc_zero a).symm)
    have hu0 : u.val = 0 := S.branchDisc_injective b u.property
      (mem_ball_self (by norm_num)) ((congrArg Subtype.val hv).symm.trans
        (h0.trans (S.branchDisc_zero b).symm))
    have ht : t = ⟨0,mem_ball_self (by norm_num)⟩ := Subtype.ext ht0
    have hu : u = ⟨0,mem_ball_self (by norm_num)⟩ := Subtype.ext hu0
    simpa only [ht,hu,localDisc_zero] using he
  · have hroot : (S.model.distinctBranch a).rootMap t = (S.model.distinctBranch b).rootMap u := by
      apply S.rootHomeomorph.injective
      apply Subtype.ext
      exact congrArg (fun q : C => q.val) hv
    have hne : (S.model.distinctBranch a).rootMap t ≠ S.model.origin := by
      intro hz
      exact h0 ((congrArg (fun e => (S.fromRoot e).val) hz).trans S.fromRoot_origin)
    have ha : (S.model.distinctBranch a).rootMap t ∈ a.val := by
      rw [← S.model.distinctBranch_range a]; exact ⟨t,rfl⟩
    have hb : (S.model.distinctBranch a).rootMap t ∈ b.val := by
      rw [hroot, ← S.model.distinctBranch_range b]; exact ⟨u,rfl⟩
    exact congrArg (Sigma.mk p) (S.model.distinctBranch_meet a b _ hne ha hb)

theorem exists_localDisc_of_point_mem (p : C) (a : BranchSource C hC)
    (ha : (point hC a).val ∈ (curveModel C hC p).domain) :
    ∃ (b : (curveModel C hC p).model.BranchImage) (t : baseDisc 1), localDisc hC ⟨p,b⟩ t = a := by
  by_cases he : point hC a = p
  · rcases a with ⟨q,b⟩
    change q = p at he
    subst q
    exact ⟨b,⟨0,mem_ball_self (by norm_num)⟩,localDisc_zero hC _⟩
  · let S := curveModel C hC p
    obtain ⟨b,t,ht,hq⟩ := S.branchDiscs_cover ⟨(point hC a).val, (point hC a).property, ha⟩
    refine ⟨b,⟨t,ht⟩, ?_⟩
    have hpoint : point hC (localDisc hC ⟨p,b⟩ ⟨t,ht⟩) = point hC a := by
      rw [point_localDisc]
      exact Subtype.ext hq
    apply eq_of_point_eq_of_prime hC _ a hpoint
    rw [hpoint]
    exact S.prime_off_center hC _ ⟨(point hC a).property,ha⟩ (fun h => he (Subtype.ext h))

end BranchSource
end
end Ueda.Normalization

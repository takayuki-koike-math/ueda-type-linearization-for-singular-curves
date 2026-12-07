module
public import UedaTypeLinearization.Normalization.SurfaceBranches

/-! Primality of the actual full vanishing ideal implies one local branch.
The finite product of the constructed branch equations, not an assumed
factorization theorem for normalization, is used in the prime ideal. -/
@[expose] public section
open Set Metric Filter Polynomial TopologicalSpace Topology
open scoped Topology Manifold ContDiff BigOperators
namespace Ueda.Normalization
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]
namespace SurfaceModel
variable {C : Set X} {p : X} (S : SurfaceModel C p)

theorem fromRoot_origin : (S.fromRoot S.model.origin).val = p := by
  change (Extension.centeredSurfaceChart p).symm (S.model.preparation.coordinateChange 0) = p
  rw [map_zero, Extension.centeredSurfaceChart_inverse_zero]

def branchGerm (b : S.model.BranchImage) : HolomorphicAlong 𝓘(ℂ, ℂ × ℂ) ({p} : Set X) :=
  Main.scalarPointGerm S.domain S.domain_open (S.branchEquation b)
    (S.branchEquation_holomorphic b) p S.center_mem_domain

theorem branchGerm_product_mem : (∏ b : S.model.BranchImage, S.branchGerm b) ∈
    centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C p := by
  apply (mem_centerStalkIdeal_representative 𝓘(ℂ, ℂ × ℂ) C p _
    (fun q => ∏ b : S.model.BranchImage, S.branchEquation b q) ?_).mpr
  · have hD : ∀ᶠ q in 𝓝 p, q ∈ S.domain := S.domain_open.mem_nhds S.center_mem_domain
    filter_upwards [hD.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q hq hC
    exact S.branchEquation_product_zero q ⟨hC,hq⟩
  · change (Germ.coeRingHom (𝓝ˢ ({p} : Set X))) (fun q => ∏ b : S.model.BranchImage, S.branchEquation b q) =
      (holomorphicAlongSubring 𝓘(ℂ, ℂ × ℂ) ({p} : Set X)).subtype (∏ b, S.branchGerm b)
    rw [map_prod]
    change (Germ.coeRingHom (𝓝ˢ ({p} : Set X))) (fun q => ∏ b : S.model.BranchImage, S.branchEquation b q) =
      ∏ b : S.model.BranchImage, (Germ.coeRingHom (𝓝ˢ ({p} : Set X))) (S.branchEquation b)
    rw [← map_prod]
    congr 1
    ext q
    simp only [Finset.prod_apply]

theorem branchGerm_mem_forces_unique (b : S.model.BranchImage)
    (hb : S.branchGerm b ∈ centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C p) (c : S.model.BranchImage) : b = c := by
  have he := (mem_centerStalkIdeal_representative 𝓘(ℂ, ℂ × ℂ) C p
    (S.branchGerm b) (S.branchEquation b) rfl).mp hb
  have he' : ∀ᶠ q in 𝓝 p, q ∈ C → S.branchEquation b q = 0 := by
    simpa only [nhdsWithin, eventually_inf_principal] using he
  have h0 : (0 : ℂ) ∈ ball 0 (1 : ℝ) := mem_ball_self (by norm_num)
  have hc : Tendsto (S.branchDisc c) (𝓝 (0 : ℂ)) (𝓝 p) := by
    have h := ((S.branchDisc_holomorphic c).continuousOn.continuousAt (isOpen_ball.mem_nhds h0))
    simpa only [S.branchDisc_zero] using h.tendsto
  have heq : ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ ball 0 (1 : ℝ) ∧ S.branchEquation b (S.branchDisc c t) = 0 := by
    filter_upwards [hc.eventually he', (isOpen_ball.mem_nhds h0 : ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ ball 0 (1 : ℝ))] with t ht hball
    exact ⟨hball, ht (S.branchDisc_mem c t hball).1⟩
  have hex : ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      (t ∈ ball 0 (1 : ℝ) ∧ S.branchEquation b (S.branchDisc c t) = 0) ∧ t ≠ 0 :=
    (heq.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨t, ht, ht0⟩ := hex.exists
  let q : ↥(C ∩ S.domain) := ⟨S.branchDisc c t, S.branchDisc_mem c t ht.1⟩
  have hne : S.toRoot q ≠ S.model.origin := by
    intro hz
    have hq : S.branchDisc c t = p := by
      have h := congrArg (fun e => (S.fromRoot e).val) hz
      rw [S.fromRoot_toRoot, S.fromRoot_origin] at h
      exact h
    exact ht0 (S.branchDisc_injective c ht.1 h0 (hq.trans (S.branchDisc_zero c).symm))
  apply S.model.distinctBranch_meet b c (S.toRoot q) hne
  · exact (S.branchEquation_zero_iff b q).mp ht.2
  · exact (S.branchEquation_zero_iff c q).mp (S.branchEquation_on_disc c t ht.1)

theorem unique_branch_of_prime (hp : (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C p).IsPrime) :
    Subsingleton S.model.BranchImage := by
  letI := hp
  obtain ⟨b, _, hb⟩ := Ideal.IsPrime.prod_mem_iff.mp S.branchGerm_product_mem
  exact ⟨fun c d => (S.branchGerm_mem_forces_unique b hb c).symm.trans
    (S.branchGerm_mem_forces_unique b hb d)⟩

theorem separatedMap_injective_of_prime
    (hp : (centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C p).IsPrime) : Function.Injective S.separatedMap := by
  letI := S.unique_branch_of_prime hp
  rintro ⟨b,t⟩ ⟨c,u⟩ he
  have hbc : b = c := Subsingleton.elim _ _
  subst c
  have hr := S.rootHomeomorph.injective he
  exact congrArg (Sigma.mk b) (S.model.distinctBranch_injective b hr)

end SurfaceModel
end
end Ueda.Normalization

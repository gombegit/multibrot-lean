module

public import GeneralMultibrot.ActualFilledPowerComponent

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.ActualFilledPowerComponent
open GeneralMultibrot.UniformBoundedReturnShrinking

namespace GeneralMultibrot.ActualPreimageComponentShrink

set_option maxHeartbeats 1000000

/-- Actual uniform shrinking of every connected component of every
sufficiently high polynomial preimage of a smaller disk around a single
postcritical point, assuming the true critical point never returns and
the true filled set has empty interior. The bound is uniform over all
components and all high iterates. The local degree  ≤ d is not assumed;
it is derived from actual nonrecurrent unicritical ramification. -/
theorem uniform_shrink_single_postcritical_disk {d : ℕ} (hd : 2 ≤ d)
    {c a : ℂ} {R : ℝ} (hR : 0<R)
    (h0 : ∀ p : ℕ,0 < p  →  orbitPoint d c 0 p≠0)
    (havoid : ∀ n,ball a R \ {a}  ⊆  (criticalValueSet d c n)ᶜ)
    (hEmpty : interior (filledJuliaSet d c)=∅) :
    ∀ ε>0,∃ N : ℕ,∀ n≥N,∀ x,
      orbitPoint d c x n ∈ ball a (R*(1/2:ℝ)^d)  → 
      ∀ y ∈ connectedComponentIn ((fun z=>orbitPoint d c z n) ⁻¹' ball a (R*(1/2:ℝ)^d)) x,
        dist x y<ε := by
  intro ε hε
  let M := ‖a‖+R
  have hM : 0 ≤ M := by dsimp [M]; positivity
  obtain ⟨N,hN⟩ := uniform_shrink_bounded_return_maps hd c 0
    (r:=1) (M:=M) one_pos hM hEmpty
    (isCompact_closedBall 0 (1/2:ℝ)) (closedBall_subset_ball (by norm_num)) ε hε
  refine ⟨N,fun n hn x hx y hy=>?_⟩
  let r := R*(1/2:ℝ)^d
  have hrR : r<R := by
    dsimp [r]
    exact mul_lt_of_lt_one_right hR (pow_lt_one₀ (by norm_num) (by norm_num) (by omega : d≠0))
  have hxR : orbitPoint d c x n ∈ ball a R := ball_subset_ball hrR.le hx
  obtain ⟨k,hk,hkd,H,hHol,hHi,hproj,hcomp⟩ := actual_filled_power_component hd hR (havoid n) h0 hxR
  have hsub : (fun z=>orbitPoint d c z n) ⁻¹' ball a r  ⊆ 
      (fun z=>orbitPoint d c z n) ⁻¹' ball a R := preimage_mono (ball_subset_ball hrR.le)
  have hyR : y ∈ connectedComponentIn ((fun z=>orbitPoint d c z n) ⁻¹' ball a R) x :=
    connectedComponentIn_mono x hsub hy
  rw [hcomp] at hyR
  have hxU : x ∈ H '' ball (0:ℂ) 1 := by
    rw [← hcomp]
    exact mem_connectedComponentIn hxR
  obtain ⟨u,hu,huEq⟩ := hxU
  obtain ⟨v,hv,hvEq⟩ := hyR
  have hsmall : ∀ z ∈ ball (0:ℂ) 1,orbitPoint d c (H z) n ∈ ball a r  →  z ∈ closedBall 0 (1/2:ℝ) := by
    intro z hz hF
    rw [hproj z hz,mem_ball_iff_norm,add_sub_cancel_left,norm_mul,norm_real,
      Real.norm_of_nonneg hR.le,norm_pow] at hF
    change R*‖z‖^k<R*(1/2:ℝ)^d at hF
    have hlt : ‖z‖^k<(1/2:ℝ)^d := lt_of_mul_lt_mul_left hF hR.le
    rw [mem_closedBall_zero_iff]
    by_contra! h
    have hpow : (1/2:ℝ)^k ≤ ‖z‖^k := pow_le_pow_left₀ (by norm_num) h.le _
    have hpow' : (1/2:ℝ)^d ≤ (1/2:ℝ)^k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hkd
    exact not_lt_of_ge (hpow'.trans hpow) hlt
  have hu' : u ∈ closedBall 0 (1/2:ℝ) := hsmall u hu (huEq ▸ hx)
  have hySmall : orbitPoint d c y n ∈ ball a r :=
    (connectedComponentIn_subset ((fun z=>orbitPoint d c z n) ⁻¹' ball a r) x) hy
  have hv' : v ∈ closedBall 0 (1/2:ℝ) := hsmall v hv (hvEq ▸ hySmall)
  have hBound : ∀ z ∈ ball (0:ℂ) 1,‖(criticalIter d c)^[n] (H z)‖ ≤ M := by
    intro z hz
    change ‖orbitPoint d c (H z) n‖ ≤ M
    rw [hproj z hz]
    have hnorm := norm_add_le a ((R:ℂ)*z^k)
    rw [norm_mul,norm_real,Real.norm_of_nonneg hR.le,norm_pow] at hnorm
    have hprod : R*‖z‖^k≤R := mul_le_of_le_one_right hR.le
      (pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hz).le)
    exact hnorm.trans (by dsimp [M]; linarith)
  have h := hN n hn H hHol hBound u hu' v hv'
  rwa [huEq,hvEq] at h

end GeneralMultibrot.ActualPreimageComponentShrink

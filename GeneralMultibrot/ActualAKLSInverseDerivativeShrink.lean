/- Genuine shrinking of inverse disk charts at arbitrary orbit times
when the actual filled set has empty interior. No uniform dynamical
expansion is assumed. Koebe quarter turns nonsmall derivatives into
an actual open ball of bounded-orbit points. -/
module
public import GeneralMultibrot.KoebeQuarter
public import GeneralMultibrot.ExteriorCovering

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ExteriorCovering
namespace GeneralMultibrot.ActualAKLSInverseDerivativeShrink
set_option maxHeartbeats 2200000

theorem actual_bounded_orbit_subsequence_filled {d:ℕ}(hd:2≤d)
    {c z:ℂ}{n:ℕ→ℕ}(hn:Tendsto n atTop atTop){B:ℝ}
    (hB:∀j:ℕ,‖((criticalIter d c)^[n j]) z‖≤B):
    z∈filledJuliaSet d c:=by
  by_contra hz
  have hp:=greenPotential_pos_of_not_mem_filled hd hz
  have hdR:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  have hPow:Tendsto (fun j:ℕ=>(d:ℝ)^(n j)) atTop atTop:=
    (tendsto_pow_atTop_atTop_of_one_lt hdR).comp hn
  have hG:Tendsto (fun j:ℕ=>greenPotential d c (((criticalIter d c)^[n j]) z))
      atTop atTop:=by
    refine (hPow.const_mul_atTop hp).congr ?_
    intro j
    rw [greenPotential_iterate d hd c z (n j)]
    ring
  let C:=Real.log (max 1 B)+Real.log (1+‖c‖)
  have hBound(j:ℕ):greenPotential d c (((criticalIter d c)^[n j]) z)≤C:=by
    have he:=greenPotential_error d hd c (((criticalIter d c)^[n j]) z)
    unfold logPlus at he
    have hL:=Real.log_le_log (zero_lt_one.trans_le (le_max_left (1:ℝ) _))
      (max_le_max le_rfl (hB j))
    dsimp [C]
    linarith [neg_le_of_abs_le he]
  obtain ⟨j,hj⟩:=(hG.eventually_gt_atTop C).exists
  exact (hBound j).not_gt hj

/-- Any bounded-image univalent inverse disks based at one true point
and iterated to times tending to infinity must have derivative → 0
if the true filled set has empty interior. -/
theorem actual_inverse_disks_derivative_shrink {d:ℕ}(hd:2≤d)
    {c x:ℂ}(hK:interior (filledJuliaSet d c)=∅)
    {n:ℕ→ℕ}(hn:Tendsto n atTop atTop)(g:ℕ→ℂ→ℂ)
    (hg:∀j,DifferentiableOn ℂ (g j) (ball (0:ℂ) 1))
    (hInj:∀j,InjOn (g j) (ball (0:ℂ) 1))(h0:∀j,g j 0=x)
    {B:ℝ}(hB:∀j,∀z∈ball (0:ℂ) 1,‖((criticalIter d c)^[n j]) (g j z)‖≤B):
    Tendsto (fun j=>‖deriv (g j) 0‖) atTop (𝓝 0):=by
  apply tendsto_order.2
  refine ⟨fun r hr=>Eventually.of_forall fun j=>hr.trans_le (norm_nonneg _),?_⟩
  intro ε hε
  by_contra hno
  obtain ⟨s,hs,hS⟩:=exists_seq_forall_of_frequently (not_eventually.1 hno)
  have hAll:ball x (ε/4)⊆filledJuliaSet d c:=by
    intro w hw
    apply actual_bounded_orbit_subsequence_filled hd (hn.comp hs)
    intro j
    have hQ:=GeneralMultibrot.KoebeQuarter.quarter' (by norm_num:0<(1:ℝ)) (hg (s j)) (hInj (s j))
    have hRad:ε/4≤1*‖deriv (g (s j)) 0‖/4:=by
      have he:=le_of_not_gt (hS j)
      linarith
    have hQ':w∈g (s j) '' ball (0:ℂ) 1:=hQ (h0 (s j) ▸ ball_subset_ball hRad hw)
    obtain ⟨z,hz,rfl⟩:=hQ'
    exact hB (s j) z hz
  have hInt:ball x (ε/4)⊆interior (filledJuliaSet d c):=interior_maximal hAll isOpen_ball
  have hx:=hInt (mem_ball_self (by positivity:0<ε/4))
  rw [hK] at hx
  exact hx

end GeneralMultibrot.ActualAKLSInverseDerivativeShrink

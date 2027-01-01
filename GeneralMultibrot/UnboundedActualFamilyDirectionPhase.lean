/- The unit critical direction power is exactly the genuine
multipler argument divided by the actual disk chart rotation.
This controls the center limit of the normalized coordinate. -/
module
public import GeneralMultibrot.UnboundedActualFamilyNormalizedCircle
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.CriticalValueBlaschkeMotion
open ActualBasinBlaschke BasinBlaschkeReal
set_option maxHeartbeats 1800000

theorem Family.direction_power {k p:ℕ} (hk:0<k) {H:Set ℂ}(F:Family (k+1) p H)(s:H)
    (hμ:cycleMultiplier (k+1) (s:ℂ) (F.a s) p≠0):
    cycleMultiplier (k+1) (s:ℂ) (F.a s) p/‖cycleMultiplier (k+1) (s:ℂ) (F.a s) p‖=
      F.χ s*(-(F.u s/‖F.u s‖))^k := by
  let d:=k+1
  have hd:2≤d:=by dsimp [d];omega
  let B:=F.returnMap s
  let r:ℝ:=‖F.u s‖
  let η:ℂ:=F.u s/‖F.u s‖
  let μ:=cycleMultiplier d (s:ℂ) (F.a s) p
  obtain ⟨η₀,P,hη₀,hr0,hr1,hηEq,hMu,hNorm,hZ,hPB,hSemi⟩:=F.normalized_closed_product hk s hμ
  have hU:F.u s=η*(r:ℂ):=by dsimp [η,r];rw [div_mul_cancel₀ _ (by exact_mod_cast hr0.ne')]
  obtain ⟨hu,hv,hχ,hvc,hCrit,hV,hData⟩:=F.data s
  have hRel:∀ z∈ball (0:ℂ) 1,m (F.v s) (B z)=F.χ s*(m (F.u s) z)^d:=by
    intro z hz
    have hIn:F.χ s*(m (F.u s) z)^d∈ball (0:ℂ) 1:=by
      rw [mem_ball_zero_iff,norm_mul,hχ,one_mul,norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 (m_maps hu hz)) (by dsimp [d];omega)
    change m (F.v s) (m (-F.v s) (F.χ s*(m (F.u s) z)^d))=_
    have hv':‖-F.v s‖<1:=by simpa using hv
    simpa using m_inv hv' hIn
  have hBh:=F.disk_holo hd s
  have hB0:=F.disk_zero hd s
  have hBc:=F.disk_zero_deriv hd s
  have hM:=blaschke_multiplier hu hv hBh hB0 hRel
  have hMn:=blaschke_multiplier_norm hd hu hv hχ hV hBh hB0 hRel
  rw [hBc] at hM hMn
  have hvNorm:‖F.v s‖=r^d:=by simpa [r,norm_mul,norm_pow,hχ] using congrArg norm hV
  have hV2:‖F.v s‖^2=r^(2*d):=by rw [hvNorm,←pow_mul,Nat.mul_comm]
  have hα:0<1-r^(2*d):=sub_pos.2 (pow_lt_one₀ hr0.le hr1 (by dsimp [d];omega))
  have hαC:((1-r^(2*d):ℝ):ℂ)≠0:=by exact_mod_cast hα.ne'
  let κ₀:=F.χ s*(-η)^k
  have hM':((1-r^(2*d):ℝ):ℂ)*μ=κ₀*((d:ℂ)*(r:ℂ)^k*((1-r^2:ℝ):ℂ)):=by
    rw [hV2] at hM
    have hp:(-F.u s)^(d-1)=(-η)^k*(r:ℂ)^k:=by rw [hU,←neg_mul,mul_pow] <;> simp [d]
    rw [hp] at hM
    push_cast at hM ⊢
    dsimp [κ₀,μ,r,d] at hM ⊢
    linear_combination hM
  have hMn':((1-r^(2*d):ℝ):ℂ)*((‖μ‖:ℝ):ℂ)=(d:ℂ)*(r:ℂ)^k*((1-r^2:ℝ):ℂ):=by
    exact_mod_cast hMn
  have he:μ=κ₀*(‖μ‖:ℂ):=by
    apply mul_left_cancel₀ hαC
    rw [hM',←hMn']
    ring
  change μ/(‖μ‖:ℂ)=κ₀
  exact (div_eq_iff (by exact_mod_cast norm_ne_zero_iff.2 hμ)).2 he

end GeneralMultibrot.CriticalValueBlaschkeMotion

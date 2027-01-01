/-
A global parent-period multiplier on the actual child unit disk has
an analytic scaled logarithm of strictly positive real part, fixed
at the genuine near-root anchor. The normalization is exact and
preserves the full complex phase.
-/
module
public import GeneralMultibrot.UnboundedCenterMultiplierAnchor

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedCenterScaledLog
set_option maxHeartbeats 1700000

theorem actual_scaled_log_with_anchor {k:ℕ} (hk:0<k) {ξ v:ℂ} (hξ:‖ξ‖=1)
    {g:ℂ→ℂ} (hg:AnalyticOnNhd ℂ g (ball 0 1))
    (hRep:∀w∈ball (0:ℂ) 1,1<‖g w‖)
    {w₀:ℂ} (hw₀:w₀∈ball (0:ℂ) 1)
    (hG:g w₀=ξ*exp (v/(k:ℂ)^2)):
    ∃ L:ℂ→ℂ,DifferentiableOn ℂ L (ball 0 1) ∧
      (∀w∈ball (0:ℂ) 1,0<(L w).re) ∧ L w₀=v ∧
      (∀w∈ball (0:ℂ) 1,g w=ξ*exp (L w/(k:ℂ)^2)):=by
  let U:=ball (0:ℂ) 1
  have hξ0:ξ≠0:=norm_ne_zero_iff.1 (by rw [hξ];norm_num)
  have hkC:(k:ℂ)≠0:=Nat.cast_ne_zero.2 hk.ne'
  let G:=fun w=>g w/ξ
  have hGa:AnalyticOnNhd ℂ G U:=fun w hw=>(hg w hw).div_const
  have hGne:∀w∈U,G w≠0:=fun w hw=>div_ne_zero (norm_pos_iff.1 (zero_lt_one.trans (hRep w hw))) hξ0
  let _ : ContractibleSpace U:=(convex_ball (0:ℂ) 1).contractibleSpace ⟨0,mem_ball_self one_pos⟩
  have hSimply:IsSimplyConnected U:=inferInstanceAs (SimplyConnectedSpace U)
  obtain ⟨F,hF,he⟩:=Complex.exists_continuousOn_eqOn_exp_comp hSimply isOpen_ball hGa.continuousOn
    (by rintro ⟨w,hw,hzero⟩;exact hGne w hw hzero)
  have hExp:∀w∈U,exp (F w)=G w:=he
  have hFd:DifferentiableOn ℂ F U:=by
    intro w hw
    have hh:(fun u=>exp (F u))=ᶠ[𝓝 w] G:=(isOpen_ball.eventually_mem hw).mono hExp
    exact (HasDerivAt.of_comp_left (hF.continuousAt (isOpen_ball.mem_nhds hw))
      (Complex.hasDerivAt_exp (F w)) ((hGa w hw).differentiableAt.hasDerivAt)
      (Complex.exp_ne_zero _) hh).differentiableAt.differentiableWithinAt
  let L:=fun w=>(k:ℂ)^2*(F w-F w₀)+v
  have hLd:DifferentiableOn ℂ L U:=((hFd.sub_const _).const_mul _).add_const _
  have hL0:L w₀=v:=by simp [L]
  have hNorm:∀w∈U,g w=ξ*exp (L w/(k:ℂ)^2):=by
    intro w hw
    have hLdiv:L w/(k:ℂ)^2=F w-F w₀+v/(k:ℂ)^2:=by dsimp [L];field_simp [hkC]
    rw [hLdiv,exp_add,exp_sub,hExp _ hw,hExp _ hw₀]
    have hh:G w₀=exp (v/(k:ℂ)^2):=by unfold G;rw [hG];field_simp
    rw [hh,div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
    change g w=ξ*(g w/ξ)
    field_simp [hξ0]
  refine ⟨L,hLd,?_,hL0,hNorm⟩
  intro w hw
  have h:=congrArg norm (hNorm w hw)
  rw [norm_mul,hξ,one_mul,norm_exp] at h
  have hp:0<(L w/(k:ℂ)^2).re:=Real.one_lt_exp_iff.1 (h ▸ hRep w hw)
  rw [←Nat.cast_pow,div_natCast_re] at hp
  exact (div_pos_iff_of_pos_right (by exact_mod_cast Nat.pow_pos hk : (0:ℝ)<(↑(k^2:ℕ):ℝ))).1 hp

end GeneralMultibrot.UnboundedCenterScaledLog

/- A nonzero point of the actual local physical phase can be
expanded to one compact fundamental radial shell while remaining
in the phase. Exact QC germ equality on that shell then propagates
to every punctured near-contact phase point by the true homothetic
return. -/
module
public import GeneralMultibrot.ActualAKLSPhaseTrace

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualAKLSContactGapAssignment
open GeneralMultibrot.ActualAKLSPhaseTrace
namespace GeneralMultibrot.ActualAKLSPhaseShellExpansion
set_option maxHeartbeats 4500000

theorem actual_expanding_shell_point {a w:ℂ}(ha:1<‖a‖)(hw:0<‖w‖)
    {ρ:ℝ}(hρ:0<ρ)(hwR:‖w‖≤ρ):
    ∃k:ℕ,ρ/‖a‖≤‖a^k*w‖∧‖a^k*w‖≤ρ∧
      ∀j≤k,‖a^j*w‖≤ρ:=by
  have ha0:0<‖a‖:=zero_lt_one.trans ha
  have hT:Tendsto (fun j:ℕ=>‖a‖^j*‖w‖) atTop atTop:=
    (tendsto_pow_atTop_atTop_of_one_lt ha).atTop_mul_const hw
  have hEx:∃k:ℕ,ρ/‖a‖≤‖a^k*w‖:=by
    obtain ⟨k,hk⟩:∃k:ℕ,ρ/‖a‖≤‖a‖^k*‖w‖:=(hT.eventually (eventually_ge_atTop _)).exists
    exact ⟨k,by rw [norm_mul,norm_pow];exact hk⟩
  let k:=Nat.find hEx
  have hk:ρ/‖a‖≤‖a^k*w‖:=Nat.find_spec hEx
  have hKR:‖a^k*w‖≤ρ:=by
    by_cases h:k=0
    · simpa [h] using hwR
    · have hk':k-1<k:=by omega
      have hBefore:‖a^(k-1)*w‖<ρ/‖a‖:=lt_of_not_ge (Nat.find_min hEx hk')
      have he:k-1+1=k:=by omega
      rw [←he,pow_succ',mul_assoc,norm_mul]
      exact (mul_lt_mul_of_pos_left hBefore ha0).le.trans (by rw [mul_comm,div_mul_cancel₀ _ ha0.ne'])
  refine ⟨k,hk,hKR,?_⟩
  intro j hj
  rw [norm_mul,norm_pow] at hKR ⊢
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha.le hj) hw.le).trans hKR

theorem actual_phase_expand_preserves {d:ℕ}{hd:2≤d}{a x:ℂ}{n:ℕ}
    (C:ContactCoordinate d hd a x n)
    {K:Set ℂ}(hK:MapsTo ((criticalIter d a)^[n]) K K)
    {ρ:ℝ}(hρ:0<ρ)(hρr:ρ<C.r)
    {w:ℂ}(hw:w∈C.ψ '' K)(hw0:w≠0)(hwR:‖w‖≤ρ):
    ∃k:ℕ,(exp C.v)^k*w∈physicalShell C.ψ C.v K ρ∧
      ∀j≤k,(exp C.v)^j*w∈C.ψ '' K:=by
  let u:=exp C.v
  have hu:1<‖u‖:=by dsimp [u];rw [norm_exp,Real.one_lt_exp_iff];exact C.vpos
  have hu0:u≠0:=exp_ne_zero _
  obtain ⟨k,hkL,hkU,hkAll⟩:=actual_expanding_shell_point hu (norm_pos_iff.2 hw0) hρ hwR
  have hFwd(j:ℕ)(hj:j≤k):(u^j*w)∈C.ψ '' K:=by
    induction j with
    | zero=>simpa using hw
    | succ j ih=>
      obtain ⟨z,hz,he⟩:=ih (by omega)
      have hball:u^(j+1)*w∈ball (0:ℂ) C.r:=mem_ball_zero_iff.2 ((hkAll _ hj).trans_lt hρr)
      have hLin:=C.lin _ hball
      change (criticalIter d a)^[n] (C.ψ.symm (u⁻¹*(u^(j+1)*w)))=C.ψ.symm (u^(j+1)*w) at hLin
      rw [pow_succ',mul_assoc,←mul_assoc u⁻¹ u,inv_mul_cancel₀ hu0,one_mul,←he,C.ψ.symm_apply_apply] at hLin
      refine ⟨(criticalIter d a)^[n] z,hK hz,?_⟩
      rw [hLin,C.ψ.apply_symm_apply,he,pow_succ',mul_assoc]
  exact ⟨k,⟨hFwd k le_rfl,hkL,hkU⟩,hFwd⟩

theorem actual_homothetic_germ_backshift {a b:ℂ}(ha:a≠0)(hb:b≠0)
    {H G:ℂ→ℂ}(hH:∀z,H (a*z)=b*H z)(hG:∀z,G (a*z)=b*G z)
    {w:ℂ}(k:ℕ)(hEq:H=ᶠ[𝓝 (a^k*w)]G):H=ᶠ[𝓝 w]G:=by
  have hIterH(j:ℕ)(z:ℂ):H (a^j*z)=b^j*H z:=by
    induction j with
    | zero=>simp
    | succ j ih=>rw [pow_succ',mul_assoc,hH,ih,pow_succ',mul_assoc]
  have hIterG(j:ℕ)(z:ℂ):G (a^j*z)=b^j*G z:=by
    induction j with
    | zero=>simp
    | succ j ih=>rw [pow_succ',mul_assoc,hG,ih,pow_succ',mul_assoc]
  have hT:Tendsto (fun z:ℂ=>a^k*z) (𝓝 w) (𝓝 (a^k*w)):=
    (continuous_const.mul continuous_id).continuousAt.tendsto
  filter_upwards [hEq.comp_tendsto hT] with z hz
  change H (a^k*z)=G (a^k*z) at hz
  rw [hIterH,hIterG] at hz
  exact mul_left_cancel₀ (pow_ne_zero k hb) hz

end GeneralMultibrot.ActualAKLSPhaseShellExpansion

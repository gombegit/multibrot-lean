/- Adjustable cap radius loss for the physical mixed older-parent transfer.
The large- and small-prior capture schedules both provide the same
log-budget after the previous-denominator loss has been separated. -/
module
public import GeneralMultibrot.UnboundedActualOrdinaryMixedMargin
@[expose] public section
noncomputable section
open Set Filter Topology
namespace GeneralMultibrot.UnboundedActualOrdinaryMixedMargin
set_option maxHeartbeats 1200000

/-- For an arbitrarily prescribed positive cap-loss exponent, choose the
record cutoff after the fixed capture constant. This does not enlarge
any of the loop-cost constants and is simultaneous with the previously
proved strict clamp margin. -/
theorem actual_cap_loss_from_log_budget {T a:ℝ}(hT:0<T)(ha:0<a):
    ∃Q₀:ℕ,∀Q≥Q₀,2≤Q→∀ε u:ℝ,0<ε→0≤u→
      u≤a*Real.log (10*(Q:ℝ))/(8*T)→
      Real.log (16/ε)≤T*(Real.sqrt (Real.log (10*(Q:ℝ)))+u)→
      (Q:ℝ)^(-a/2)≤ε/16:=by
  let Rmin:=8*T/a
  have hR0:0≤Rmin:=by unfold Rmin;positivity
  let Q₀:ℕ:=⌈Real.exp (Rmin^2)/10+10⌉₊
  refine ⟨Q₀,?_⟩
  intro Q hQ hQ2 ε u hε hu huL hLog
  let L:=Real.log (10*(Q:ℝ))
  have hQ0:Real.exp (Rmin^2)/10+10≤(Q:ℝ):=(Nat.le_ceil _).trans (by exact_mod_cast hQ)
  have hQ10:(10:ℝ)≤Q:=by linarith [Real.exp_pos (Rmin^2)]
  have hQp:0<(Q:ℝ):=by linarith
  have hL0:0≤L:=Real.log_nonneg (by linarith)
  have hLQ:L≤2*Real.log (Q:ℝ):=by
    unfold L
    rw [Real.log_mul (by norm_num) hQp.ne']
    linarith only [Real.log_le_log (by norm_num:0<(10:ℝ)) hQ10]
  have hLmin:Rmin^2≤L:=by
    unfold L
    exact (Real.le_log_iff_exp_le (by positivity)).2 (by linarith only [hQ0])
  have hRs:Rmin≤Real.sqrt L:=(Real.le_sqrt hR0 hL0).2 hLmin
  have hTsqrt:T*Real.sqrt L≤a*L/8:=by
    have h1:=mul_le_mul_of_nonneg_right hRs (Real.sqrt_nonneg L)
    have h2:=mul_le_mul_of_nonneg_left h1 ha.le
    have hE:a*(Rmin*Real.sqrt L)=8*T*Real.sqrt L:=by
      unfold Rmin
      field_simp [ha.ne']
      <;> ring
    have hSq:Real.sqrt L*Real.sqrt L=L:=by rw [←pow_two,Real.sq_sqrt hL0]
    rw [hE,hSq] at h2
    linarith only [h2]
  have hTu:T*u≤a*L/8:=by
    change u≤a*L/(8*T) at huL
    calc _≤T*(a*L/(8*T)):=mul_le_mul_of_nonneg_left huL hT.le
         _=_:=by field_simp [hT.ne'] <;> ring
  have hLogL:Real.log (16/ε)≤a*L/4:=by
    change Real.log (16/ε)≤T*(Real.sqrt L+u) at hLog
    nlinarith only [hLog,hTsqrt,hTu]
  have hLogQ:Real.log (16/ε)≤(a/2)*Real.log (Q:ℝ):=by
    nlinarith only [hLogL,mul_le_mul_of_nonneg_left hLQ ha.le]
  have hInv:16/ε≤Real.exp ((a/2)*Real.log (Q:ℝ)):=(Real.log_le_iff_le_exp (by positivity)).1 hLogQ
  rw [Real.rpow_def_of_pos hQp,show Real.log (Q:ℝ)*(-a/2)= -((a/2)*Real.log (Q:ℝ)) by ring,Real.exp_neg,inv_eq_one_div]
  apply (div_le_div_iff₀ (Real.exp_pos _) (by norm_num:0<(16:ℝ))).2
  have hh:16≤Real.exp ((a/2)*Real.log (Q:ℝ))*ε:=(div_le_iff₀ hε).1 hInv
  simpa [mul_comm] using hh

end GeneralMultibrot.UnboundedActualOrdinaryMixedMargin

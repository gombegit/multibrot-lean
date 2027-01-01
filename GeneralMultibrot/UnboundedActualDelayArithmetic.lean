/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Adapted degree-independent delay recursion from pinned MLC/Delay.lean,
Apache-2.0. Physical center radii now provide the exact degree-d step.
-/
module
public import GeneralMultibrot.UnboundedActualCenterDelayModel
public import GeneralMultibrot.UnboundedCenterVRadius
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedActualCenterDelayModel GeneralMultibrot.UnboundedCenterVRadius
namespace GeneralMultibrot.UnboundedActualDelayArithmetic
set_option maxHeartbeats 1800000

lemma log_le_eps {ε:ℝ} (hε:0 < ε) {x:ℝ} (hx:0 < x):Real.log x ≤ ε*x+|Real.log ε|:=by
  have h:=Real.log_le_sub_one_of_pos (mul_pos hε hx)
  rw [Real.log_mul hε.ne' hx.ne'] at h
  linarith [neg_abs_le (Real.log ε)]

/-- A single verified true-radius transfer implies a contractive delay
recursion, with constants independent of periods, components, and k. -/
theorem delay_contraction {C:ℝ} (hC:1 ≤ C) (E:ℕ):
    ∃ B:ℝ,0 < B ∧ ∀ d p k:ℕ,∀ hd:2 ≤ d,∀ hk:2 ≤ k,∀ cPar cChild:ℂ,
      ∀ (hp:IsCenter d cPar p) (hc:IsCenter d cChild (p*k)),
      ∀ P:Data d p cPar,∀ H:Data d (p*k) cChild,
      H.ups ((P.delay hd hp:ℝ)*p) 0 ≤ C*((P.delay hd hp:ℝ)+2)^E*(1+Real.log k) → ∀ L:ℝ,1+Real.log k ≤ L → 1 ≤ Real.log L → (H.delay hd hc:ℝ) ≤ 3/4*(P.delay hd hp:ℝ)+B*Real.log L:=by
  let D:=1/Real.log 2
  have hD:0 < D:=by dsimp [D];positivity
  let A:=6+D*(Real.log C+|Real.log (Real.log 2)|)
  have hA:0 < A:=by dsimp [A];have:=Real.log_nonneg hC;positivity
  let B₀:=A+D*E+D
  have hB₀:0 < B₀:=by dsimp [B₀];positivity
  refine ⟨B₀*(2+|Real.log (1/(4*B₀))|)+1,by positivity,?_⟩
  intro d p k hd hk cPar cChild hp hc P H hTransfer L hL hL1
  let τ:=P.delay hd hp
  let n:=p*k
  have hn:=hc.1
  have hkR:(2:ℝ) ≤ k:=by exact_mod_cast hk
  have hkp:0 < (k:ℝ):=by positivity
  have hlk:0 ≤ Real.log (k:ℝ):=Real.log_nonneg (by linarith)
  have hL0:1 ≤ L:=by linarith
  have hτ2:1 ≤ (τ:ℝ)+2:=by linarith [(Nat.cast_nonneg τ : (0:ℝ)≤τ)]
  have hlτ:=Real.log_nonneg hτ2
  let X:=C*((τ:ℝ)+2)^E*L
  have hX:0 < X:=by dsimp [X];positivity
  have h2:H.ups ((τ:ℝ)*p) 0 ≤ X:=hTransfer.trans (by dsimp [X];gcongr)
  have hlX:Real.log X=Real.log C+E*Real.log ((τ:ℝ)+2)+Real.log L:=by
    dsimp [X];rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow]
  let m:=⌈max 0 (D*(Real.log X-Real.log (Real.log 2)))⌉₊
  have hm1:D*(Real.log X-Real.log (Real.log 2)) ≤ m:=(le_max_right _ _).trans (Nat.le_ceil _)
  have hm2:(m:ℝ) ≤ max 0 (D*(Real.log X-Real.log (Real.log 2)))+1:=(Nat.ceil_lt_add_one (le_max_left _ _)).le
  have hl2:=Real.log_pos one_lt_two
  have h3:X/(2:ℝ)^m ≤ Real.log 2:=by
    rw [div_le_iff₀ (by positivity),←Real.log_le_log_iff hX (by positivity),Real.log_mul hl2.ne' (by positivity),Real.log_pow]
    have h4:D*(Real.log X-Real.log (Real.log 2))*Real.log 2=Real.log X-Real.log (Real.log 2):=by dsimp [D];field_simp
    have hh:=mul_le_mul_of_nonneg_right hm1 hl2.le
    linarith
  have h3':X/(d:ℝ)^m ≤ Real.log 2:=
    (div_le_div_of_nonneg_left hX.le (by positivity) (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hd) _)).trans h3
  let a:=⌈(τ:ℝ)/k⌉₊
  have ha1:(τ:ℝ)/k ≤ a:=Nat.le_ceil _
  have ha2:(a:ℝ) ≤ τ/k+1:=(Nat.ceil_lt_add_one (by positivity)).le
  have h4:H.ups (((a+m+4:ℕ):ℝ)*(n:ℝ)) 0 ≤ Real.log 2:=by
    refine (H.ups_mono hd hc (s:=(τ:ℝ)*p+(m:ℝ)*n) ?_ hn).trans ?_
    · rw [div_le_iff₀ hkp] at ha1
      push_cast
      dsimp [n]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right ha1 (show 0 ≤ (p:ℝ) by positivity),
        show 0 ≤ 4*(k:ℝ)*p by positivity]
    · have hIter:=H.iterate_step hd hc ((τ:ℝ)*p) hn m
      have hh:(d:ℝ)^m*H.ups ((τ:ℝ)*p+(m:ℝ)*n) 0≤X:=hIter.trans h2
      have hI:H.ups ((τ:ℝ)*p+(m:ℝ)*n) 0 ≤ X/(d:ℝ)^m:=
        (le_div_iff₀ (by positivity)).2 (by rw [mul_comm];exact hh)
      exact hI.trans h3'
  have h5:=H.delay_le hd hc (l:=a+m+4) (by omega) h4
  have h6:(H.delay hd hc:ℝ) ≤ a+m+4:=by exact_mod_cast h5
  have h7:max 0 (D*(Real.log X-Real.log (Real.log 2))) ≤ D*(Real.log C+|Real.log (Real.log 2)|+E*Real.log ((τ:ℝ)+2)+Real.log L):=by
    refine max_le (by have:=Real.log_nonneg hC;positivity) ?_
    gcongr
    rw [hlX];linarith [neg_abs_le (Real.log (Real.log 2))]
  have h8:(H.delay hd hc:ℝ) ≤ τ/k+A+D*E*Real.log ((τ:ℝ)+2)+D*Real.log L:=by
    dsimp [A];nlinarith
  have h9:(H.delay hd hc:ℝ) ≤ τ/k+B₀*(1+Real.log ((τ:ℝ)+2)+Real.log L):=by
    dsimp [B₀]
    nlinarith [mul_nonneg hA.le hlτ, mul_nonneg hA.le (show 0 ≤ Real.log L by linarith),
      mul_nonneg (show 0 ≤ D*(E:ℝ) by positivity) (show 0 ≤ Real.log L by linarith),mul_nonneg hD.le hlτ]
  have h10:(τ:ℝ)/k ≤ τ/2:=by gcongr
  have h11:=log_le_eps (ε:=1/(4*B₀)) (by positivity) (show 0 < (τ:ℝ)+2 by positivity)
  have h12:B₀*Real.log ((τ:ℝ)+2) ≤ ((τ:ℝ)+2)/4+B₀*|Real.log (1/(4*B₀))|:=by
    calc
      _ ≤ B₀*(1/(4*B₀)*((τ:ℝ)+2)+|Real.log (1/(4*B₀))|):=mul_le_mul_of_nonneg_left h11 hB₀.le
      _=_:=by field_simp
  have h13:B₀*|Real.log (1/(4*B₀))| ≤ B₀*|Real.log (1/(4*B₀))| * Real.log L:=
    le_mul_of_one_le_right (by positivity) hL1
  nlinarith

lemma green_zero {d:ℕ} (hd:2 ≤ d) (z:ℂ):greenPotential d 0 z=logPlus z:=by
  have hIter:∀ j:ℕ,(criticalIter d 0)^[j] z=z^(d^j):=by
    intro j;induction j with
    | zero=>simp
    | succ j ih=>rw [iterate_succ_apply',ih,criticalIter,add_zero,←pow_mul,pow_succ]
  refine tendsto_nhds_unique (greenPotential_tendsto d hd 0 z) (tendsto_const_nhds.congr fun j=>?_)
  unfold greenApprox logPlus
  rw [hIter,norm_pow]
  have he:max 1 (‖z‖^(d^j))=(max 1 ‖z‖)^(d^j):=by
    rcases le_total ‖z‖ 1 with h|h
    · rw [max_eq_left h,max_eq_left (pow_le_one₀ (norm_nonneg _) h),one_pow]
    · rw [max_eq_right h,max_eq_right (one_le_pow₀ h)]
  rw [he,Real.log_pow,Nat.cast_pow]
  field_simp

/-- The genuine main component supplies the base case without any chart
extension or numerical center estimate. -/
theorem main_delay {d:ℕ} (hd:2 ≤ d) (hc:IsCenter d 0 1) (M:Data d 1 0):
    M.delay hd hc=4:=by
  have hR:M.R 4 0 ≤ Real.exp (level d 4):=by
    let A:=M.A 4 0
    have hA0:A.φ 0=0:=A.φ0
    have hM:MapsTo A.φ (ball (0:ℂ) 1) (closedBall 0 (Real.exp (level d 4))):=by
      intro w hw
      have h:=A.φb.mapsTo hw
      change greenPotential d 0 (A.φ w) < level d 4 at h
      rw [green_zero hd,logPlus,Real.log_lt_iff_lt_exp (by positivity)] at h
      exact mem_closedBall_zero_iff.2 ((le_max_right _ _).trans h.le)
    have hh:=Complex.norm_deriv_le_div_of_mapsTo_ball A.φd
      (fun w hw=>by rw [hA0];exact hM hw) one_pos
    simpa only [div_one,Data.R] using hh
  have hr:M.r 0=1:=by
    have hh:=congrArg norm (center_lead_phase_radius hd hc M.G)
    simp only [Nat.reduceSubDiff,cycleMultiplier_zero,norm_mul,norm_one,one_mul,norm_pow] at hh
    have hp:0 < M.r 0:=M.r_pos (by norm_num)
    change (M.r 0)^(d-1)=1 at hh
    have he:(M.r 0)^(d-1)=(1:ℝ)^(d-1):=by simpa
    exact le_antisymm (le_of_pow_le_pow_left₀ (by omega:d-1≠0) zero_le_one he.le)
      (le_of_pow_le_pow_left₀ (by omega:d-1≠0) hp.le he.ge)
  have hUp:M.ups 4 0 ≤ Real.log 2:=by
    unfold Data.ups
    rw [hr,div_one]
    have hh:=Real.log_le_log (M.R_pos 4 0) hR
    rw [Real.log_exp] at hh
    have hLev:level d 4 ≤ 1/16:=by
      unfold level
      rw [Real.rpow_neg (by positivity),show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast]
      rw [←one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      calc
        (16:ℝ)=2^4:=by norm_num
        _≤(d:ℝ)^4:=pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hd) 4
    linarith [Real.log_two_gt_d9]
  exact le_antisymm (M.delay_le hd hc (l:=4) le_rfl (by simpa using hUp)) (M.delay_spec hd hc).1

end GeneralMultibrot.UnboundedActualDelayArithmetic

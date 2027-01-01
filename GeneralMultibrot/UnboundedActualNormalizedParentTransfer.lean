/- Uniform actual local normalized child-to-parent chart. The child
coordinate is the true conformal ζ-root, not the ramified multiplier.
This handles every finite prior k and gives the literal mixed cap
coordinate for the physical older loop. -/
module
public import GeneralMultibrot.UnboundedActualLocalExpTransfer
public import GeneralMultibrot.UnboundedMovingMarkedLog
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedActualLocalExpTransfer GeneralMultibrot.UnboundedMovingMarkedLog
open GeneralMultibrot.UnboundedParentChildStrip GeneralMultibrot.UnboundedA2
open GeneralMultibrot.UnboundedParameterChart GeneralMultibrot.UnboundedMovingParentInverse
open GeneralMultibrot.UnboundedMarkedMultiplierCover
namespace GeneralMultibrot.UnboundedActualNormalizedParentTransfer
set_option maxHeartbeats 1800000

theorem actual_uniform_normalized_parent_transfer {d:ℕ}(hd:2≤d){eC:ℝ}(heC:0<eC):
    ∃ e r C:ℝ,0<e∧0<r∧0<C∧
    ∀p k:ℕ,2≤k→∀cPar cChild:ℂ,cPar∈attractingPeriodLocus d p→cChild∈attractingPeriodLocus d (p*k)→
    ∀(AP:HyperbolicMultiplierChart d p cPar)(AC:HyperbolicMultiplierChart d (p*k) cChild)(FP FC ΨC:ℂ→ℂ),
      ContinuousOn FP (closedBall 0 1)→EqOn FP AP.ψ (ball 0 1)→
      ContinuousOn FC (closedBall 0 1)→EqOn FC AC.ψ (ball 0 1)→
      AnalyticOnNhd ℂ ΨC (ball 0 (1+eC))→EqOn ΨC AC.ψ (ball 0 1)→
      ∀ζ:ℂ,‖ζ‖=1→IsPrimitiveRoot (ζ^(d-1)) k→FC 1=FP ζ→
      ∃Ψ J Y:ℂ→ℂ,AnalyticOnNhd ℂ Ψ (ball 0 (1+e))∧EqOn Ψ AP.ψ (ball 0 1)∧Ψ ζ=FP ζ∧
        AnalyticOnNhd ℂ J (ball 1 r)∧AnalyticOnNhd ℂ Y (ball 1 r)∧J 1=ζ∧Y 1=0∧
        deriv Y 1=-((d-1:ℕ):ℂ)∧
        ∀w∈ball (1:ℂ) r,
          Ψ (J w)=ΨC w∧
          ‖J w-ζ‖≤C*‖w-1‖/(k:ℝ)^2∧J w∈ball (0:ℂ) (1+e/2)∧
          ‖Y w‖≤C*‖w-1‖∧J w=ζ*exp (Y w/(((d-1:ℕ):ℂ)*(k:ℂ)^2)):=by
  obtain ⟨e,D,s,η,A,he,hD,hs,hη,hA,hLocal⟩:=actual_uniform_satellite_local_exp_transfer hd (actual_uniform_annular_noncriticality hd)
  let m:=d-1
  have hm:0<m:=by dsimp[m];omega
  have hmR:1≤(m:ℝ):=by exact_mod_cast hm
  let L:ℝ:=(m:ℝ)*2^(d-1)
  have hL:0<L:=by dsimp[L];positivity
  let C:=2*A*L
  have hC:0<C:=by dsimp[C];positivity
  let r:=min s (min (η/L) (min (eC/2) (min (1/2:ℝ) (min (1/(A*L)) (e/(4*C))))))
  have hr:0<r:=by dsimp[r];positivity
  have hrs:r≤s:=min_le_left _ _
  have hrη:r≤η/L:=(min_le_right _ _).trans (min_le_left _ _)
  have hreC:r≤eC/2:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr2:r≤1/2:=(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hrA:r≤1/(A*L):=(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hrC:r≤e/(4*C):=(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  refine ⟨e,r,C,he,hr,hC,?_⟩
  intro p k hk cPar cChild hcPar hcChild AP AC FP FC ΨC hFP hEqP hFC hEqC hΨC hΨCEq ζ hζ hPrim hAttach
  obtain ⟨Ψ,P,I,Z,hΨζ,hP1,hΨ,hΨEq,hD',hP,hPEq,hZ,hZ0,hZd,hData⟩:=
    hLocal p k hk cPar cChild hcPar hcChild AP AC FP FC hFP hEqP hFC hEqC ζ hζ hPrim hAttach
  let Y:=fun w=>Z (w^m)
  let J:=fun w=>ζ*exp (Y w/((m:ℂ)*(k:ℂ)^2))
  have hkR:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have hk2:(2:ℝ)≤k:=by exact_mod_cast hk
  have hkSq:1≤(k:ℝ)^2:=by nlinarith
  have hm0:(m:ℂ)≠0:=by exact_mod_cast hm.ne'
  have hk0:(k:ℂ)≠0:=by exact_mod_cast (show k≠0 by omega)
  have hPow(w:ℂ)(hw:w∈ball (1:ℂ) r):‖w^m-1‖≤L*‖w-1‖:=by
    have hwN:‖w‖≤2:=by
      have h:=norm_add_le (w-1) (1:ℂ)
      rw [sub_add_cancel,norm_one] at h
      linarith [mem_ball_iff_norm.1 hw]
    have h:=norm_pow_sub_pow_le_two hwN (by norm_num:‖(1:ℂ)‖≤2) m
    rw [one_pow] at h
    exact h
  have hPower(w:ℂ)(hw:w∈ball (1:ℂ) r):w^m∈ball (1:ℂ) η:=by
    rw [mem_ball_iff_norm]
    apply (hPow w hw).trans_lt
    have hh:‖w-1‖<η/L:=(mem_ball_iff_norm.1 hw).trans_le hrη
    simpa [mul_comm] using (lt_div_iff₀ hL).1 hh
  have hY:AnalyticOnNhd ℂ Y (ball 1 r):=hZ.comp (analyticOnNhd_id.pow m) hPower
  have hJ:AnalyticOnNhd ℂ J (ball 1 r):=fun w hw=>
    analyticAt_const.fun_mul (((hY w hw).fun_div analyticAt_const (mul_ne_zero hm0 (pow_ne_zero _ hk0))).cexp)
  have hY1:Y 1=0:=by dsimp[Y];rw [one_pow,hZ0]
  have hJ1:J 1=ζ:=by dsimp[J];rw [hY1,zero_div,exp_zero,mul_one]
  have hYd:deriv Y 1=-(m:ℂ):=by
    have hZ':HasDerivAt Z (-1) 1:=by rw [←hZd];exact (hZ 1 (mem_ball_self hη)).differentiableAt.hasDerivAt
    have hP':HasDerivAt (fun w:ℂ=>w^m) (m:ℂ) 1:=by simpa using hasDerivAt_pow m (1:ℂ)
    have h:=((by simpa only [one_pow] using hZ':HasDerivAt Z (-1) ((1:ℂ)^m)).comp 1 hP').deriv
    change deriv Y 1=(-1)*(m:ℂ) at h
    simpa using h
  have hYB(w:ℂ)(hw:w∈ball (1:ℂ) r):‖Y w‖≤A*L*‖w-1‖:=
    ((hData _ (hPower w hw)).2.2.1).trans (by rw [mul_assoc];gcongr;exact hPow w hw)
  have hJB(w:ℂ)(hw:w∈ball (1:ℂ) r):‖J w-ζ‖≤C*‖w-1‖/(k:ℝ)^2:=by
    have ht:‖Y w/((m:ℂ)*(k:ℂ)^2)‖≤1:=by
      rw [norm_div,norm_mul,Complex.norm_natCast,norm_pow,Complex.norm_natCast,div_le_one (by positivity)]
      have h1:‖w-1‖≤1/(A*L):=(mem_ball_iff_norm.1 hw).le.trans hrA
      have h2:‖Y w‖≤1:=(hYB w hw).trans (by simpa [mul_comm,mul_left_comm,mul_assoc] using (le_div_iff₀ (show 0<A*L by positivity)).1 h1)
      exact h2.trans (hkSq.trans (le_mul_of_one_le_left (sq_nonneg _) hmR))
    have heq:J w-ζ=ζ*(exp (Y w/((m:ℂ)*(k:ℂ)^2))-1):=by dsimp[J];ring
    rw [heq,norm_mul,hζ,one_mul]
    refine (Complex.norm_exp_sub_one_le ht).trans ?_
    rw [norm_div,norm_mul,Complex.norm_natCast,norm_pow,Complex.norm_natCast]
    have hmP: (k:ℝ)^2≤(m:ℝ)*(k:ℝ)^2:=by exact le_mul_of_one_le_left (by positivity) hmR
    calc
      _≤2*‖Y w‖/(k:ℝ)^2:=by rw [←mul_div_assoc];gcongr
      _≤(2*(A*L*‖w-1‖))/(k:ℝ)^2:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hYB w hw) (by norm_num)) (sq_nonneg _)
      _=_:=by dsimp[C];ring
  have hJmem(w:ℂ)(hw:w∈ball (1:ℂ) r):J w∈ball (0:ℂ) (1+e/2):=by
    rw [mem_ball_zero_iff]
    have hh:=norm_add_le (J w-ζ) ζ
    rw [sub_add_cancel,hζ] at hh
    have h1:=hJB w hw
    have h2:‖w-1‖≤e/(4*C):=(mem_ball_iff_norm.1 hw).le.trans hrC
    have h3:C*‖w-1‖≤e/4:=by
      have h:‖w-1‖*(4*C)≤e:=(le_div_iff₀ (show 0<4*C by positivity)).1 h2
      nlinarith
    have h4:C*‖w-1‖/(k:ℝ)^2≤e/4:=by
      exact (div_le_self (by positivity) hkSq).trans h3
    linarith
  have hPchild:EqOn (fun w=>P (w^m)) ΨC (ball (1:ℂ) r):=by
    have hPA:AnalyticOnNhd ℂ (fun w:ℂ=>P (w^m)) (ball 1 r):=hP.comp (analyticOnNhd_id.pow m) hPower
    have hCsub:ball (1:ℂ) r⊆ball 0 (1+eC):=by
      intro w hw;rw [mem_ball_zero_iff]
      have h:=norm_add_le (w-1) (1:ℂ);rw [sub_add_cancel,norm_one] at h
      linarith [mem_ball_iff_norm.1 hw]
    have hG:=boundary_cap_germs_eq (ζ:=(1:ℂ)) (by norm_num) (hPA 1 (mem_ball_self hr))
      (hΨC 1 (hCsub (mem_ball_self hr))) hr
      (fun w hw=>(hPEq ⟨ball_subset_ball hrs hw.1,hw.2⟩).trans (hΨCEq hw.2).symm)
    exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hPA (hΨC.mono hCsub)
      (convex_ball _ _).isPreconnected (mem_ball_self hr) hG
  have hTransfer(w:ℂ)(hw:w∈ball (1:ℂ) r):Ψ (J w)=ΨC w:=by
    have hData':=hData (w^m) (hPower w hw)
    have hEq:J w=I (P (w^m)):=by
      dsimp[J,Y];rw [hData'.2.2.2.2]
      field_simp [norm_ne_zero_iff.1 (by rw [hζ];norm_num)]
    rw [hEq,hData'.1]
    exact hPchild hw
  exact ⟨Ψ,J,Y,hΨ,hΨEq,hΨζ,hJ,hY,hJ1,hY1,hYd,
    fun w hw=>⟨hTransfer w hw,hJB w hw,hJmem w hw,(hYB w hw).trans (by dsimp[C];nlinarith [mul_nonneg (mul_nonneg hA.le hL.le) (norm_nonneg (w-1))]),rfl⟩⟩
end GeneralMultibrot.UnboundedActualNormalizedParentTransfer

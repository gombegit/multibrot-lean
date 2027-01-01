/- Finish a physically continued finite-prior old mark: normalize
the unique logarithm at the designated root, transport its cylinder
area center bound, then elementary Schwarz gives uniform full
complex bounds. At inactive co-roots the actual physical parameter
derivative vanishes; the simple old root therefore has zero log
derivative as well. -/
module
public import GeneralMultibrot.UnboundedAreaLogBound
public import GeneralMultibrot.UnboundedAreaLogCalibration
public import GeneralMultibrot.UnboundedMovingMarkedLog
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedAreaLogBound GeneralMultibrot.UnboundedAreaLogCalibration
open GeneralMultibrot.UnboundedPLYLin GeneralMultibrot.UnboundedMovingMarkedLog
open GeneralMultibrot.UnboundedParameterChart
namespace GeneralMultibrot.UnboundedAreaExtendedLog
set_option maxHeartbeats 2200000

theorem actual_finite_extended_mark_log {d p k:ℕ}(hd:2≤d)(hk:2≤k)
    {e K ε C R:ℝ}(he:0<e)(hK:(k:ℝ)≤K)(hε:0<ε)(hε1:ε<1)(hC:1≤C)(hR:0<R)
    {ζ b:ℂ}(hζ:‖ζ‖=1)
    {Ψ B W Y Z₀:ℂ→ℂ}{β:ℂ→ℝ}
    (hΨ:AnalyticOnNhd ℂ Ψ (ball 0 (1+e)))(hB:AnalyticOnNhd ℂ B (ball 0 (1+e)))
    (hP:∀w∈ball (0:ℂ) (1+e),ExactPeriodicPoint d (Ψ w) (B w) p)
    (hlam:∀w∈ball (0:ℂ) (1+e),cycleMultiplier d (Ψ w) (B w) p≠1∧
      ε≤‖cycleMultiplier d (Ψ w) (B w) p‖)
    (hB1:B 1=b)
    (hW:EqOn B W (ball 0 1))
    (hZ₀:AnalyticOnNhd ℂ Z₀ (ball 0 1))(hY:AnalyticOnNhd ℂ Y (ball 1 R))
    (hY1:Y 1=0)(hYd:deriv Y 1=-((d-1:ℕ):ℂ))
    (hYExp:∀w∈ball (1:ℂ) R∩ball 0 (1+e),cycleMultiplier d (Ψ w) (B w) p=ζ^(d-1)*exp (Y w/(k:ℂ)^2))
    (hZ₀Exp:∀w∈ball (0:ℂ) 1,cycleMultiplier d (Ψ w) (W w) p=ζ^(d-1)*exp (Z₀ w/(k:ℂ)^2))
    (hZ₀Y:EqOn Z₀ Y (ball 1 R∩ball 0 1))
    (hRep:∀w∈ball (0:ℂ) 1,1<‖cycleMultiplier d (Ψ w) (W w) p‖)
    (hArea:∀w∈ball (0:ℂ) 1,1<β w∧β w≤C/(1-‖w‖)∧‖Z₀ w‖^2≤2*Real.log (β w)*(Z₀ w).re)
    (hInactive:∀w:ℂ,‖w‖=1→w^(d-1)=1→w≠1→deriv Ψ w=0):
    ∃Z:ℂ→ℂ,MarkLog d p k (e/2)
      (1+((1+e+(1+e/2))/(1+e-(1+e/2)))*(2*Real.log C+1-K^2*Real.log ε)+1-K^2*Real.log ε)
      ζ Ψ Z B:=by
  let V:=ball (0:ℂ) (1+e)
  let lam:=fun w=>cycleMultiplier d (Ψ w) (B w) p
  let ξ:=ζ^(d-1)
  have hξ:‖ξ‖=1:=by dsimp[ξ];rw [norm_pow,hζ,one_pow]
  have hξ0:ξ≠0:=norm_ne_zero_iff.1 (by rw [hξ];norm_num)
  have h1:(1:ℂ)∈V:=mem_ball_zero_iff.2 (by simp;linarith)
  have hV1:ball (0:ℂ) 1⊆V:=ball_subset_ball (by linarith)
  have hlama:AnalyticOnNhd ℂ lam V:=fun w hw=>(analyticAt_cycleMultiplier_joint d p (Ψ w,B w)).comp_of_eq ((hΨ w hw).prod (hB w hw)) rfl
  have hlam0:∀w∈V,lam w≠0:=fun w hw=>norm_ne_zero_iff.1 (hε.trans_le (hlam w hw).2).ne'
  have hlam1:lam 1=ξ:=by
    change cycleMultiplier d (Ψ 1) (B 1) p=ζ^(d-1)
    rw [hYExp 1 ⟨mem_ball_self hR,h1⟩,hY1,zero_div,exp_zero,mul_one]
  obtain ⟨L,hL,hLExp⟩:=exists_log isOpen_ball (convex_ball 0 (1+e)) ⟨1,h1⟩ hlama.differentiableOn hlam0
  let ZH:=fun w=>(k:ℂ)^2*(L w-L 1)
  have hkC:(k:ℂ)≠0:=by exact_mod_cast (show k≠0 by omega)
  have hkR:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have hZHa:AnalyticOnNhd ℂ ZH V:=((hL.sub_const _).const_mul _).analyticOnNhd isOpen_ball
  have hZH1:ZH 1=0:=by simp[ZH]
  have hZHExp:∀w∈V,lam w=ξ*exp (ZH w/(k:ℂ)^2):=by
    intro w hw
    have hE:ZH w/(k:ℂ)^2=L w-L 1:=by dsimp[ZH];field_simp
    rw [hE,exp_sub,hLExp w hw,hLExp 1 h1,hlam1]
    field_simp
  let A:=ball (1:ℂ) R∩V
  have hA:IsPreconnected A:=((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  have hYA:EqOn ZH Y A:=by
    have hLC:ContinuousOn (fun w=>ZH w/(k:ℂ)^2-Y w/(k:ℂ)^2) A:=
      ((hZHa.continuousOn.mono inter_subset_right).div_const _).sub ((hY.continuousOn.mono inter_subset_left).div_const _)
    have hE(w:ℂ)(hw:w∈A):exp (ZH w/(k:ℂ)^2-Y w/(k:ℂ)^2)=1:=by
      rw [exp_sub]
      have hEq:ξ*exp (ZH w/(k:ℂ)^2)=ξ*exp (Y w/(k:ℂ)^2):=(hZHExp w hw.2).symm.trans (hYExp w hw)
      rw [mul_left_cancel₀ hξ0 hEq,div_self (exp_ne_zero _)]
    have hA1:(1:ℂ)∈A:=⟨mem_ball_self hR,h1⟩
    intro w hw
    have h:=lift_sub_log hA
      (L:=fun w=>ZH w/(k:ℂ)^2-Y w/(k:ℂ)^2) (v:=fun _=>1)
      (κ:=1) hLC continuousOn_const (fun _ _=>one_mem_slitPlane)
      (fun x hx=>by rw [hE x hx,one_mul]) hw hA1
    simp only [hZH1,hY1,zero_div,sub_self] at h
    have hD:ZH w/(k:ℂ)^2=Y w/(k:ℂ)^2:=sub_eq_zero.1 (by simpa using h)
    exact (div_left_inj₀ (pow_ne_zero _ hkC)).1 hD
  have hZHd:deriv ZH 1=-((d-1:ℕ):ℂ):=by
    have hE:ZH=ᶠ[𝓝 (1:ℂ)] Y:=by
      filter_upwards [ball_mem_nhds 1 hR,isOpen_ball.mem_nhds h1] with z hz hz'
      exact hYA ⟨hz,hz'⟩
    rw [hE.deriv_eq,hYd]
  have hZ0Agree:EqOn ZH Z₀ (ball 0 1):=by
    let r:=min (1/2:ℝ) (R/2)
    have hr:0<r:=by dsimp[r];positivity
    let w₀:ℂ:=((1-r:ℝ):ℂ)
    have hw₀:w₀∈ball (1:ℂ) R∩ball 0 1:=by
      constructor
      · rw [mem_ball_iff_norm,show w₀-1=((-r:ℝ):ℂ) by dsimp[w₀];push_cast;ring,Complex.norm_real,Real.norm_of_nonpos (by linarith)]
        have h:r≤R/2:=min_le_right _ _;linarith
      · rw [mem_ball_zero_iff,show ‖w₀‖=1-r by dsimp[w₀];rw [Complex.norm_real,Real.norm_of_nonneg (by have:r≤1/2:=min_le_left _ _;linarith)]];linarith
    apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hZHa.mono hV1) hZ₀ (convex_ball _ _).isPreconnected hw₀.2
    filter_upwards [isOpen_ball.mem_nhds hw₀.1,isOpen_ball.mem_nhds hw₀.2] with w hw hw'
    exact (hYA ⟨hw,hV1 hw'⟩).trans (hZ₀Y ⟨hw,hw'⟩).symm
  have hCenterBound:‖ZH 0‖≤2*Real.log C:=by
    have h0:0∈ball (0:ℂ) 1:=mem_ball_self one_pos
    rw [hZ0Agree h0]
    obtain ⟨hβ,hβB,hArea₀⟩:=hArea 0 h0
    simp only [norm_zero,sub_zero,div_one] at hβB
    have hB:Real.log (β 0)≤Real.log C:=Real.log_le_log (by linarith) hβB
    have hL:0≤Real.log (β 0):=Real.log_nonneg hβ.le
    have hnorm:0≤‖Z₀ 0‖:=norm_nonneg _
    have hh:=Complex.abs_re_le_norm (Z₀ 0)
    have hR:(Z₀ 0).re≤‖Z₀ 0‖:=(le_abs_self _).trans hh
    have hSq:‖Z₀ 0‖^2≤2*Real.log C*‖Z₀ 0‖:=
      hArea₀.trans ((mul_le_mul_of_nonneg_left hR (by positivity)).trans (mul_le_mul_of_nonneg_right (by linarith) hnorm))
    by_cases h:‖Z₀ 0‖=0
    · rw [h];positivity [Real.log_nonneg hC]
    · have hN:0<‖Z₀ 0‖:=lt_of_le_of_ne hnorm (Ne.symm h)
      apply le_of_not_gt
      intro hbad
      nlinarith [mul_pos hN (sub_pos.2 hbad)]
  let C₀:=((1+e+(1+e/2))/(1+e-(1+e/2)))*(2*Real.log C+1-K^2*Real.log ε)+1-K^2*Real.log ε
  have hZHB:∀w∈closedBall (0:ℂ) (1+e/2),‖ZH w‖≤C₀:=
    calibrated_log_whole_collar_bound (by omega:0<k) hK he hε hε1 (by positivity [Real.log_nonneg hC]) hξ hZHa hCenterBound hZHExp (fun w hw=>(hlam w hw).2)
  let m:=d-1
  have hm:0<m:=by dsimp[m];omega
  have hmC:(m:ℂ)≠0:=by exact_mod_cast hm.ne'
  have hmR:1≤(m:ℝ):=by exact_mod_cast hm
  let Z:=fun w=>ZH w/(m:ℂ)
  let V':=ball (0:ℂ) (1+e/2)
  have hSub:V'⊆V:=ball_subset_ball (by linarith)
  have hZa:AnalyticOnNhd ℂ Z V':=fun w hw=>(hZHa w (hSub hw)).fun_div analyticAt_const hmC
  have hZ1:Z 1=0:=by simp[Z,hZH1]
  have hZd:deriv Z 1= -1:=by
    have hh:=((hZHa 1 h1).differentiableAt.hasDerivAt.div_const (m:ℂ)).deriv
    change deriv Z 1=deriv ZH 1/(m:ℂ) at hh
    rw [hh,hZHd,show ((d-1:ℕ):ℂ)=(m:ℂ) from rfl,neg_div,div_self hmC]
  refine ⟨Z,⟨hZa,hB.mono hSub,?_,hZ1,hZd,?_,fun w hw=>hP w (hSub hw),?_,?_⟩⟩
  · intro w hw
    have hB:=hZHB w (ball_subset_closedBall hw)
    dsimp[Z]
    rw [norm_div,Complex.norm_natCast]
    exact (div_le_self (norm_nonneg _) hmR).trans (hB.trans (by dsimp[C₀];linarith))
  · intro w hw hPow hne
    have hwV:w∈V:=mem_ball_zero_iff.2 (by rw [hw];linarith)
    obtain ⟨G,hG0,hGa,hGF⟩:=exists_analytic_periodic_branch (hP w hwV).periodic.2 (hlam w hwV).1
    have hEq:B=ᶠ[𝓝 w] G∘Ψ:=by
      have hT:=((hΨ w hwV).continuousAt.tendsto.prodMk_nhds ((hB w hwV).continuousAt.tendsto.prodMk_nhds (hGa.continuousAt.tendsto.comp (hΨ w hwV).continuousAt.tendsto)))
      rw [hG0] at hT
      filter_upwards [hT.eventually (simplePeriodic_unique_near (hlam w hwV).1),
        (hΨ w hwV).continuousAt.tendsto.eventually hGF,isOpen_ball.mem_nhds hwV] with u hu hGf huV
      exact hu (hP u huV).periodic.2 hGf
    have hMm:lam=ᶠ[𝓝 w] (fun a=>cycleMultiplier d a (G a) p)∘Ψ:=hEq.mono fun u hu=>by
      dsimp[lam,Function.comp_def]
      rw [hu]
      rfl
    have hMh:AnalyticAt ℂ (fun a=>cycleMultiplier d a (G a) p) (Ψ w):=analyticAt_branch_multiplier hGa
    have hμd:deriv lam w=0:=by
      rw [hMm.deriv_eq]
      have hh:=(hMh.differentiableAt.hasDerivAt.comp w (hΨ w hwV).differentiableAt.hasDerivAt).deriv
      rw [hInactive w hw hPow hne,mul_zero] at hh
      exact hh
    have hExpE:lam=ᶠ[𝓝 w] (fun u=>ξ*exp (ZH u/(k:ℂ)^2)):=by
      filter_upwards [isOpen_ball.mem_nhds hwV] with u hu
      exact hZHExp u hu
    have hExpd:=(((((hZHa w hwV).differentiableAt.hasDerivAt.div_const ((k:ℂ)^2)).cexp).const_mul ξ).congr_of_eventuallyEq hExpE).deriv
    rw [hμd] at hExpd
    have hZD:deriv ZH w=0:=by
      have hA:=mul_eq_zero.mp hExpd.symm
      rcases hA with he|he
      · exact (hξ0 he).elim
      · have hh:deriv ZH w/(k:ℂ)^2=0:=(mul_eq_zero.mp he).resolve_left (exp_ne_zero _)
        exact (div_eq_zero_iff.mp hh).resolve_right (pow_ne_zero _ hkC)
    have hh:=((hZHa w hwV).differentiableAt.hasDerivAt.div_const (m:ℂ)).deriv
    change deriv Z w=deriv ZH w/(m:ℂ) at hh
    rw [hh,hZD,zero_div]
  · intro w hw
    change lam w=ξ*exp ((m:ℂ)*Z w/(k:ℂ)^2)
    rw [hZHExp w (hSub hw)]
    have he:(m:ℂ)*Z w/(k:ℂ)^2=ZH w/(k:ℂ)^2:=by dsimp[Z];field_simp
    rw [he]
  · intro w hw
    have hRep':=hRep w hw
    rw [←hW hw] at hRep'
    change 1<‖lam w‖ at hRep'
    rw [hZHExp w (hV1 hw),norm_mul,hξ,one_mul,Complex.norm_exp,Real.one_lt_exp_iff] at hRep'
    have hRe:((ZH w/(k:ℂ)^2)).re=(ZH w).re/(k:ℝ)^2:=by
      rw [←Complex.ofReal_natCast,←Complex.ofReal_pow,Complex.div_ofReal_re]
    rw [hRe] at hRep'
    have hPos:0<(ZH w).re:=(div_pos_iff_of_pos_right (sq_pos_of_pos hkR)).1 hRep'
    dsimp[Z]
    rw [←Complex.ofReal_natCast,Complex.div_ofReal_re]
    exact div_pos hPos (by positivity)
end GeneralMultibrot.UnboundedAreaExtendedLog

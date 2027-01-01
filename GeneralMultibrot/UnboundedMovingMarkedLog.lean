/- Actual normalized old-cycle logarithm on a uniform full child conformal
collar. The branch stays physical across all co-roots. -/
module
public import GeneralMultibrot.UnboundedMovingOldMark
public import GeneralMultibrot.UnboundedMovingCoroot
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedMovingParentInverse GeneralMultibrot.UnboundedActualParentCapMark
open GeneralMultibrot.UnboundedMarkedMultiplierCover GeneralMultibrot.UnboundedA2
open GeneralMultibrot.UnboundedParentChildStrip GeneralMultibrot.UnboundedGlobalCollar
open GeneralMultibrot.UnboundedMovingCoroot GeneralMultibrot.UnboundedParameterChart
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualDynamicalBoettcher
namespace GeneralMultibrot.UnboundedMovingMarkedLog
set_option maxHeartbeats 1500000

structure MarkLog (d p k:ℕ)(e C:ℝ)(ζ:ℂ)(Ψ Z B:ℂ→ℂ) : Prop where
  hol : AnalyticOnNhd ℂ Z (ball 0 (1+e))
  mark_hol : AnalyticOnNhd ℂ B (ball 0 (1+e))
  bound : ∀ w∈ball (0:ℂ) (1+e),‖Z w‖≤C
  root : Z 1=0
  der : deriv Z 1= -1
  inactive : ∀ w:ℂ,‖w‖=1→w^(d-1)=1→w≠1→deriv Z w=0
  period : ∀w∈ball (0:ℂ) (1+e),ExactPeriodicPoint d (Ψ w) (B w) p
  multiplier : ∀w∈ball (0:ℂ) (1+e),cycleMultiplier d (Ψ w) (B w) p=
    ζ^(d-1)*Complex.exp (((d-1:ℕ):ℂ)*Z w/(k:ℂ)^2)
  pos : ∀w∈ball (0:ℂ) 1,0<(Z w).re

lemma old_cycle_repelling {d p q:ℕ}(hd:2≤d)(hPQ:p<q){a b:ℂ}
    (ha:a∈attractingPeriodLocus d q)(hb:ExactPeriodicPoint d a b p):
    1<‖cycleMultiplier d a b p‖:=by
  obtain ⟨z,hz,hMul⟩:=ha
  by_contra! h
  obtain ⟨i,hi⟩:=nonrepelling_periodic_iterates_same_orbit hd hb.periodic hz.periodic h hMul.le
  have hp:=ActualShortestPortraitSector.exact_periodic_shift hb i
  rw [hi] at hp
  exact (Nat.ne_of_lt hPQ) (hp.2.symm.trans hz.2)

lemma chart_boundary_eq {f g:ℂ→ℂ}(hf:ContinuousOn f (closedBall 0 1))(hg:ContinuousOn g (closedBall 0 1))
    (he:EqOn f g (ball 0 1)):EqOn f g (closedBall 0 1):=by
  intro w hw
  have hW:w∈closure (ball (0:ℂ) 1):=by rwa [closure_ball _ one_ne_zero]
  have hC:ContinuousOn (fun u=>‖f u-g u‖) (closure (ball 0 1)):=by
    rw [closure_ball _ one_ne_zero];exact (hf.sub hg).norm
  have h:=le_on_closure (f:=fun u=>‖f u-g u‖) (g:=fun _=>(0:ℝ))
    (fun u hu=>by rw [he hu,sub_self,norm_zero]) hC continuousOn_const hW
  exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm h (norm_nonneg _)))

/-- Fix the full regular chart data explicitly for subsequent successor
excursions. The branch `B` is the marked parent periodic point itself. -/
theorem actual_uniform_moving_mark_log {d:ℕ}(hd:2≤d)(E:ExteriorData d)
    (hE:∀c,E.chart c=parameterPhi d hd c):
    ∃ e C K D:ℝ,0<e∧1≤C∧1≤K∧0<D∧
    ∀ p k:ℕ,2≤k→K<(k:ℝ)→∀ cPar c:ℂ,
      cPar∈attractingPeriodLocus d p→IsCenter d c (p*k)→
      ∀(AP:HyperbolicMultiplierChart d p cPar)(AC:HyperbolicMultiplierChart d (p*k) c)
        (FP F:ℂ→ℂ),
      ContinuousOn FP (closedBall (0:ℂ) 1)→EqOn FP AP.ψ (ball 0 1)→
      ContinuousOn F (closedBall (0:ℂ) 1)→EqOn F AC.ψ (ball 0 1)→InjOn F (closedBall 0 1)→
      F 1∈closure (connectedComponentIn (hyperbolicLocus d) c)→
      ∀ ζ z₀:ℂ,‖ζ‖=1→IsPrimitiveRoot (ζ^(d-1)) k→F 1=FP ζ→
      ExactPeriodicPoint d (F 1) z₀ p→cycleMultiplier d (F 1) z₀ p=ζ^(d-1)→
      ∃ Ψ Z B:ℂ→ℂ,
      AnalyticOnNhd ℂ Ψ (ball (0:ℂ) (1+e))∧EqOn Ψ AC.ψ (ball 0 1)∧Ψ 1=F 1∧B 1=z₀∧
      (∀ w∈ball (0:ℂ) (1+e),‖Ψ w-AC.ψ 0‖≤D*‖deriv AC.ψ 0‖)∧
      (∀ w:ℂ,‖w‖≤1+e/2→‖deriv Ψ w‖≤(4*D/e)*‖deriv AC.ψ 0‖)∧
      (∀ w∈ball (0:ℂ) (1+e),deriv Ψ w=0→w^(d-1)=1 ∧ deriv (deriv Ψ) w≠0)∧
      MarkLog d p k e C ζ Ψ Z B:=by
  obtain ⟨e,D,he,hD,hGlobal⟩:=actual_uniform_global_component_collar_regular
    UnboundedPunctureCharts.actual_cuspUniformization UnboundedPuncturedHalfplaneArea.actual_GaussBonnet hd (actual_uniform_annular_noncriticality hd)
  obtain ⟨eP,K₀,M,heP,hK₀,hM,hTransfer⟩:=actual_marked_extended_parent_inverse hd
    (actual_uniform_annular_noncriticality hd) (A:=2*D+1) (by positivity)
  obtain ⟨β,hβ,hCap⟩:=uniform_actual_parent_cap_mark hd heP
  obtain ⟨R,l,M₀,t,hR,hl,hM₀,ht,htR,hRoot⟩ := UnboundedRootUnconditional.actual_uniform_satellite_root_chart hd
  let K:=1+K₀+2*M+M/β
  let C:=1+2*M
  have hK:1≤K:=by unfold K;linarith [div_nonneg hM.le hβ.le]
  have hC:1≤C:=by unfold C;linarith
  refine ⟨e,C,K,D,he,hC,hK,hD,?_⟩
  intro p k hk hkK cPar c hcPar hc AP AC FP F hFP hEqP hF hEq hInj hCl ζ z₀ hζ hPrim hAttach hz hMult
  have hcA:c∈attractingPeriodLocus d (p*k):=⟨0,hc,by rw [hc.multiplier_zero hd,norm_zero];norm_num⟩
  have hkR:0<(k:ℝ):=Nat.cast_pos.2 (by omega)
  have hk1:1≤(k:ℝ):=by exact_mod_cast (show 1≤k by omega)
  have hkK₀:K₀<(k:ℝ):=by unfold K at hkK;nlinarith [div_nonneg hM.le hβ.le]
  obtain ⟨ΨP,I,hΨP0,hΨPEq,hΨP,hI0,hI⟩:=hTransfer p k hk hkK₀ cPar c hcPar hcA AP AC
    FP F hFP hEqP hF hEq ζ hζ hPrim hAttach
  obtain ⟨Ψ,hΨ,hΨEq,hΨB,hΨd,hΨDiam,hΨZeros⟩:=hGlobal (p*k) c hcA AC
  have hΨ1:Ψ 1=F 1:=chart_boundary_eq (hΨ.continuousOn.mono (closedBall_subset_ball (by linarith))) hF
    (fun w hw=>(hΨEq hw).trans (hEq hw).symm) (by simp)
  have hPhys:∀w∈ball (0:ℂ) (1+e),‖Ψ w-F 1‖≤(2*D+1)*‖deriv AC.ψ 0‖:=by
    intro w hw
    have h1:=hΨB w hw
    have h2:=hΨB 1 (mem_ball_zero_iff.2 (by simp;linarith))
    rw [hΨ1] at h2
    have h3:=norm_sub_le (Ψ w-AC.ψ 0) (F 1-AC.ψ 0)
    rw [show Ψ w-AC.ψ 0-(F 1-AC.ψ 0)=Ψ w-F 1 by ring] at h3
    nlinarith [norm_nonneg (deriv AC.ψ 0)]
  have hIAt:∀w∈ball (0:ℂ) (1+e),AnalyticAt ℂ I (Ψ w)∧ΨP (I (Ψ w))=Ψ w∧‖I (Ψ w)-ζ‖≤M/(k:ℝ)^2:=
    fun w hw=>hI _ (Or.inr (hPhys w hw))
  obtain ⟨V,hV,hV0,hVM⟩:=hCap p k hk cPar hcPar AP FP ΨP hFP hEqP hΨP hΨPEq ζ z₀ hζ hPrim
    (hAttach ▸ hz) (hAttach ▸ hMult)
  let Q:=fun w=>I (Ψ w)/ζ
  let Z:=fun w=>(k:ℂ)^2*Complex.log (Q w)
  let B:=V∘I∘Ψ
  have hζne:ζ≠0:=norm_ne_zero_iff.1 (by rw [hζ];norm_num)
  have hQ:AnalyticOnNhd ℂ Q (ball (0:ℂ) (1+e)):=fun w hw=>
    (((hIAt w hw).1.comp (hΨ w hw))).fun_div analyticAt_const hζne
  have hQb:∀w∈ball (0:ℂ) (1+e),‖Q w-1‖≤M/(k:ℝ)^2:=by
    intro w hw
    dsimp [Q]
    rw [show I (Ψ w)/ζ-1=(I (Ψ w)-ζ)/ζ by field_simp,norm_div,hζ,div_one]
    exact (hIAt w hw).2.2
  have hBhalf:M/(k:ℝ)^2≤1/2:=by
    rw [div_le_iff₀ (sq_pos_of_pos hkR)]
    unfold K at hkK
    nlinarith [div_nonneg hM.le hβ.le]
  have hSlit:∀w∈ball (0:ℂ) (1+e),Q w∈Complex.slitPlane:=by
    intro w hw
    have hre:=Complex.abs_re_le_norm (Q w-1)
    rw [Complex.sub_re,Complex.one_re] at hre
    exact Or.inl (by linarith [neg_le_abs ((Q w).re-1),(hQb w hw).trans hBhalf])
  have hCapIn:∀w∈ball (0:ℂ) (1+e),I (Ψ w)∈ball ζ (β/k):=by
    intro w hw
    apply mem_ball_iff_norm.2
    refine (hIAt w hw).2.2.trans_lt ?_
    rw [div_lt_iff₀ (sq_pos_of_pos hkR)]
    have h:= (div_lt_iff₀ hβ).1 (show M/β<(k:ℝ) from by unfold K at hkK;nlinarith)
    convert h using 1 <;> field_simp [hkR.ne'] <;> ring
  have hZ:AnalyticOnNhd ℂ Z (ball (0:ℂ) (1+e)):=fun w hw=>analyticAt_const.fun_mul ((hQ w hw).clog (hSlit w hw))
  have hB:AnalyticOnNhd ℂ B (ball (0:ℂ) (1+e)):=fun w hw=>((hV _ (hCapIn w hw)).comp (hIAt w hw).1).comp (hΨ w hw)
  have hQ0:Q 1=1:=by unfold Q;rw [hΨ1,hI0,div_self hζne]
  have hZ0:Z 1=0:=by unfold Z;rw [hQ0,Complex.log_one,mul_zero]
  have hPer:∀w∈ball (0:ℂ) (1+e),ExactPeriodicPoint d (Ψ w) (B w) p:=by
    intro w hw
    have hm:= (hVM _ (hCapIn w hw)).1
    rw [(hIAt _ hw).2.1] at hm
    exact hm
  have hμ:∀w∈ball (0:ℂ) (1+e),cycleMultiplier d (Ψ w) (B w) p=(I (Ψ w))^(d-1):=by
    intro w hw
    have hm:= (hVM _ (hCapIn w hw)).2
    rw [(hIAt _ hw).2.1] at hm
    exact hm
  have hLogRe:∀w∈ball (0:ℂ) (1+e),(Z w).re=(k:ℝ)^2*Real.log ‖I (Ψ w)‖:=by
    intro w hw
    unfold Z Q
    rw [←Complex.ofReal_natCast,←Complex.ofReal_pow,Complex.re_ofReal_mul,Complex.log_re,norm_div,hζ,div_one]
  have hExp:∀w∈ball (0:ℂ) (1+e),cycleMultiplier d (Ψ w) (B w) p=
      ζ^(d-1)*Complex.exp (((d-1:ℕ):ℂ)*Z w/(k:ℂ)^2):=by
    intro w hw
    have hkne:(k:ℂ)≠0:=Nat.cast_ne_zero.2 (by omega)
    have hQne:Q w≠0:=Complex.slitPlane_ne_zero (hSlit w hw)
    rw [hμ w hw,show ((d-1:ℕ):ℂ)*Z w/(k:ℂ)^2=((d-1:ℕ):ℂ)*Complex.log (Q w) by unfold Z;field_simp]
    rw [Complex.exp_nat_mul,Complex.exp_log hQne]
    calc _=(ζ*Q w)^(d-1):=by congr 1;unfold Q;field_simp
         _=_:=mul_pow _ _ _
  have hRep:∀w∈ball (0:ℂ) 1,0<(Z w).re:=by
    intro w hw
    have hwa:=ball_subset_ball (by linarith:1≤1+e) hw
    have ha:Ψ w∈attractingPeriodLocus d (p*k):=by
      rw [hΨEq hw]
      obtain ⟨z,hz,hMul⟩:=hcA
      exact attractingPeriod_constant_on_preconnected hd isPreconnected_connectedComponentIn
        (connectedComponentIn_subset _ _) (mem_connectedComponentIn ⟨p*k,z,hz.periodic,hMul⟩) ⟨z,hz,hMul⟩ (AC.ψ_maps hw)
    have hpq:p<p*k:=by nlinarith [hz.1]
    have hR:=old_cycle_repelling hd hpq ha (hPer _ hwa)
    rw [hμ _ hwa,norm_pow] at hR
    have hN:1<‖I (Ψ w)‖:=by by_contra! h;exact (not_lt_of_ge (pow_le_one₀ (norm_nonneg _) h)) hR
    rw [hLogRe w hwa];exact mul_pos (sq_pos_of_pos hkR) (Real.log_pos hN)
  have hBd:∀w∈ball (0:ℂ) (1+e),‖Z w‖≤C:=by
    intro w hw
    have hlog:=Complex.norm_log_one_add_half_le_self ((hQb w hw).trans hBhalf)
    rw [show 1+(Q w-1)=Q w by ring] at hlog
    unfold Z
    rw [norm_mul,norm_pow,Complex.norm_natCast]
    calc _≤(k:ℝ)^2*((3/2:ℝ)*(M/(k:ℝ)^2)):=mul_le_mul_of_nonneg_left (hlog.trans (mul_le_mul_of_nonneg_left (hQb _ hw) (by norm_num))) (by positivity)
         _=3*M/2:=by field_simp
         _≤C:=by unfold C;linarith
  have hAt1: (1:ℂ)∈ball 0 (1+e):=mem_ball_zero_iff.2 (by simp;linarith)
  have hIder:deriv ΨP ζ*deriv I (F 1)=1:=by
    have hSb:0<(2*D+1)*‖deriv AC.ψ 0‖:=mul_pos (by positivity) (norm_pos_iff.2 (AC.ψ_deriv_ne 0 (mem_ball_self one_pos)))
    have hLocal: ΨP∘I=ᶠ[𝓝 (F 1)] (id:ℂ→ℂ):=by
      filter_upwards [ball_mem_nhds (F 1) hSb] with a ha
      exact (hI a (Or.inr ((mem_ball_iff_norm.1 ha).le))).2.1
    have hPa:AnalyticAt ℂ ΨP ζ:=hΨP _ (mem_ball_zero_iff.2 (by linarith))
    have hIa:AnalyticAt ℂ I (F 1):=(hI (F 1) (Or.inr (by simp;positivity))).1
    have hdP:HasDerivAt ΨP (deriv ΨP ζ) (I (F 1)):=hI0.symm ▸ hPa.differentiableAt.hasDerivAt
    have hh:=((hdP.comp (F 1) hIa.differentiableAt.hasDerivAt).congr_of_eventuallyEq hLocal.symm).deriv
    simpa using hh.symm
  obtain ⟨P,hP,hP0,hPEq,_,_,_,_⟩:=hRoot p k hk (F 1) z₀ hz (hMult.symm ▸ hPrim) c hcA AC F hF hEq rfl
  let s:=min (1/2:ℝ) (R/(((d-1:ℕ):ℝ)*2^(d-1)))
  have hs:0<s:=by
    have hh:0<((d-1:ℕ):ℝ):=by exact_mod_cast (show 0<d-1 by omega)
    unfold s;positivity
  obtain ⟨_,_,hDer⟩:=actual_satellite_chart_deriv_relation hd hk hcPar hcA AP AC hFP hEqP hF hEq hζ hPrim hAttach
    (hΨP _ (mem_ball_zero_iff.2 (by linarith))) heP hs (hΨPEq.mono inter_subset_right) (hP 1 (mem_ball_self hR)) hPEq
  have hMatch:=boundary_cap_germs_eq norm_one (hΨ 1 hAt1)
    ((hP 1 (mem_ball_self hR)).comp_of_eq (analyticAt_id.fun_pow (d-1)) (by simp)) hs
    (fun w hw=>(hΨEq hw.2).trans (hPEq hw).symm)
  have hΨder:deriv Ψ 1=deriv P 1*((d-1:ℕ):ℂ):=by
    rw [hMatch.deriv_eq]
    have hp:HasDerivAt P (deriv P 1) ((1:ℂ)^(d-1)):=by simpa using (hP 1 (mem_ball_self hR)).differentiableAt.hasDerivAt
    have hpow:HasDerivAt (fun w:ℂ=>w^(d-1)) ((d-1:ℕ):ℂ) 1:=by simpa using hasDerivAt_pow (d-1) (1:ℂ)
    exact (hp.comp 1 hpow).deriv
  have hScaled:(k:ℂ)^2*deriv Ψ 1= -ζ*deriv ΨP ζ:=by rw [hΨder];linear_combination hDer
  have hIda:AnalyticAt ℂ I (F 1):=(hI (F 1) (Or.inr (by simp;positivity))).1
  have hI' : HasDerivAt I (deriv I (F 1)) (Ψ 1):=hΨ1.symm ▸ hIda.differentiableAt.hasDerivAt
  have hQd:HasDerivAt Q (deriv I (F 1)*deriv Ψ 1/ζ) 1:=
    (hI'.comp 1 (hΨ 1 hAt1).differentiableAt.hasDerivAt).div_const ζ
  have hlog:HasDerivAt Complex.log 1 (Q 1):=by
    rw [hQ0];simpa using Complex.hasDerivAt_log (show (1:ℂ)∈Complex.slitPlane from Or.inl (by norm_num))
  have hZd:=((hlog.comp 1 hQd).const_mul ((k:ℂ)^2)).deriv
  have hZd':deriv Z 1= -1:=by
    change deriv Z 1=(k:ℂ)^2*(1*(deriv I (F 1)*deriv Ψ 1/ζ)) at hZd
    rw [hZd,one_mul,←mul_div_assoc]
    apply (div_eq_iff hζne).2
    have h:=congrArg (fun x:ℂ=>deriv I (F 1)*x) hScaled
    linear_combination h - ζ*hIder
  have hInactive:∀w:ℂ,‖w‖=1→w^(d-1)=1→w≠1→deriv Z w=0:=by
    intro w hw hPow hne
    have hwD:w∈ball (0:ℂ) (1+e):=mem_ball_zero_iff.2 (by linarith)
    have hzero:=actual_satellite_coroot_derivative hd hk E hE hc AC hF hEq hInj hCl hz (hMult.symm ▸ hPrim) he hΨ hΨEq hw hPow hne
    have hQ' : HasDerivAt Q (0:ℂ) w:=by
      have h:=((hIAt w hwD).1.differentiableAt.hasDerivAt.comp w (hΨ w hwD).differentiableAt.hasDerivAt).div_const ζ
      simpa [hzero] using h
    have h:=(((Complex.hasDerivAt_log (hSlit w hwD)).comp w hQ').const_mul ((k:ℂ)^2)).deriv
    change deriv Z w=(k:ℂ)^2*((Q w)⁻¹*0) at h
    simpa using h
  refine ⟨Ψ,Z,B,hΨ,hΨEq,hΨ1,by simp [B,hΨ1,hI0,hV0],hΨB,hΨd,hΨZeros,
    ⟨hZ,hB,hBd,hZ0,hZd',hInactive,hPer,hExp,hRep⟩⟩

end GeneralMultibrot.UnboundedMovingMarkedLog

/- Actual ordinary far record adapter: the physical NF frame period is
identified from the genuine prior Stage, the previous parent chart is
rebased at its actual center, the designated current chart is unchanged,
and the rotation/inverse integer data come from the actual root multiplier.
The conclusion concerns precisely the actual narrow survivor copy. -/
module
public import GeneralMultibrot.ActualTailRecordAllCopyReduction
public import GeneralMultibrot.ActualAllPriorTailOrdinaryStageCopySize
public import GeneralMultibrot.ActualStageProfilePeriods
public import GeneralMultibrot.ActualFrameFromPhysicalLink
public import GeneralMultibrot.UnboundedActualLargePriorPower
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling21
open UnboundedCuspTheory (CuspDegree)
open UnboundedActualCenterFrame UnboundedActualTailDelay UnboundedActualDelayChain
open ActualMotionQuasisymmetry ActualSatelliteCopyStage ActualStageProfilePeriods
open ActualNormalizedAttachmentMark ActualAllPriorTailOrdinaryStageCopySize
open ActualDynamicalRayOrder ActualDynamicalBoettcher ActualParameterBoettcher ParameterRaysCore
open UnboundedActualLargePriorPower
variable [Deg:CuspDegree]
set_option maxHeartbeats 3500000

private def cast_stage_periods {d p q p' q':ℕ}{hd:2≤d}{E:ExteriorData d}{x:ℂ}
    (hp:p=p')(hq:q=q')(S:Stage hd E x p q):Stage hd E x p' q':=by subst p';subst q';exact S
private lemma cast_stage_periods_center {d p q p' q':ℕ}{hd:2≤d}{E:ExteriorData d}{x:ℂ}
    (hp:p=p')(hq:q=q')(S:Stage hd E x p q):
    (cast_stage_periods hp hq S).center=S.center:=by subst p';subst q';rfl
private lemma cast_stage_periods_r {d p q p' q':ℕ}{hd:2≤d}{E:ExteriorData d}{x:ℂ}
    (hp:p=p')(hq:q=q')(S:Stage hd E x p q):
    (cast_stage_periods hp hq S).r=S.r:=by subst p';subst q';rfl
private lemma cast_stage_periods_rp {d p q p' q':ℕ}{hd:2≤d}{E:ExteriorData d}{x:ℂ}
    (hp:p=p')(hq:q=q')(S:Stage hd E x p q):
    (cast_stage_periods hp hq S).rootPoint=S.rootPoint:=by subst p';subst q';rfl
private lemma cast_stage_periods_copy {d p q p' q':ℕ}{hd:2≤d}{E:ExteriorData d}{x:ℂ}
    (hp:p=p')(hq:q=q')(S:Stage hd E x p q):
    (cast_stage_periods hp hq S).copy=S.copy:=by subst p';subst q';rfl
private def cast_chart_period {d p p':ℕ}{c:ℂ}(hp:p=p')(A:HyperbolicMultiplierChart d p c):HyperbolicMultiplierChart d p' c:=hp ▸ A
private lemma cast_chart_period_ψ {d p p':ℕ}{c:ℂ}(hp:p=p')(A:HyperbolicMultiplierChart d p c):
    (cast_chart_period hp A).ψ=A.ψ:=by subst p';rfl

/-- This is the genuine far ordinary portion of `OrdinaryTailRecordCopyEstimate`.
All preceding relative denominators are allowed. The far exponent b'
may be made smaller than the fixed available b without altering the
physical estimate, so the hard/mixed thresholds can be selected jointly. -/
theorem actual_tail_all_prior_ordinary_far_record {pBase:ℕ}{cBase:ℂ}(hcBase:IsCenter Deg.d cBase pBase)
    (E:ExteriorData Deg.d)(hE:∀c,E.chart c=parameterPhi Deg.d Deg.hd c):
    ∃ D b:ℝ,∃Qcut:ℕ,0<D∧0<b∧b≤1∧
    ∀ b':ℝ,0<b'→b'≤b→∀ Q p k:ℕ,Qcut≤Q→2≤Q→k≤Q→
      ∀ a c c' x:ℂ,Tail Deg.d Q pBase cBase p a→Link Deg.d p k a c→Link Deg.d (p*k) Q c c'→
      ∀ P:Stage Deg.hd E x p k,∀ S:Stage Deg.hd E x (p*k) Q,
      P.center=c→S.center=c'→IsConnected S.copy→
      ∀ (A:HyperbolicMultiplierChart Deg.d (p*k) c) (F:ℂ→ℂ) (ζ r z:ℂ),
      A.ψ 0=c→ContinuousOn F (closedBall (0:ℂ) 1)→EqOn F A.ψ (ball 0 1)→
      InjOn F (closedBall (0:ℂ) 1)→F '' closedBall 0 1=closure (connectedComponentIn (hyperbolicLocus Deg.d) c)→
      (F 1∈closure (connectedComponentIn (hyperbolicLocus Deg.d) a))→
      (∃ z₀:ℂ,ExactPeriodicPoint Deg.d (F 1) z₀ p∧IsPrimitiveRoot (cycleMultiplier Deg.d (F 1) z₀ p) k)→
      ‖ζ‖=1→F ζ=r→ExactPeriodicPoint Deg.d r z (p*k)→
      ζ^(Deg.d-1)=cycleMultiplier Deg.d r z (p*k)→
      IsPrimitiveRoot (cycleMultiplier Deg.d r z (p*k)) Q → (r∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c')) →
      P.r=F 1→S.r=r→(Q:ℝ)^(-b')≤‖ζ-1‖→
      ∀ u∈S.copy,∀v∈S.copy,‖u-v‖≤D*‖deriv A.ψ 0‖/(Q:ℝ)^(9/10:ℝ):=by
  obtain ⟨C,Lmin,D,b,Q₀,hC,hLm,hD,hb,hb1,hExist,hSize⟩:=actual_all_prior_tail_ordinary_stage_copy_size hcBase E hE
  let Qcut:=max Q₀ ⌈Real.exp Lmin⌉₊
  refine ⟨D,b,Qcut,hD,hb,hb1,?_⟩
  intro b' hb' hbb Q p k hQ hQ2 hkQ a c c' x hTail lk hNext P S hPcenter hScenter hConn A F ζ r z hA0 hF hFE hFI hImg hAnc hFM hζ hFζ hz hPow hPrim hrC hPR hSR hFar
  subst c
  have hQpos:0<(Q:ℝ):=by exact_mod_cast (show 0<Q by omega)
  have hQR:(2:ℝ)≤Q:=by exact_mod_cast hQ2
  have hQ₀:Q₀≤Q:=(le_max_left _ _).trans hQ
  have hLn:Lmin≤Real.log (10*(Q:ℝ)):=by
    have hQexp:Real.exp Lmin≤(Q:ℝ):=(Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp Lmin⌉₊≤Q from (le_max_right _ _).trans hQ))
    exact (Real.le_log_iff_exp_le (by positivity)).2 (by linarith)
  have hT:Tail Deg.d Q pBase cBase (p*k) P.center:=Tail.sat hTail lk hkQ
  have hNon:pBase<p*k:=hTail.period_ge.trans_lt (by
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (show 1<k by have:=lk.hk;omega) lk.ha.1)
  obtain ⟨R⟩:=hExist hNon hT
  obtain ⟨hNm,hKk⟩:=actual_stage_profile_periods E hE P R
  have hAllP:p*k=R.F.nm*R.F.k:=by rw [hNm,hKk]
  let P':Stage Deg.hd E x R.F.nm R.F.k:=cast_stage_periods hNm.symm hKk.symm P
  let S':Stage Deg.hd E x (R.F.nm*R.F.k) Q:=cast_stage_periods hAllP rfl S
  have hP'C:P'.center=P.center:=cast_stage_periods_center hNm.symm hKk.symm P
  have hS'r:S'.r=S.r:=cast_stage_periods_r hAllP rfl S
  have hS'point:S'.rootPoint=S.rootPoint:=cast_stage_periods_rp hAllP rfl S
  have hS'copy:S'.copy=S.copy:=cast_stage_periods_copy hAllP rfl S
  have hPar:a∈attractingPeriodLocus Deg.d p:=actual_center_mem_locus Deg.hd lk.ha
  obtain ⟨a₀,b₀,ha₀,hb₀,A₀,B₀,FP₀,FC₀,ξ₀,z',hA0',hB0',hF0,hEq0,hG0,hGE,hξ₀,hPrim',hAtt,hCl,hZ,hM⟩:=lk.mark
  let AP₀:HyperbolicMultiplierChart Deg.d p a:=hA0' ▸ actual_rebase_center_chart A₀
  obtain ⟨FP,hFP,hEqP,_,hImgP,_,_⟩:=AP₀.continuous_injective_closedDisk_extension Deg.hd hPar
  obtain ⟨z₀,hz₀,hPrim₀⟩:=hFM
  obtain ⟨ξ,hξ,hξEq,hξM⟩:=actual_normalized_satellite_attachment Deg.hd lk.hk hPar AP₀ hFP hEqP hImgP hAnc hz₀ hPrim₀
  let AP:HyperbolicMultiplierChart Deg.d R.F.nm a:=cast_chart_period hNm.symm AP₀
  let AC:HyperbolicMultiplierChart Deg.d (R.F.nm*R.F.k) P.center:=cast_chart_period hAllP A
  have hAPψ:AP.ψ=AP₀.ψ:=cast_chart_period_ψ hNm.symm AP₀
  have hACψ:AC.ψ=A.ψ:=cast_chart_period_ψ hAllP A
  have hPar':a∈attractingPeriodLocus Deg.d R.F.nm:=by rwa [hNm]
  have hEqP':EqOn FP AP.ψ (ball 0 1):=by rwa [hAPψ]
  have hEqC:EqOn F AC.ψ (ball 0 1):=by rwa [hACψ]
  have hAC0:AC.ψ 0=P.center:=by rwa [hACψ]
  have hRoot:F 1∈closure (connectedComponentIn (hyperbolicLocus Deg.d) P.center):=by
    rw [←hImg];exact ⟨1,mem_closedBall_zero_iff.2 (by simp),rfl⟩
  have hPrimξ:IsPrimitiveRoot (ξ^(Deg.d-1)) R.F.k:=by rw [hKk,hξM];exact hPrim₀
  have hz₀':ExactPeriodicPoint Deg.d (F 1) z₀ R.F.nm:=by rwa [hNm]
  have hμ₀:cycleMultiplier Deg.d (F 1) z₀ R.F.nm=ξ^(Deg.d-1):=by rw [hNm,hξM]
  have hSM:=S.multiplier_eq_of_named_satellite hSR hz hPrim
  have hTarget:F ζ=S'.r:=by rw [hS'r,hSR];exact hFζ
  have hEta:ζ^(Deg.d-1)=cycleMultiplier Deg.d S'.r S'.rootPoint (R.F.nm*R.F.k):=by
    rw [hS'r,hS'point,hNm,hKk];exact hPow.trans hSM
  obtain ⟨ν,hν,ν',hνμ,hInv⟩:=actual_primitive_rotation_index hQ2 hPrim
  have hCo:IsCoprime (ν:ℤ) (Q:ℤ):=by
    obtain ⟨j,hj⟩:=hInv
    refine ⟨ν',-j,?_⟩
    nlinarith only [hj]
  have hXi:cycleMultiplier Deg.d S'.r S'.rootPoint (R.F.nm*R.F.k)=phaseAngle ((ν:ℝ)/Q):=by
    rw [hS'r,hS'point,hNm,hKk];exact hSM.symm.trans hνμ
  have hNe:ζ^(Deg.d-1)≠1:=by
    intro he
    have hprim:IsPrimitiveRoot (ζ^(Deg.d-1)) Q:=hPow.symm ▸ hPrim
    have hdiv:=hprim.dvd_of_pow_eq_one 1 (by rw [he,one_pow])
    have:=Nat.dvd_one.1 hdiv
    omega
  let δ:ℝ:=(Q:ℝ)^(-b')
  have hδ:0<δ:=Real.rpow_pos_of_pos hQpos _
  have hδ1:δ≤1:=Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1≤Q by omega)) (by linarith)
  have hδL:Real.log (1/δ)≤b*Real.log (10*(Q:ℝ)):=
    (separation_log_of_power hb'.le (by omega:1≤Q) (le_rfl:(Q:ℝ)^(-b')≤δ)).trans
      (mul_le_mul_of_nonneg_right hbb (Real.log_nonneg (by linarith)))
  have hSize':∀u∈S'.copy,∀v∈S'.copy,‖u-v‖≤D*‖deriv AC.ψ 0‖*(Q:ℝ)^(-(9/10:ℝ)):=
    hSize hQ₀ hQ2 hCo hInv hLn hT hNon R P' S' hP'C hPar' AP AC FP F hFP hEqP' hF hEqC hFI hRoot hAC0
      ξ z₀ hξ hPrimξ hξEq.symm hz₀' hμ₀ ζ hζ hTarget hEta hXi hNe δ hδ hδ1 hδL hFar
  rw [hS'copy,hACψ] at hSize'
  intro u hu v hv
  exact (hSize' u hu v hv).trans_eq (by simp only [Real.rpow_neg hQpos.le,div_eq_mul_inv])
end GeneralMultibrot.ActualSibling21

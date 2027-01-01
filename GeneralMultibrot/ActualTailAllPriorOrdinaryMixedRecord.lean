/- Genuine three-consecutive-stage ordinary mixed record adapter.
The actual older NF profile is based at the older physical Stage.center;
the current marked component chart is the one supplied by the actual
classification; all old/middle/young attachment phases and their
multipliers are derived from the literal physical Link/Stage records. -/
module
public import GeneralMultibrot.ActualTailRecordTripleCopyReduction
public import GeneralMultibrot.ActualAllPriorMixedTailStageCopySize
public import GeneralMultibrot.ActualStageProfilePeriods
public import GeneralMultibrot.ActualFrameFromPhysicalLink
public import GeneralMultibrot.ActualLinkRootData
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling21
open UnboundedCuspTheory (CuspDegree)
open UnboundedActualCenterFrame UnboundedActualTailDelay UnboundedActualDelayChain
open ActualMotionQuasisymmetry ActualSatelliteCopyStage ActualStageProfilePeriods
open ActualNormalizedAttachmentMark ActualAllPriorMixedTailStageCopySize
open ActualDynamicalRayOrder ActualDynamicalBoettcher ActualParameterBoettcher ParameterRaysCore
variable [Deg:CuspDegree]
set_option maxHeartbeats 4200000

private def mix_cast_stage {d p q p' q':ℕ}{hd:2≤d}{E:ExteriorData d}{x:ℂ}
    (hp:p=p')(hq:q=q')(S:Stage hd E x p q):Stage hd E x p' q':=by subst p';subst q';exact S
private lemma mix_cast_stage_center {d p q p' q':ℕ}{hd:2≤d}{E:ExteriorData d}{x:ℂ}
    (hp:p=p')(hq:q=q')(S:Stage hd E x p q):
    (mix_cast_stage hp hq S).center=S.center:=by subst p';subst q';rfl
private lemma mix_cast_stage_r {d p q p' q':ℕ}{hd:2≤d}{E:ExteriorData d}{x:ℂ}
    (hp:p=p')(hq:q=q')(S:Stage hd E x p q):
    (mix_cast_stage hp hq S).r=S.r:=by subst p';subst q';rfl
private lemma mix_cast_stage_pt {d p q p' q':ℕ}{hd:2≤d}{E:ExteriorData d}{x:ℂ}
    (hp:p=p')(hq:q=q')(S:Stage hd E x p q):
    (mix_cast_stage hp hq S).rootPoint=S.rootPoint:=by subst p';subst q';rfl
private lemma mix_cast_stage_copy {d p q p' q':ℕ}{hd:2≤d}{E:ExteriorData d}{x:ℂ}
    (hp:p=p')(hq:q=q')(S:Stage hd E x p q):
    (mix_cast_stage hp hq S).copy=S.copy:=by subst p';subst q';rfl
private def mix_cast_chart {d p p':ℕ}{c c':ℂ}(hp:p=p')(hc:c=c')
    (A:HyperbolicMultiplierChart d p c):HyperbolicMultiplierChart d p' c':=by subst p';subst c';exact A
private lemma mix_cast_chart_ψ {d p p':ℕ}{c c':ℂ}(hp:p=p')(hc:c=c')(A:HyperbolicMultiplierChart d p c):
    (mix_cast_chart hp hc A).ψ=A.ψ:=by subst p';subst c';rfl

/-- Near designated root, small current denominator with arbitrary older
relative denominator: true entire young Stage.copy contracts at the
record's power rate, using exactly the three actual consecutive stages
of `OrdinaryTailRecordTripleCopyEstimate`. No estimate on the nearby
ordinary full wake, or assumed older physical profile, is used. -/
theorem actual_tail_all_prior_ordinary_mixed_record {pBase:ℕ}{cBase:ℂ}(hcBase:IsCenter Deg.d cBase pBase)
    {aTarget:ℝ}(haTarget:0<aTarget)(E:ExteriorData Deg.d)(hE:∀c,E.chart c=parameterPhi Deg.d Deg.hd c):
    ∃ θ D:ℝ,∃Qcut:ℕ,0<θ∧θ≤1/100∧0<D∧
    ∀ θ':ℝ,0<θ'→θ'≤θ→∀ Q p k:ℕ,Qcut≤Q→2≤Q→k≤Q→(k:ℝ)≤(Q:ℝ)^θ'→
      ∀ a c c' x:ℂ,Tail Deg.d Q pBase cBase p a→Link Deg.d p k a c→Link Deg.d (p*k) Q c c'→
      ∀ pOld kOld:ℕ,∀ aOld:ℂ,p=pOld*kOld→kOld≤Q→
      Tail Deg.d Q pBase cBase pOld aOld→Link Deg.d pOld kOld aOld a→
      ∀ P₀:Stage Deg.hd E x pOld kOld,∀ P:Stage Deg.hd E x p k,∀ S:Stage Deg.hd E x (p*k) Q,
      P₀.center=a→P.center=c→S.center=c'→IsConnected S.copy→
      ∀ (A:HyperbolicMultiplierChart Deg.d (p*k) c) (F:ℂ→ℂ) (η r z:ℂ),
      A.ψ 0=c→ContinuousOn F (closedBall (0:ℂ) 1)→EqOn F A.ψ (ball 0 1)→
      InjOn F (closedBall (0:ℂ) 1)→F '' closedBall 0 1=closure (connectedComponentIn (hyperbolicLocus Deg.d) c)→
      (F 1∈closure (connectedComponentIn (hyperbolicLocus Deg.d) a))→
      (∃ z₀:ℂ,ExactPeriodicPoint Deg.d (F 1) z₀ p∧IsPrimitiveRoot (cycleMultiplier Deg.d (F 1) z₀ p) k)→
      ‖η‖=1→F η=r→ExactPeriodicPoint Deg.d r z (p*k)→
      η^(Deg.d-1)=cycleMultiplier Deg.d r z (p*k)→
      IsPrimitiveRoot (cycleMultiplier Deg.d r z (p*k)) Q → (r∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c')) →
      P.r=F 1→S.r=r→‖η-1‖≤(Q:ℝ)^(-aTarget)→
      ∀ u∈S.copy,∀v∈S.copy,‖u-v‖≤D*‖deriv A.ψ 0‖/(Q:ℝ)^(9/10:ℝ):=by
  obtain ⟨C,Lmin,θ,D,Q₀,hC,hLm,hθ,hθ1,hD,hExist,hSize⟩:=actual_all_prior_mixed_tail_stage_copy_size hcBase haTarget E hE
  let Qcut:=max Q₀ ⌈Real.exp Lmin⌉₊
  refine ⟨θ,D,Qcut,hθ,hθ1,hD,?_⟩
  intro θ' hθ' hθle Q p k hQ hQ2 hkQ hkPow a c c' x hTail lk hNext pOld kOld aOld hOldPer hOldQ hOldTail hOldLink P₀ P S hOldCenter hPcenter hScenter hConn A F η r z hA0 hF hFE hFI hImg hAnc hFM hη hFη hz hPow hPrim hrC hPR hSR hNear
  subst p
  subst a
  subst c
  have hQpos:0<(Q:ℝ):=by exact_mod_cast (show 0<Q by omega)
  have hQ1:1≤(Q:ℝ):=by exact_mod_cast (show 1≤Q by omega)
  have hQ₀:Q₀≤Q:=(le_max_left _ _).trans hQ
  have hLn:Lmin≤Real.log (10*(Q:ℝ)):=by
    have hQexp:Real.exp Lmin≤(Q:ℝ):=(Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp Lmin⌉₊≤Q from (le_max_right _ _).trans hQ))
    exact (Real.le_log_iff_exp_le (by positivity)).2 (by linarith)
  have hkPow':(k:ℝ)≤(Q:ℝ)^θ:=hkPow.trans (Real.rpow_le_rpow_of_exponent_le hQ1 hθle)
  have hNon:pBase<pOld*kOld:=hOldTail.period_ge.trans_lt (by
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (show 1<kOld by have:=hOldLink.hk;omega) hOldLink.ha.1)
  obtain ⟨R⟩:=hExist hNon hTail
  obtain ⟨hNm,hKk⟩:=actual_stage_profile_periods E hE P₀ R
  have hN:pOld*kOld=R.F.nm*R.F.k:=by rw [hNm,hKk]
  have hN1:(pOld*kOld)*k=(R.F.nm*R.F.k)*k:=congrArg (fun s:ℕ=>s*k) hN
  let Old':Stage Deg.hd E x R.F.nm R.F.k:=mix_cast_stage hNm.symm hKk.symm P₀
  let Mid':Stage Deg.hd E x (R.F.nm*R.F.k) k:=mix_cast_stage hN rfl P
  let Young':Stage Deg.hd E x ((R.F.nm*R.F.k)*k) Q:=mix_cast_stage hN1 rfl S
  have hOld'C:Old'.center=P₀.center:=mix_cast_stage_center hNm.symm hKk.symm P₀
  have hMid'C:Mid'.center=P.center:=mix_cast_stage_center hN rfl P
  have hMid'R:Mid'.r=P.r:=mix_cast_stage_r hN rfl P
  have hYoung'R:Young'.r=S.r:=mix_cast_stage_r hN1 rfl S
  have hYoung'Pt:Young'.rootPoint=S.rootPoint:=mix_cast_stage_pt hN1 rfl S
  have hYoung'Copy:Young'.copy=S.copy:=mix_cast_stage_copy hN1 rfl S
  have hPar:aOld∈attractingPeriodLocus Deg.d pOld:=actual_center_mem_locus Deg.hd hOldLink.ha
  have hOldAt:P₀.center∈attractingPeriodLocus Deg.d (pOld*kOld):=actual_center_mem_locus Deg.hd hOldLink.hb
  obtain ⟨AC₀,FC,hAC₀0,hFC,hEqC₀,hInj,hImgC,hOldAnc,z₀,hz₀,hPrim₀⟩:=actual_link_normalized_child_chart Deg.hd hOldLink
  obtain ⟨a₀,b₀,ha₀,hb₀,A₀,B₀,FP₀,FC₀,ξ₀,z',hA0',hB0',hF0,hEq0,hG0,hGE,hξ₀,hPrim',hAtt,hCl,hZ,hM⟩:=hOldLink.mark
  let AP₀:HyperbolicMultiplierChart Deg.d pOld aOld:=hA0' ▸ actual_rebase_center_chart A₀
  obtain ⟨FP,hFP,hEqP,_,hImgP,_,_⟩:=AP₀.continuous_injective_closedDisk_extension Deg.hd hPar
  obtain ⟨ξ,hξ,hξEq,hξM⟩:=actual_normalized_satellite_attachment Deg.hd hOldLink.hk hPar AP₀ hFP hEqP hImgP hOldAnc hz₀ hPrim₀
  let AP:HyperbolicMultiplierChart Deg.d R.F.nm aOld:=mix_cast_chart hNm.symm rfl AP₀
  let AC:HyperbolicMultiplierChart Deg.d (R.F.nm*R.F.k) P₀.center:=mix_cast_chart hN rfl AC₀
  let AC1:HyperbolicMultiplierChart Deg.d ((R.F.nm*R.F.k)*k) Mid'.center:=mix_cast_chart hN1 hMid'C.symm A
  have hAPψ:AP.ψ=AP₀.ψ:=mix_cast_chart_ψ hNm.symm rfl AP₀
  have hACψ:AC.ψ=AC₀.ψ:=mix_cast_chart_ψ hN rfl AC₀
  have hAC1ψ:AC1.ψ=A.ψ:=mix_cast_chart_ψ hN1 hMid'C.symm A
  have hPar':aOld∈attractingPeriodLocus Deg.d R.F.nm:=by rwa [hNm]
  have hEqP':EqOn FP AP.ψ (ball 0 1):=by rwa [hAPψ]
  have hEqC:EqOn FC AC.ψ (ball 0 1):=by rwa [hACψ]
  have hAC0:AC.ψ 0=P₀.center:=by rwa [hACψ]
  have hRoot:FC 1∈closure (connectedComponentIn (hyperbolicLocus Deg.d) P₀.center):=by
    rw [←hImgC];exact ⟨1,mem_closedBall_zero_iff.2 (by simp),rfl⟩
  have hPrimξ:IsPrimitiveRoot (ξ^(Deg.d-1)) R.F.k:=by rw [hKk,hξM];exact hPrim₀
  have hz₀':ExactPeriodicPoint Deg.d (FC 1) z₀ R.F.nm:=by rwa [hNm]
  have hμ₀:cycleMultiplier Deg.d (FC 1) z₀ R.F.nm=ξ^(Deg.d-1):=by rw [hNm,hξM]
  have hEqC1:EqOn F AC1.ψ (ball 0 1):=by rwa [hAC1ψ]
  have hFC11:F 1=Mid'.r:=by rw [hMid'R,hPR]
  have hRootT:Young'.r∈closure (connectedComponentIn (hyperbolicLocus Deg.d) Mid'.center):=by
    rw [hYoung'R,hSR,hMid'C,←hImg]
    exact ⟨η,mem_closedBall_zero_iff.2 hη.le,hFη⟩
  obtain ⟨w,hw,hPrimW⟩:=hFM
  obtain ⟨ζ,hζ,hζEq,hζM⟩:=actual_normalized_satellite_attachment Deg.hd lk.hk hOldAt AC₀ hFC hEqC₀ hImgC hAnc hw hPrimW
  have hPrimZ:IsPrimitiveRoot (ζ^(Deg.d-1)) k:=hζM.symm ▸ hPrimW
  have hAttach:FC ζ=Mid'.r:=hζEq.trans hFC11
  have hSM:=S.multiplier_eq_of_named_satellite hSR hz hPrim
  have hChild:F η=Young'.r:=by rw [hYoung'R,hSR];exact hFη
  have hEta:η^(Deg.d-1)=cycleMultiplier Deg.d Young'.r Young'.rootPoint ((R.F.nm*R.F.k)*k):=by
    rw [hYoung'R,hYoung'Pt,hNm,hKk];exact hPow.trans hSM
  obtain ⟨ν,hν,ν',hνμ,hInv⟩:=actual_primitive_rotation_index hQ2 hPrim
  have hCo:IsCoprime (ν:ℤ) (Q:ℤ):=by
    obtain ⟨j,hj⟩:=hInv
    refine ⟨ν',-j,?_⟩
    nlinarith only [hj]
  have hXi:cycleMultiplier Deg.d Young'.r Young'.rootPoint ((R.F.nm*R.F.k)*k)=phaseAngle ((ν:ℝ)/Q):=by
    rw [hYoung'R,hYoung'Pt,hNm,hKk];exact hSM.symm.trans hνμ
  have hNe:η^(Deg.d-1)≠1:=by
    intro he
    have hprim:IsPrimitiveRoot (η^(Deg.d-1)) Q:=hPow.symm ▸ hPrim
    have hdiv:=hprim.dvd_of_pow_eq_one 1 (by rw [he,one_pow])
    have:=Nat.dvd_one.1 hdiv
    omega
  have hSize':∀u∈Young'.copy,∀v∈Young'.copy,‖u-v‖≤D*‖deriv AC1.ψ 0‖*(Q:ℝ)^(-(9/10:ℝ)):=
    hSize hQ₀ hQ2 lk.hk hkPow' hCo hInv hLn hTail hNon R Old' Mid' Young' hOld'C
      hPar' AP AC FP FC hFP hEqP' hFC hEqC hInj hRoot hAC0 ξ z₀ hξ hPrimξ hξEq.symm hz₀' hμ₀
      AC1 F hF hEqC1 hFC11 hRootT ζ hζ hPrimZ hAttach η hη hNear hChild hEta hXi hNe
  rw [hYoung'Copy,hAC1ψ] at hSize'
  intro u hu v hv
  exact (hSize' u hu v hv).trans_eq (by simp only [Real.rpow_neg hQpos.le,div_eq_mul_inv])
end GeneralMultibrot.ActualSibling21

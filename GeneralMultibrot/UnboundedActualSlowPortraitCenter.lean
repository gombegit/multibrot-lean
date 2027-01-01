/- Actual identification of the slow radial portrait at its physical
superattracting center. Rebase the normalized circle lift to the
genuine marked Fatou phase, then consume exact all-bin literal words. -/
module
public import GeneralMultibrot.UnboundedActualSlowRadialPortrait
public import GeneralMultibrot.UnboundedActualCenterChartRotation
public import GeneralMultibrot.UnboundedSiblingRebaseCenterBin
public import GeneralMultibrot.UnboundedActualSiblingAllBinWords
public import GeneralMultibrot.CenterInternalFixedMarks
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualSlowPortraitCenter
open CriticalValueBlaschkeMotion UnboundedActualCenterChartRotation
open UnboundedSiblingRebaseCenterBin UnboundedSiblingCircleTracking UnboundedSiblingCircleLift UnboundedSiblingCircleExpansion
open UnboundedSiblingMovingAccess UnboundedActualSiblingAllBinWords UnboundedActualSiblingDigitSystem
open UnboundedSiblingAnglesGeneral CenterPhaseJordan CenterPhaseDynamics CenterInternalFixedMarks
open ActualDynamicalRayOrder ActualCoLandingPeriod ActualRayStripPullback
open FatouComponentCover CenterBasinChart AttractingBasinImmediate
set_option maxHeartbeats 3000000

theorem actual_slow_center_marks {k p q:ℕ} (hk:0<k) (hp:2≤p) (hq:2≤q)
    {H:Set ℂ}(F:Family (k+1) p H)(C:Ico (0:ℝ) 1→H)
    (hμ:∀ s:Ico (0:ℝ) 1,cycleMultiplier (k+1) (C s:ℂ) (F.a (C s)) p=(s:ℝ)*phaseAngle (1/(q:ℝ)))
    (P:SlowRadialPortrait hk hq F C)
    (s₀:Ico (0:ℝ) 1) (hs₀:(s₀:ℝ)=0)
    (hc:IsCenter (k+1) (C s₀:ℂ) p)
    (G:MarkedPhaseFamily (k+1) p (C s₀:ℂ)):
    ∃ j:ℕ,j<k ∧∀ i:Fin q,(P.D i s₀).z=
      G.H 1 (phaseAngle ((j:ℝ)/(k:ℝ)+((k+1:ℕ):ℝ)^i.val/(((k+1:ℕ):ℝ)^q-1))) := by
  have hd:2≤k+1:=by omega
  have hp0:0<p:=by omega
  have hq0:0<q:=by omega
  let c:ℂ:=C s₀
  let a:=F.a (C s₀)
  let U:=fatouComponent (k+1) c c
  obtain ⟨_,_,_,_,hcI,_,_⟩:=actual_attracting_criticalValue_period hd (F.a_spec (C s₀)).2.1 (F.a_spec (C s₀)).2.2
  have ha:a∈U:=(F.a_spec (C s₀)).1
  have hUeq:U=fatouComponent (k+1) c a:=connectedComponentIn_eq ha
  have hcrit0:criticalIter (k+1) c 0=c:=by simp [criticalIter]
  have hcP:(criticalIter (k+1) c)^[p] c=c:=by
    calc
      _ = (criticalIter (k+1) c)^[p] (criticalIter (k+1) c 0):=congrArg _ hcrit0.symm
      _ = criticalIter (k+1) c 0:=by
        have hP0:(criticalIter (k+1) c)^[p] 0=0:=hc.periodic.2
        rw [←iterate_succ_apply,iterate_succ_apply',hP0]
      _ = c:=hcrit0
  have haEq:c=a:=actual_attracting_return_fixed_unique hd hp0 (F.a_spec (C s₀)).2.1.periodic.2
    (F.a_spec (C s₀)).2.2 (hUeq ▸ mem_connectedComponentIn hcI) hcP
  have hGchart:∃ B:ClosedPhaseChart U c,G.H 1=B.H:=by
    have hc1:(criticalIter (k+1) (C s₀:ℂ))^[1] 0=c:=by simpa only [iterate_one] using hcrit0
    have aux {v:ℂ}(hv:v=c)(h:∃ B:ClosedPhaseChart (fatouComponent (k+1) c v) v,G.H 1=B.H):
        ∃ B:ClosedPhaseChart U c,G.H 1=B.H:=by rw [hv] at h;exact h
    exact aux hc1 (G.chart 1 (by omega))
  obtain ⟨G₁,hG₁⟩:=hGchart
  have hRotGen {U:Set ℂ}{a c:ℂ}(D:BasinDisc U a)(H:ClosedPhaseChart U c)(h:a=c):
      ∃ e:ℂ,‖e‖=1∧∀ z∈ball (0:ℂ) 1,H.H z=D.ψ (e*z):=by
    subst a;exact actual_chart_rotation D H
  obtain ⟨e,he,hE⟩:=hRotGen (F.G (C s₀)) G₁ haEq.symm
  have he0:e≠0:=norm_ne_zero_iff.1 (by rw [he];exact one_ne_zero)
  let η:=P.η s₀
  have hηN:‖η‖=1:=P.ηnorm s₀
  obtain ⟨A,hA⟩:=exists_real_angle (show ‖η/e‖=1 by rw [norm_div,hηN,he,div_one])
  have hAη:e*phaseAngle A=η:=by rw [hA];field_simp
  let θ:ℝ:=1/(q:ℝ)
  let t:=P.T s₀
  have hMu:cycleMultiplier (k+1) c a p=0:=by
    rw [hμ s₀,hs₀,ofReal_zero,zero_mul]
  have hu0:F.u (C s₀)=0:=F.critical_radius_zero hd (C s₀) hMu
  have ht0:(t:ℝ)=0:=by rw [show (t:ℝ)=‖F.u (C s₀)‖ from P.Tnorm s₀,hu0,norm_zero]
  let L:=liftReturn (k+1) θ t
  have hL0(y:ℝ):L y=θ+((k+1:ℕ):ℝ)*y+(((k+1:ℕ):ℝ)+1)/2:=by
    change liftReturn (k+1) θ t y=_
    rw [ht0,liftReturn_zero _ (by omega)]
  have hPhysPow(w:ℂ)(hw:w∈ball 0 1):
      F.returnMap (C s₀) (e*w)=e*w^(k+1):=by
    let ψ:ℂ→ℂ:=(F.G (C s₀)).ψ
    have hew:e*w∈ball (0:ℂ) 1:=by rw [mem_ball_zero_iff,norm_mul,he,one_mul];exact mem_ball_zero_iff.1 hw
    have hwPow:w^(k+1)∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 (by
      rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hw) (by omega))
    have hewPow:e*w^(k+1)∈ball (0:ℂ) 1:=by rw [mem_ball_zero_iff,norm_mul,he,one_mul];exact mem_ball_zero_iff.1 hwPow
    apply (F.G (C s₀)).ψbij.injOn (F.disk_maps hd _ hew) hewPow
    rw [←F.disk_semi hd _ _ hew,←hE w hw,←hE _ hwPow,←hG₁]
    exact actual_marked_phase_return hp0 G 1 (by omega) _ (ball_subset_closedBall hw)
  have hPhysClosed:EqOn (fun z=>F.returnMap (C s₀) (e*z)) (fun z=>e*z^(k+1)) (closedBall (0:ℂ) 1):=by
    apply (show EqOn (fun z=>F.returnMap (C s₀) (e*z)) (fun z=>e*z^(k+1)) (ball 0 1) from hPhysPow).of_subset_closure
    · exact (F.return_continuous_closed hd _).comp (by fun_prop) (fun z hz=>by rw [mem_closedBall_zero_iff,norm_mul,he,one_mul];exact mem_closedBall_zero_iff.1 hz)
    · fun_prop
    · exact ball_subset_closedBall
    · rw [closure_ball (0:ℂ) (r:=1) (by norm_num)]
  have hRel(y:ℝ):phaseAngle (((k+1:ℕ):ℝ)*(A+y))=phaseAngle (A+L y):=by
    have h1:=hPhysClosed (mem_closedBall_zero_iff.2 (norm_phaseAngle (A+y)).le)
    have h2:=P.ηreturn s₀ (phaseAngle y) (mem_closedBall_zero_iff.2 (norm_phaseAngle y).le)
    have heq:e*phaseAngle (A+y)=η*phaseAngle y:=by rw [UnboundedSiblingCircleLift.phase_add,←mul_assoc,hAη]
    change F.returnMap (C s₀) (e*phaseAngle (A+y))=e*(phaseAngle (A+y))^(k+1) at h1
    rw [heq,←phaseAngle_pow] at h1
    have h2':F.returnMap (C s₀) (η*phaseAngle y)=η*phaseAngle (L y):=by
      rw [show η=P.η s₀ from rfl,h2,←P.Tnorm s₀]
      rw [show L=liftReturn (k+1) θ t from rfl,liftReturn_phase θ t.2.1 t.2.2 (by omega)]
      exact mul_assoc _ _ _
    rw [h2',←hAη,mul_assoc,←UnboundedSiblingCircleLift.phase_add] at h1
    exact (mul_left_cancel₀ he0 h1).symm
  let x:ℕ→ℝ:=fun i=>A+markLift hd hq0 θ t (P.K i)
  let l:=markLift hd (q:=1) one_pos θ t P.j
  let r:=markLift hd (q:=1) one_pos θ t (P.j+1)
  have hl:L l=l+P.j:=by
    have hh:=markLift_eq hd (q:=1) one_pos θ t P.j
    change (liftReturn (k+1) θ t)^[1] l-l=P.j at hh
    rw [iterate_one] at hh
    change L l-l=P.j at hh
    linarith
  have hr:L r=r+(P.j:ℝ)+1:=by
    have hh:=markLift_eq hd (q:=1) one_pos θ t (P.j+1)
    change (liftReturn (k+1) θ t)^[1] r-r=↑(P.j+1) at hh
    rw [iterate_one] at hh
    push_cast at hh
    change L r-r=↑P.j+1 at hh
    linarith
  have hGap:A+r=(A+l)+1/(((k+1:ℕ):ℝ)-1):=by
    rw [hL0] at hl hr
    have hdR:1<((k+1:ℕ):ℝ):=by exact_mod_cast (show 1<k+1 by omega)
    have he:r-l=1/(((k+1:ℕ):ℝ)-1):=(eq_div_iff (sub_pos.2 hdR).ne').2 (by linarith only [hl,hr])
    linarith
  have hFixed:phaseAngle (((k+1:ℕ):ℝ)*(A+l))=phaseAngle (A+l):=by
    rw [hRel,hl,←add_assoc,phaseAngle_add_int]
  have hX(i:ℕ)(hi:i<q):x i∈Ioo (A+l) (A+r):=by
    have h: l<markLift hd hq0 θ t (P.K i) ∧ markLift hd hq0 θ t (P.K i)<r:=(P.bin t).1 i hi
    exact ⟨by dsimp [x];linarith [h.1],by dsimp [x];linarith [h.2]⟩
  have hMono(i j:ℕ)(hij:i<j)(hj:j<q):x i<x j:=by
    have h:markLift hd hq0 θ t (P.K i)<markLift hd hq0 θ t (P.K j):=(P.bin t).2.1 i j hij hj
    dsimp [x];linarith
  have hTurn(i:ℕ)(hi:i<q):phaseAngle (((k+1:ℕ):ℝ)*x i)=phaseAngle (x ((i+1)%q)):=by
    dsimp [x]
    rw [hRel,UnboundedSiblingCircleLift.phase_add,UnboundedSiblingCircleLift.phase_add,(P.bin t).2.2 i hi]
  obtain ⟨j,hj,hClass⟩:=rebase_center_bin hd hq hGap hFixed x hX hMono hTurn
  refine ⟨j,by omega,?_⟩
  intro i
  have hbD:(P.D i s₀).b=e*phaseAngle (x i.val):=by
    rw [(P.Ddata i s₀).1]
    dsimp [x,η,θ,t]
    rw [UnboundedSiblingCircleLift.phase_add,←mul_assoc,hAη]
  let D:=P.D i s₀
  let w₀:=phaseAngle (x i.val)
  have hDψ:D.ψ=(F.G (C s₀)).ψ:=(P.Ddata i s₀).2.2.1
  have hDland:=D.land
  have hLlim:Tendsto (fun s:ℝ=>D.L (-I*(s:ℂ))/e) (𝓝[>] (0:ℝ)) (𝓝 w₀):=by
    have ht:Tendsto (fun s:ℝ=> -I*(s:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
      simpa using ((Complex.continuous_ofReal.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds).const_mul (-I)
    have hT:D.L 0=e*w₀:=D.L0.trans hbD
    have hh:= (D.LA.continuousAt.tendsto.comp ht).div_const e
    simpa [hT,Function.comp_def,he0] using hh
  have hIn:∀ᶠ s:ℝ in 𝓝[>] (0:ℝ),D.L (-I*(s:ℂ))/e∈ball 0 1:=by
    have ht:Tendsto (fun s:ℝ=> -I*(s:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
      simpa using ((Complex.continuous_ofReal.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds).const_mul (-I)
    filter_upwards [ht.eventually D.sign,self_mem_nhdsWithin] with s hS hs
    rw [mem_ball_zero_iff,norm_div,he,div_one]
    apply hS.2
    simp [Complex.mul_im,show 0<s from hs]
  have hLlim':Tendsto (fun s:ℝ=>D.L (-I*(s:ℂ))/e) (𝓝[>] (0:ℝ)) (𝓝[closedBall 0 1] w₀):=
    tendsto_nhdsWithin_iff.2 ⟨hLlim,hIn.mono fun _ h=>ball_subset_closedBall h⟩
  have hw₀: w₀∈closedBall (0:ℂ) 1:=mem_closedBall_zero_iff.2 (norm_phaseAngle _).le
  have hLandH:= (G₁.cont w₀ hw₀).tendsto.comp hLlim'
  have hLandD:Tendsto (fun s:ℝ=>D.ψ (D.L (-I*(s:ℂ)))) (𝓝[>] (0:ℝ)) (𝓝 (G₁.H w₀)):=by
    apply hLandH.congr'
    filter_upwards [hIn] with s hs
    change G₁.H (D.L (-I*(s:ℂ))/e)=D.ψ (D.L (-I*(s:ℂ)))
    rw [hE _ hs,hDψ]
    congr 1
    field_simp [he0]
  have heD:D.z=G₁.H w₀:=tendsto_nhds_unique D.land hLandD
  change D.z=_
  rw [heD,←hG₁]
  congr 1
  simpa only [w₀,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] using hClass i.val i.isLt

end GeneralMultibrot.UnboundedActualSlowPortraitCenter

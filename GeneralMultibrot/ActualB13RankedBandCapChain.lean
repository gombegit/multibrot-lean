/- All d actual cyclic raw caps in the SAME disk sheet. Internal
adjacent tips have literally identical disk coordinates because
their real ordinary mark agrees and finite area gives genuine
approach-limit uniqueness. The last tip uses the actual small-hole
ring deck, bounded by one. Reconstructed unverified draft. -/
module
public import GeneralMultibrot.ActualB13RankedBandLeftCaps
public import GeneralMultibrot.ActualB13BandNoncutSameMark
public import GeneralMultibrot.ActualB13StripUniqueLanding
public import GeneralMultibrot.ActualB13BandLastDiskLimit
public import GeneralMultibrot.ActualB13NestedBandInteriorEndpoint
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ActualOrbitPortraitUnlink (physicalStrip_eq_angle_ray)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4800000
local notation "𝔻" => ball (0:ℂ) 1

def rankSuccessor {d:ℕ}(hd:2≤d)(i:Fin d):Fin d:=
    ⟨(i.val+1)%d,Nat.mod_lt _ (by omega)⟩

structure RankedPhysicalCaps {d n:ℕ} {hd:2≤d}{c a:ℂ}{α β H:ℝ}{Q W:Set ℂ}
    (R:RawRankCensus hd c n a α β H Q W)
    {p P:ℂ→ℂ}{h:ℝ}(L:ActualLiftedEnd p P h)
    (F G:ℂ→ℂ)(zret:ℝ×ℝ→ℂ)(m C:ℝ)
    (W₀:RankedBandLeftCaps R L F G zret m C) where
  closing:ℤ
  closingBound:|(closing:ℝ)|≤1
  lastTip:ℂ
  lastExact:lastTip=L.T' (L.T 0+closing)
  lastMem:lastTip∈𝔻
  lastNear:dd 0 lastTip≤2*C+π/m
  nextTip:Fin d→ℂ
  nextExact:∀i,nextTip i=if i.val+1 < d then W₀.v (rankSuccessor hd i) else lastTip
  nextMem:∀i,nextTip i∈𝔻
  nextPhysical:∀i,F (nextTip i)=R.w i
  nextLimit:∀i,Tendsto (fun t:ℝ=>zret (R.Vall i,t)) (𝓝[>]0) (𝓝 (nextTip i))
  cap:Fin d→ℝ→ℂ
  capCont:∀i,ContinuousOn (cap i) (Icc 0 1)
  capMap:∀i,MapsTo (cap i) (Icc 0 1) 𝔻
  capStart:∀i,cap i 0=W₀.v i
  capEnd:∀i,cap i 1=nextTip i
  capExact:∀i,∀t∈Ioo (0:ℝ) 1,cap i t=
    zret (actualRayLoopAngle (R.Uall i) (R.Vall i) t,actualRayLoopPotential t/(d:ℝ)^n)
  capPhysical:∀i,∀t∈Ioo (0:ℝ) 1,F (cap i t)=
    physicalStrip hd c (actualRayLoopPotential t/(d:ℝ)^n,actualRayLoopAngle (R.Uall i) (R.Vall i) t)

theorem actual_ranked_band_cap_chain {d n:ℕ}(hd:2≤d){c a:ℂ}
    (hc:c∈multibrotSet d){α β H:ℝ}{W Q U K:Set ℂ}
    (R:RawRankCensus hd c n a α β H Q W)
    (hCyc:∀i,R.w i=R.v (rankSuccessor hd i))
    (hQ:IsCompact Q)(hQG:Q⊆filledJuliaSet d c)(hU:IsOpen U)(hQW:Q⊆U)
    (hK:IsCompact K)(hKQ:K⊆Q)(hKF:MapsTo ((criticalIter d c)^[n]) K K)
    (ha:a∈Q\K)(hNC:∀i:Fin d,R.v i≠a→IsPreconnected (Q\{R.v i}))
    (A:RingCoordinates U Q)(RA:ReflectedOrdinaryEnd A.theta A.P A.h)
    (B:RingCoordinates U K)(hαβ:α < β)(hβ1:β < α+1)
    (hα:α∈landingAngles d hd c a)(hβ:β∈landingAngles d hd c a)
    {V:ℝ×ℝ→ℂ}(hVc:ContinuousOn V (Icc α β×ˢIoo 0 1))
    (hVm:MapsTo V (Icc α β×ˢIoo 0 1) (S A.h))
    (hVP:∀z∈Icc α β×ˢIoo 0 1,A.P (V z)=physicalStrip hd c (z.2,z.1))
    {p P g:ℂ→ℂ}{h:ℝ}(L:ActualLiftedEnd p P h)
    {J F G Z:ℂ→ℂ}(hJd:DifferentiableOn ℂ J (S A.h))(hJm:MapsTo J (S A.h) (S h))
    (hJp:∀z∈S A.h,J (z+1)=J z+1)
    (hJP:∀z∈S A.h,F (L.T' (J z))=A.P z)
    (hFd:DifferentiableOn ℂ F 𝔻)
    (hZd:DifferentiableOn ℂ Z (S A.h))(hZm:MapsTo Z (S A.h) (S B.h))
    (hZP:∀z∈S A.h,B.P (Z z)=A.P z)
    (T:EndTransport B.P P g B.h h){j:ℤ}(hFactor:∀z∈S A.h,J z=T.T (Z z)+j)
    (hRef:Tendsto (fun t:ℝ=>L.T' (J (V (α,t)))) (𝓝[>]0) (𝓝 0))
    {m C:ℝ}(hm:0 < m)(hmh:m≤h){w:ℂ}(hw:w∈S h)
    (hwi:w.im=h/2)(hNear:dd 0 (L.T' w)≤C)
    (W₀:RankedBandLeftCaps R L F G (fun z=>L.T' (J (V z))) m C):
    Nonempty (RankedPhysicalCaps R L F G (fun z=>L.T' (J (V z))) m C W₀):=by
  classical
  let D:ℝ:=(d:ℝ)^n
  let C₀:=Icc α β×ˢIoo (0:ℝ) 1
  let lift₀:=L.T'∘J
  let zret:=fun z:ℝ×ℝ=>lift₀ (V z)
  have hD:0 < D:=by dsimp[D];positivity
  have hD1:1≤D:=one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))
  have hLambdaArgd:DifferentiableOn ℂ lift₀ (S A.h):=L.diff'.comp hJd hJm
  have hLambdaArgm:MapsTo lift₀ (S A.h) 𝔻:=L.maps'.comp hJm
  have hLambdaArgi:InjOn lift₀ (S A.h):=by
    intro z hz v hv he
    have hP:A.P z=A.P v:=(hJP _ hz).symm.trans ((congrArg F he).trans (hJP _ hv))
    obtain ⟨k,hk⟩:=A.fibers z hz v hv hP
    have hJ:J v=J z:=by
      change L.T' (J z)=L.T' (J v) at he
      rw[←L.right _ (hJm hz),he,L.right _ (hJm hv)]
    have he':J v=J z+k:=by rw[hk,actual_nested_lift_period_int hJp z hz k]
    have hk0:(k:ℂ)=0:=by rw[hJ] at he';linear_combination -he'
    have hk':k=0:=by exact_mod_cast hk0
    simpa[hk'] using hk.symm
  have hRetc:ContinuousOn zret C₀:=hLambdaArgd.continuousOn.comp hVc hVm
  have hRetm:MapsTo zret C₀ 𝔻:=hLambdaArgm.comp hVm
  have hRetP:∀z∈C₀,F (zret z)=physicalStrip hd c (z.2,z.1):=fun z hz=>
    (hJP _ (hVm hz)).trans (hVP _ hz)
  have hwQ:∀i:Fin d,R.w i∈Q∧(criticalIter d c)^[n] (R.w i)=a:=fun i=>
    show R.w i∈{z|z∈Q∧(criticalIter d c)^[n] z=a} from R.wFiber ▸ mem_range_self i
  have hwK:∀i:Fin d,R.w i∈U\K:=fun i=>⟨hQW (hwQ i).1,fun hi=>ha.2 ((hwQ i).2 ▸ hKF hi)⟩
  have hUmem:∀i:Fin d,R.Uall i∈Icc α β:=fun i=>⟨(R.bounds i).1,(R.bounds i).2.1.le.trans (R.bounds i).2.2⟩
  have hVmem:∀i:Fin d,R.Vall i∈Icc α β:=fun i=>⟨(R.bounds i).1.trans (R.bounds i).2.1.le,(R.bounds i).2.2⟩
  obtain ⟨k,hk,hLastM,hLastN,hLastL⟩:=actual_common_band_last_peripheral_tip hd hc hU hK hKQ hQW ha A B
    hαβ hβ1 hα hβ hVc hVm hVP hZd hZm hZP L T hFactor hRef hm hmh hw hwi hNear
  let last:=L.T' (L.T 0+k)
  let e:=fun i:Fin d=>if i.val+1 < d then W₀.v (rankSuccessor hd i) else last
  have heM:∀i,e i∈𝔻:=by
    intro i
    dsimp[e]
    split
    · exact W₀.vMem _
    · exact hLastM
  have heLim:∀i:Fin d,Tendsto (fun t:ℝ=>zret (R.Vall i,t)) (𝓝[>]0) (𝓝 (e i)):=by
    intro i
    by_cases hi:i.val+1 < d
    · let s:=rankSuccessor hd i
      have hsne:R.v s≠a:=by
        intro he
        have hEq:R.v s=R.v ⟨0,by omega⟩:=he.trans R.v0.symm
        have hIdx:=congrArg Fin.val (R.vInj hEq)
        change (i.val+1)%d=0 at hIdx
        rw[Nat.mod_eq_of_lt hi] at hIdx
        omega
      have hLand:R.Vall i∈landingAngles d hd c (R.v s):=hCyc i ▸ R.wLand i
      obtain ⟨x,hx,hy⟩:=actual_noncut_common_band_real_mark hd hc hQ hQG A RA hαβ hβ1 one_pos hα hβ ha.1
        (hUmem s) (hVmem i) (R.vLand s) hLand (hCyc i ▸ (hwQ i).1) hsne (hNC _ hsne) hVc hVm hVP
      obtain ⟨z,hz,hzP,hzL⟩:=actual_nested_band_interior_endpoint hd hc hU hK (hwK i) A B
        (hVmem i) (R.wLand i) hVc hVm hVP hZd hZm hZP
      let F₀:=fun z:ℂ=>L.T' (T.T z+j)
      have hF₀:DifferentiableOn ℂ F₀ (S B.h):=L.diff'.comp (T.d.add_const _)
        (fun z hz=>add_mem (T.m hz) j)
      have hF₀L:Tendsto (fun t:ℝ=>zret (R.Vall i,t)) (𝓝[>]0) (𝓝 (F₀ z)):=by
        refine (((hF₀.differentiableAt ((isOpen_S _).mem_nhds hz)).continuousAt.tendsto.comp hzL)).congr' ?_
        filter_upwards[Ioo_mem_nhdsGT one_pos] with t ht
        change F₀ (Z (V (R.Vall i,t)))=zret (R.Vall i,t)
        dsimp[F₀,zret,lift₀];rw[hFactor _ (hVm ⟨hVmem i,ht⟩)]
      have hH (u:ℝ)(hu:u∈Icc α β):MapsTo (fun t:ℝ=>(u,t)) (Ioo 0 1) C₀:=fun _ ht=>⟨hu,ht⟩
      have hVc' (u:ℝ)(hu:u∈Icc α β):ContinuousOn (fun t:ℝ=>V (u,t)) (Ioo 0 1):=
        hVc.comp (continuous_const.prodMk continuous_id).continuousOn (hH u hu)
      have hVm' (u:ℝ)(hu:u∈Icc α β):MapsTo (fun t:ℝ=>V (u,t)) (Ioo 0 1) (S A.h):=hVm.comp (hH u hu)
      have hSame:W₀.v s=F₀ z:=actual_strip_unique_approach_landing A.chart.af.h_pos
        hLambdaArgd hLambdaArgm hLambdaArgi one_pos one_pos (hVc' _ (hUmem s)) (hVc' _ (hVmem i))
        (hVm' _ (hUmem s)) (hVm' _ (hVmem i)) (hx.mono_right nhdsWithin_le_nhds)
        (hy.mono_right nhdsWithin_le_nhds) (W₀.vLim s) hF₀L
      rw[show e i=W₀.v s from by simp[e,hi,s],hSame]
      exact hF₀L
    · have hlast:i=⟨d-1,by omega⟩:=Fin.ext (by change i.val=d-1;have:=i.isLt;omega)
      have hEq:R.Vall i=β:=hlast.symm ▸ R.last
      simpa[e,hi,hEq,last,zret,lift₀,Function.comp_def] using hLastL
  have heP:∀i:Fin d,F (e i)=R.w i:=by
    intro i
    have H:=((hFd.differentiableAt (isOpen_ball.mem_nhds (heM i))).continuousAt.tendsto.comp (heLim i))
    have H':Tendsto (fun t:ℝ=>physicalStrip hd c (t,R.Vall i)) (𝓝[>]0) (𝓝 (R.w i)):=by
      simp only[physicalStrip_eq_angle_ray];exact R.wLand i
    exact tendsto_nhds_unique (H.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun t ht=>hRetP _ ⟨hVmem i,ht⟩)) H'
  let q:=fun i:Fin d=>fun t:ℝ=>(actualRayLoopAngle (R.Uall i) (R.Vall i) t,actualRayLoopPotential t/D)
  let f:=fun i t=>zret (q i t)
  have hqM:∀i:Fin d,MapsTo (q i) (Ioo 0 1) C₀:=by
    intro i t ht
    have hA:=actualRayLoopAngle_mem (R.bounds i).2.1.le t
    have hP:=actualRayLoopPotential_mem ht
    exact ⟨⟨(R.bounds i).1.trans hA.1,hA.2.trans (R.bounds i).2.2⟩,
      div_pos hP.1 hD,(div_lt_one hD).2 (hP.2.trans_le hD1)⟩
  have hqC:∀i:Fin d,Continuous (q i):=by
    intro i;unfold q actualRayLoopAngle actualRayLoopPotential;fun_prop
  have hfC:∀i:Fin d,ContinuousOn (f i) (Ioo 0 1):=fun i=>hRetc.comp (hqC i).continuousOn (hqM i)
  have hfM:∀i:Fin d,MapsTo (f i) (Ioo 0 1) 𝔻:=fun i=>hRetm.comp (hqM i)
  have hf0:∀i:Fin d,Tendsto (f i) (𝓝[>]0) (𝓝 (W₀.v i)):=by
    intro i
    refine ((W₀.vLim i).comp (actual_tendsto_positive_rescale hD)).congr' ?_
    filter_upwards[Ioo_mem_nhdsGT (show (0:ℝ) < 1/3 by norm_num)] with t ht
    obtain ⟨h1,h2⟩:=actualRayLoop_beg (R.Uall i) (R.Vall i) ht.2.le
    simp[f,q,h1,h2,zret,lift₀]
  have hChange:Tendsto (fun s:ℝ=>1-s) (𝓝[<]1) (𝓝[>]0):=by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · have hc : Continuous (fun s:ℝ=>1-s) := by fun_prop
      simpa using (hc.tendsto 1).mono_left
        (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
    · filter_upwards[self_mem_nhdsWithin] with s hs;exact sub_pos.2 hs
  have hf1:∀i:Fin d,Tendsto (f i) (𝓝[<]1) (𝓝 (e i)):=by
    intro i
    refine ((heLim i).comp ((actual_tendsto_positive_rescale hD).comp hChange)).congr' ?_
    filter_upwards[Ioo_mem_nhdsLT (show (2/3:ℝ) < 1 by norm_num)] with t ht
    obtain ⟨h1,h2⟩:=actualRayLoop_end (R.Uall i) (R.Vall i) ht.1.le
    simp[f,q,h1,h2,zret,lift₀]
  let cap:=fun i:Fin d=>TauCeti.extendIoo (0:ℝ) 1 (W₀.v i) (e i) (f i)
  have hcapC:∀i:Fin d,ContinuousOn (cap i) (Icc 0 1):=fun i=>TauCeti.continuousOn_Icc_extendIoo (hfC i) (hf0 i) (hf1 i)
  have hcap0:∀i:Fin d,cap i 0=W₀.v i:=fun _=>TauCeti.extendIoo_apply_of_le_left le_rfl
  have hcap1:∀i:Fin d,cap i 1=e i:=fun _=>TauCeti.extendIoo_apply_of_left_lt_of_right_le one_pos le_rfl
  have hcapR:∀i:Fin d,∀t∈Ioo (0:ℝ) 1,cap i t=f i t:=fun _ _ ht=>TauCeti.extendIoo_apply_of_mem_Ioo ht
  have hcapM:∀i:Fin d,MapsTo (cap i) (Icc 0 1) 𝔻:=by
    intro i t ht
    rcases ht.1.eq_or_lt with h|h
    · rw[←h,hcap0];exact W₀.vMem i
    rcases ht.2.eq_or_lt with h'|h'
    · rw[h',hcap1];exact heM i
    · rw[hcapR _ _ ⟨h,h'⟩];exact hfM i ⟨h,h'⟩
  exact ⟨⟨k,hk,last,rfl,hLastM,hLastN,e,fun _=>rfl,heM,heP,heLim,cap,hcapC,hcapM,hcap0,hcap1,
    hcapR,fun i t ht=>by rw[hcapR _ _ ht];exact hRetP _ (hqM i ht)⟩⟩

end GeneralMultibrot.ActualNormalizedFilledEnd

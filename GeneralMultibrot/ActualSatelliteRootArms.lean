/- Genuine two-sided satellite-root arms in every unicritical degree.
From a named actual periodic ray at the child center the construction
produces both continuous physical families, with exact common root,
actual earlier puncture avoidance and explicit fixed-width endpoint
paths. No assumed ray-boundary motion, closed charts or local access. -/
module
public import GeneralMultibrot.ActualRootPairClosedCharts
public import GeneralMultibrot.ActualRootTailFromAccess
public import GeneralMultibrot.ActualCrossRootWidthTransfer
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped unitInterval
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.SatelliteTwoCoords
open GeneralMultibrot.SatelliteNormalizedHalfPlaneModel GeneralMultibrot.SatelliteNegativeMarkQuantitative
open GeneralMultibrot.SatelliteStageCMarkControls GeneralMultibrot.SatelliteMovingNormalizedReturn
open GeneralMultibrot.SatelliteActualPairPathModels GeneralMultibrot.SatellitePrescribedAttractingModel
open GeneralMultibrot.SatelliteActualSingleReturn GeneralMultibrot.SatelliteActualPairRayFollow
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualMotionQuasisymmetry.RootArmMix
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 4500000

theorem actual_satellite_root_arms {d n k m:ℕ}(hd:2≤d)(hk:2≤k)(hm:0<m)
    {cp cc:ℂ}(hcp:cp∈attractingPeriodLocus d n)(hcc:cc∈attractingPeriodLocus d (n*k))
    (Ap:HyperbolicMultiplierChart d n cp)(Ac:HyperbolicMultiplierChart d (n*k) cc)
    {Fp Fc:ℂ→ℂ}(hFp:ContinuousOn Fp (closedBall 0 1))(hFc:ContinuousOn Fc (closedBall 0 1))
    (hEp:EqOn Fp Ap.ψ (ball 0 1))(hEc:EqOn Fc Ac.ψ (ball 0 1))
    {η b:ℂ}(hη:‖η‖=1)(hAttach:Fp η=Fc 1)
    (hb:ExactPeriodicPoint d (Fc 1) b n)
    (hPrim:IsPrimitiveRoot (cycleMultiplier d (Fc 1) b n) k)
    (hξη:η^(d-1)=cycleMultiplier d (Fc 1) b n)
    (E:ExteriorData d)(hE:∀ c,E.chart c=parameterPhi d hd c)
    {uRay xc:ℂ}(huRay:‖uRay‖=1)(huP:uRay^(d^m)=uRay)(huN:uRay^(d^(n*k))≠uRay)
    (hCenterRay:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) Ac.center uRay) (𝓝[>] (0:ℝ)) (𝓝 xc))
    (hCenterBd:xc∈frontier (fatouComponent d Ac.center 0))
    (hCenterNot:(criticalIter d Ac.center)^[n*k] xc≠xc)
    {h:ℝ}(hh:0<h):
    let Q:=negativeWidth d k
    let c:=pairPath d Fp Fc η
    let ξ:=cycleMultiplier d (Fc 1) b n
    ∃ Φ Ψ:ℝ→ℂ→ℂ,∃ x u:ℝ→ℂ,∃ R:ℝ→ℝ→ℂ,∃ e:ℝ→ℂ,∃ F G:ℝ→I→ℂ,
      (∀ s∈Icc (-Q) (1/3),s≠0→JordanChart (Ψ s)∧EqOn (Ψ s) (Φ s∘toHalfPlane (widthParam s)) (ball 0 1)
        ∧ ‖u s‖=1∧x s=Ψ s (u s)) ∧
      (Conf (Φ (-Q)) (fatouComponent d (c (-Q)) 0)∧Φ (-Q) Complex.I=0∧
        ∀ z∈Hp,(criticalIter d (c (-Q)))^[n] (Φ (-Q) z)=Φ (-Q) (normalizedReturn d ξ (radius Q) z)) ∧
      (Conf (Φ (1/3)) (fatouComponent d (c (1/3)) 0)∧Φ (1/3) Complex.I=0∧
        ∀ z∈Hp,(criticalIter d (c (1/3)))^[n*k] (Φ (1/3) z)=Φ (1/3) (normalizedReturn d 1 (radius (1/3)) z)) ∧
      (∀ s∈Icc (-1:ℝ) 1,x s∈frontier (fatouComponent d (c s) 0)∧R s 0=x s∧∀ t>0,
        R s t=rayPt (fun p=>globalChi d hd p.1 p.2) (c s) uRay (h*t)) ∧
      ContinuousOn (fun p:ℝ × ℝ=>R p.1 p.2) (Icc (-1:ℝ) 1×ˢIcc 0 1) ∧
      ContinuousOn (fun p:ℝ × I=>F p.1 p.2) (Icc 0 Q×ˢuniv) ∧
      ContinuousOn (fun p:ℝ × I=>G p.1 p.2) (Icc 0 (1/3)×ˢuniv) ∧
      F 0=G 0 ∧
      (∀ q∈Icc 0 Q,F q 0=orbitPoint d (c (-q)) 0 (k*n) ∧ F q 1=R (-q) 1 ∧
          ∀ t,F q t∉criticalPrefixSet d (c (-q)) (k*n)) ∧
      (∀ q∈Icc (0:ℝ) (1/3),G q 0=orbitPoint d (c q) 0 (k*n) ∧ G q 1=R q 1 ∧
          ∀ t,G q t∉criticalPrefixSet d (c q) (k*n)) ∧
      exp (thq e (fun q=>u (-q)) Q*Complex.I)=chi Q (u (-Q))∧|thq e (fun q=>u (-q)) Q|≤10 ∧
      exp (thq (fun _=>1) u (1/3)*Complex.I)=chi (1/3) (u (1/3))∧|thq (fun _=>1) u (1/3)|≤10 ∧
      (∀t,F Q t=if (t:ℝ)≤1/2 then Ψ (-Q) (kap Q (log (parentRootW d k ξ Q)) (thq e (fun q=>u (-q)) Q) (2*t)) else R (-Q) (2*t-1)) ∧
      (∀t,G (1/3) t=if (t:ℝ)≤1/2 then Ψ (1/3) (kap (1/3) (log (rootW d (1/3))) (thq (fun _=>1) u (1/3)) (2*t)) else R (1/3) (2*t-1)) :=by
  intro Q c ξ
  obtain ⟨hQ,hQ3,hQS⟩:=negativeWidth_props hd hk
  have hQ1:Q<1:=by linarith
  obtain ⟨Φ,x,R₀,v₀,hc,hxC,hR₀C,hRay,hModel,hΦC,hv₀,hAccess⟩:=
    actual_satellite_pair_follow hd hk hm hcp hcc Ap Ac hFp hFc hEp hEc hη hAttach hb hPrim hξη E hE
      huRay huP huN hCenterRay hCenterBd hCenterNot
  have hx:∀ s∈Icc (-1:ℝ) 1,x s∈frontier (fatouComponent d (c s) 0)∧
      (criticalIter d (c s))^[m] (x s)=x s∧(criticalIter d (c s))^[n*k] (x s)≠x s:=
    fun s hs=>⟨(hRay s hs).1,(hRay s hs).2.1,(hRay s hs).2.2.1⟩
  obtain ⟨Ψ,u,hΨn,hΨp,hChart,hU,hUn,hUp⟩:=actual_pair_closed_charts hd hk hcp hcc Ap Ac hEp hEc hη hξη hPrim hΦC hModel hxC hx
  let R(s t:ℝ):ℂ:=R₀ s (h*t)
  have hRC:ContinuousOn (fun p:ℝ × ℝ=>R p.1 p.2) (Icc (-1:ℝ) 1×ˢIcc 0 1):=
    hR₀C.comp (f:=fun p:ℝ × ℝ=>(p.1,h*p.2)) (by fun_prop) fun p hp=>⟨hp.1,mem_univ _⟩
  have hR:∀ s∈Icc (-1:ℝ) 1,x s∈frontier (fatouComponent d (c s) 0)∧R s 0=x s∧∀ t>0,
      R s t=rayPt (fun p=>globalChi d hd p.1 p.2) (c s) uRay (h*t):=by
    intro s hs
    have H:=hRay s hs
    exact ⟨H.1,(by simpa [R] using H.2.2.2.2.2.1),fun t ht=>H.2.2.2.2.2.2 _ (mul_pos hh ht)⟩
  have hTail:∀ ε>0,∃ δ>0,∃ ϖ ϖ':ℝ→ℝ→ℂ,
      Tail (fun q=>Ψ (-q)) (Φ 0) (fun q=>x (-q)) v₀.re ε δ ϖ ∧
      Tail Ψ (Φ 0) x v₀.re ε δ ϖ' ∧ ϖ 0=ϖ' 0:=by
    intro ε hε
    obtain ⟨δ₀,hδ₀,hδ₀1,ϖ,hϖC,hϖ,hEnd,hImage⟩:=hAccess ε hε
    let δ:=min δ₀ (min Q (1/3))
    have hδ:0<δ:=lt_min hδ₀ (lt_min hQ (by norm_num))
    have hδQ:δ≤Q:=(min_le_right _ _).trans (min_le_left _ _)
    have hδP:δ≤(1/3:ℝ):=(min_le_right _ _).trans (min_le_right _ _)
    have hN(q:ℝ)(hq:q∈Ico 0 δ):-q∈Ioo (-δ₀) δ₀:=⟨by linarith [hq.2,min_le_left δ₀ (min Q (1/3))],by linarith [hq.1]⟩
    have hP(q:ℝ)(hq:q∈Ico 0 δ):q∈Ioo (-δ₀) δ₀:=⟨by linarith [hq.1],hq.2.trans_le (min_le_left _ _)⟩
    have hV:(v₀.re:ℂ)=v₀:=by apply Complex.ext <;> simp [hv₀]
    have hCneg:ContinuousOn (fun p:ℝ × ℝ=>ϖ (-p.1) p.2) (Ico 0 δ×ˢIcc 0 1):=
      hϖC.comp (f:=fun p:ℝ × ℝ=>(-p.1,p.2)) (by fun_prop) fun p hp=>⟨hN _ hp.1,hp.2⟩
    have hCpos:ContinuousOn (fun p:ℝ × ℝ=>ϖ p.1 p.2) (Ico 0 δ×ˢIcc 0 1):=
      hϖC.mono fun p hp=>⟨hP _ hp.1,hp.2⟩
    have hImgN:ContinuousOn (fun p:ℝ × ℝ=>if p.2<1 then Φ (-p.1) (ϖ (-p.1) p.2) else x (-p.1)) (Ico 0 δ×ˢIcc 0 1):=
      hImage.comp (f:=fun p:ℝ × ℝ=>(-p.1,p.2)) (by fun_prop) fun p hp=>⟨hN _ hp.1,hp.2⟩
    have hImgP:ContinuousOn (fun p:ℝ × ℝ=>if p.2<1 then Φ p.1 (ϖ p.1 p.2) else x p.1) (Ico 0 δ×ˢIcc 0 1):=
      hImage.mono fun p hp=>⟨hP _ hp.1,hp.2⟩
    have hBneg(q:ℝ)(hq:q∈Ioc 0 Q):JordanChart (Ψ (-q))∧EqOn (Ψ (-q)) (Φ (-q)∘toHalfPlane (radius q)) (ball 0 1):=by
      have hA:=hChart (-q) ⟨by linarith [hq.2],by linarith [hq.1]⟩ (by linarith [hq.1])
      simpa [widthParam,abs_of_pos hq.1] using hA
    have hBpos(q:ℝ)(hq:q∈Ioc 0 (1/3)):JordanChart (Ψ q)∧EqOn (Ψ q) (Φ q∘toHalfPlane (radius q)) (ball 0 1):=by
      have hA:=hChart q ⟨by linarith [hq.1],hq.2⟩ hq.1.ne'
      simpa [widthParam,abs_of_pos hq.1] using hA
    have hUneg(q:ℝ)(hq:q∈Ioc 0 Q):‖u (-q)‖=1∧x (-q)=Ψ (-q) (u (-q)):=
      hU (-q) ⟨by linarith [hq.2],by linarith [hq.1]⟩ (by linarith [hq.1])
    have hUpos(q:ℝ)(hq:q∈Ioc 0 (1/3)):‖u q‖=1∧x q=Ψ q (u q):=hU q ⟨by linarith [hq.1],hq.2⟩ hq.1.ne'
    have hTN:=actual_tail_from_access hδ hδQ hQ1 (u:=fun q=>u (-q)) hBneg hUneg hCneg
      (fun q hq t ht=>by rw [hV];exact (hϖ (-q) (hN q hq)).1 t ht)
      (fun q hq=>(hϖ (-q) (hN q hq)).2.1)
      (fun q hq=>(hϖ (-q) (hN q hq)).2.2) hImgN
    have hTP:=actual_tail_from_access hδ hδP (by norm_num) (u:=u) hBpos hUpos hCpos
      (fun q hq t ht=>by rw [hV];exact (hϖ q (hP q hq)).1 t ht)
      (fun q hq=>(hϖ q (hP q hq)).2.1)
      (fun q hq=>(hϖ q (hP q hq)).2.2) hImgP
    exact ⟨δ,hδ,(fun q=>ϖ (-q)),ϖ,by simpa only [neg_zero] using hTN,hTP,by simp⟩
  obtain ⟨e,F,G,hF,hG,hSame,hFprop,hGprop,hθn,hθnB,hθp,hθpB,hFE,hGE⟩:=
    actual_root_physical_pair_from_closed_charts hd hk hcp hcc Ap Ac hEp hEc hη hAttach hb hPrim hξη
      huRay hh v₀.re hΦC hModel hΨn hΨp hChart hU (fun s hs=>⟨⟨m,hm,(hUn s hs).1⟩,(hUn s hs).2⟩) hUp hRC hR hTail
  have hsN:-Q∈Ioo (-1:ℝ) 0:=⟨by linarith,by linarith⟩
  have hsP:(1/3:ℝ)∈Ioo (-1:ℝ) 1:=by norm_num
  obtain ⟨hFn,hIn,hMn⟩:=hModel (-Q) ⟨hsN.1,hsN.2.trans (by norm_num)⟩
  have hMn':∀ z∈Hp,(criticalIter d (c (-Q)))^[n] (Φ (-Q) z)=Φ (-Q) (normalizedReturn d ξ (radius Q) z):=by
    have H:=actual_pair_parent_single_return hd (by omega:k>0) hcp Ap hEp hη hξη hPrim hsN hFn hIn hMn
    have hW:widthParam (-Q)=radius Q:=by rw [widthParam,abs_neg,abs_of_pos hQ]
    rw [hW] at H
    exact H
  obtain ⟨hGp,hIp,hMp⟩:=hModel (1/3) hsP
  have hMp':∀ z∈Hp,(criticalIter d (c (1/3)))^[n*k] (Φ (1/3) z)=Φ (1/3) (normalizedReturn d 1 (radius (1/3)) z):=by
    intro z hz
    have H:=moving_pos_actual (d:=d) (k:=k) (ξ:=ξ) (by omega:d>0) (s:=1/3) (by norm_num) (by norm_num) hz
    have hW:widthParam (1/3)=radius (1/3):=by simp [widthParam,abs_of_pos (by norm_num:0<(1/3:ℝ))]
    rw [hW] at H
    exact (hMp z hz).trans (congrArg (Φ (1/3)) H)
  refine ⟨Φ,Ψ,x,u,R,e,F,G,?_,⟨hFn,hIn,hMn'⟩,⟨hGp,hIp,hMp'⟩,?_,?_,hF,hG,hSame,hFprop,hGprop,hθn,hθnB,hθp,hθpB,hFE,hGE⟩
  · intro s hs hs0
    exact ⟨(hChart s hs hs0).1,(hChart s hs hs0).2,(hU s hs hs0).1,(hU s hs hs0).2⟩
  · exact hR
  · exact hRC

end GeneralMultibrot.ActualMotionQuasisymmetry

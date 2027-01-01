/- Fixed-base Tail common-profile ordinary physical marked loop with adjustable cap loss, integrating the
same selected actual center pair, actual round-frame capture and the
logarithmic actual-motion budget. No terminal contour is assumed. -/
module
public import GeneralMultibrot.UnboundedAllPriorSmallCapture
public import GeneralMultibrot.UnboundedActualSmallPriorFrameCapture
public import GeneralMultibrot.UnboundedActualLargePriorFrameCapture
public import GeneralMultibrot.UnboundedActualOrdinaryMixedMargin
public import GeneralMultibrot.ActualContainOddFrameLoop
public import GeneralMultibrot.ActualContainPreparedCenter
public import GeneralMultibrot.ActualContainBasicLogLoop
public import GeneralMultibrot.ActualContainCommonOrdinaryFrameLoop
public import GeneralMultibrot.ActualContainTailCaptureSeed
public import GeneralMultibrot.UnboundedActualAdjustableCapLoss
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal
open GeneralMultibrot.UnboundedActualSmallPriorFrameCapture GeneralMultibrot.UnboundedActualLargePriorFrameCapture
open GeneralMultibrot.UnboundedActualOrdinaryMixedMargin GeneralMultibrot.UnboundedActualCaptureBasic
open GeneralMultibrot.UnboundedActualCapturedTails GeneralMultibrot.UnboundedActualMotionBoundaryProfile
open GeneralMultibrot.ActualContainRadialSteps GeneralMultibrot.ActualContainCenterCaptureSeed
open GeneralMultibrot.ActualContainChainEnclosure GeneralMultibrot.ActualMotionQuasisymmetry
open GeneralMultibrot.UnboundedActualCenterCuspFamily
open GeneralMultibrot.UnboundedActualDelayChain GeneralMultibrot.UnboundedActualTailDelay
open GeneralMultibrot.ActualContainTailCaptureSeed
open GeneralMultibrot.CanonicalWinding
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.UnboundedActualCenterCurveLabel
open GeneralMultibrot.UnboundedPLYExterior GeneralMultibrot.UnboundedPLYActualValuePhase
open GeneralMultibrot.UnboundedPLYLoopMetric GeneralMultibrot.UnboundedPLYEnclosingLoop GeneralMultibrot.UnboundedPLYActualAnnulus
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualMovingDepthFamily
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.UnboundedAllPriorSmallCapture
namespace GeneralMultibrot.ActualContain
set_option maxHeartbeats 3200000
variable [Deg:CuspDegree]

/-- One actual NF profile, chosen before the denominator split. All
ordinary cap points with polynomial designated-root separation use
the same physical center pair and give a strict mixed-return clamp
margin. No parameter-plane diameter assertion is assumed here. -/
theorem actual_uniform_all_prior_tail_ordinary_frame_loop
    {D₀ t₀ aTarget:ℝ}(hD₀:0<D₀)(ht₀:0<t₀)(haTarget:0<aTarget)
    {p₀:ℕ}{c₀:ℂ}(hc₀:IsCenter Deg.d c₀ p₀)
    (E₀:ExteriorData Deg.d)(hE:∀c,E₀.chart c=parameterPhi Deg.d Deg.hd c):
    ∃ C Lmin b:ℝ,∃Q₀:ℕ,1≤C∧1≤Lmin∧0<b∧b≤1∧
    (∀{Q n:ℕ}{c:ℂ},p₀ < n → Tail Deg.d Q p₀ c₀ n c → Nonempty (ActualNFProfile C Q n c))∧
    ∀{Q n:ℕ}{c:ℂ}(hQ:Q₀≤Q)(hQ2:2≤Q)(hL:Lmin≤Real.log (10*(Q:ℝ)))(hTailBase:Tail Deg.d Q p₀ c₀ n c)(hNon:p₀<n)
    (P:ActualNFProfile C Q n c)
    {cPar:ℂ}(hcPar:cPar∈attractingPeriodLocus Deg.d P.F.nm)
    (AP:HyperbolicMultiplierChart Deg.d P.F.nm cPar)(AC:HyperbolicMultiplierChart Deg.d (P.F.nm*P.F.k) c)
    (FP FC:ℂ → ℂ),ContinuousOn FP (closedBall (0:ℂ) 1) → EqOn FP AP.ψ (ball 0 1) →
    ContinuousOn FC (closedBall (0:ℂ) 1) → EqOn FC AC.ψ (ball 0 1) → InjOn FC (closedBall 0 1) →
    (FC 1∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c)) → AC.ψ 0=c →
    ∀ζ z₀:ℂ,‖ζ‖=1 → IsPrimitiveRoot (ζ^(Deg.d-1)) P.F.k → FC 1=FP ζ →
    ExactPeriodicPoint Deg.d (FC 1) z₀ P.F.nm → cycleMultiplier Deg.d (FC 1) z₀ P.F.nm=ζ^(Deg.d-1) →
    ∀η:ℂ,‖η‖=1 → ∀δ:ℝ,0<δ → δ≤1 → Real.log (1/δ)≤b*Real.log (10*(Q:ℝ)) → δ≤‖η-1‖ →
    ∃ε ell:ℝ,0<ε∧ε≤1/2∧(Q:ℝ)^(-aTarget/2)≤ε/16∧0≤ell∧
      (∀m γ:ℝ,1≤m → 0≤γ → γ≤1/100 → m≤(Q:ℝ)^γ →
        ell≤(Q:ℝ)^(1/10:ℝ)∧m*(1+ell)≤(Q:ℝ)^(1/10:ℝ)∧
        D₀*m*(1+ell)/(Q:ℝ)<ε/16∧D₀*m*(1+ell)/(Q:ℝ)<t₀∧
        D₀*m*(1+ell)/(Q:ℝ)≤D₀*(Q:ℝ)^(-9/10:ℝ))∧
      ∃Ψ B:ℂ → ℂ,AnalyticOnNhd ℂ Ψ (ball (0:ℂ) 1∪ball η ε)∧EqOn Ψ AC.ψ (ball 0 1)∧Ψ 0=c∧
      AnalyticOnNhd ℂ B (ball (0:ℂ) 1∪ball η ε)∧B 0=P.G.H 1 1∧
      (∀μ∈ball (0:ℂ) 1∪ball η ε,ExactPeriodicPoint Deg.d (Ψ μ) (B μ) P.F.nm)∧
      ∀w:ℂ,‖w-η‖≤ε/16 → Ψ w∈multibrotSet Deg.d →
      ∀L:LittleReturn Deg.d (Ψ w) (P.F.nm*P.F.k),
      L.U=connectedComponentIn (((criticalIter Deg.d (Ψ w))^[P.F.nm*P.F.k])⁻¹' L.V) 0 →
      IsPreconnected L.V → Bornology.IsBounded L.V → IsPreconnected L.Vᶜ →
      (∀z∈L.U,∀i:ℕ,0 < i → i < P.F.nm*P.F.k → (criticalIter Deg.d (Ψ w))^[i] z≠0) →
      (0:ℂ)∈littleFill L → B w∈criticalIter Deg.d (Ψ w) '' littleFill L →
      1<‖deriv ((criticalIter Deg.d (Ψ w))^[P.F.nm*P.F.k]) (B w)‖ →
      let K:=criticalIter Deg.d (Ψ w) '' littleFill L
      ∃φ Θ:ℂ → ℂ,Ext K φ Θ∧∃β:ℝ → ℂ,PwSmooth β∧
        MarkedLoop (K∪otherCriticalValues Deg.d (Ψ w) (P.F.nm*P.F.k))ᶜ φ β∧
        len (K∪otherCriticalValues Deg.d (Ψ w) (P.F.nm*P.F.k))ᶜ β≤ENNReal.ofReal ell:=by
  obtain ⟨C,B₀,S,Lmin,C₁₇,hC,hB₀,hS,hLmin,hC17,hExist,hCenter⟩:=actual_tail_cap_and_ray_seed hc₀ E₀ hE
  obtain ⟨Ts,Qs,hTs,hSmall⟩:=actual_uniform_all_prior_small_frame_capture hC (show 0≤C₁₇ by linarith) E₀ hE
  obtain ⟨A,hA,hLoop⟩:=actual_ordinary_log_loop_from_basic_capture hS (show 0≤B₀ by linarith)
  let As:=A*(1+Ts)
  have hAs:0≤As:=by unfold As;positivity
  let ηs:=1/(200*(As+0+Ts+1))
  obtain ⟨Qms,hηs,hMs⟩:=actual_mixed_ordinary_margin (A:=As) (B:=0) (T:=Ts) hAs (by norm_num) (by linarith) hD₀ ht₀
  have hηs0:0<ηs:=hηs
  have hTs0:0<Ts:=by linarith
  let θ:=min (ηs/4) (aTarget/(16*Ts))
  have hθ:0<θ:=by unfold θ;positivity
  have hθs:θ≤ηs/4:=min_le_left _ _
  have hθcap:θ≤aTarget/(16*Ts):=min_le_right _ _
  obtain ⟨bl,Tl,Ql,hbl,hbl1,hTl,hLarge⟩:=actual_uniform_large_prior_frame_capture hC (show 0≤C₁₇ by linarith) hθ E₀ hE
  let Al:=A*(1+Tl)
  have hAl:0≤Al:=by unfold Al;positivity
  let ηl:=1/(200*(Al+0+Tl+1))
  obtain ⟨Qml,hηl,hMl⟩:=actual_mixed_ordinary_margin (A:=Al) (B:=0) (T:=Tl) hAl (by norm_num) (by linarith) hD₀ ht₀
  have hηl0:0<ηl:=hηl
  have hTl0:0<Tl:=by linarith
  let b:=min (min bl (min (ηs/4) ηl)) (min (aTarget/(16*Ts)) (aTarget/(8*Tl)))
  have hb:0<b:=by unfold b;positivity
  have hbbl:b≤bl:=(min_le_left _ _).trans (min_le_left _ _)
  have hb1:b≤1:=hbbl.trans hbl1
  have hbs:b≤ηs/4:=(min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hblim:b≤ηl:=(min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hbCapS:b≤aTarget/(16*Ts):=(min_le_right _ _).trans (min_le_left _ _)
  have hbCapL:b≤aTarget/(8*Tl):=(min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨QcapS,hCapS⟩:=actual_cap_loss_from_log_budget hTs0 haTarget
  obtain ⟨QcapL,hCapL⟩:=actual_cap_loss_from_log_budget hTl0 haTarget
  let Qbase:=max Qs (max Ql (max Qms Qml))
  let Q₀:=max Qbase (max QcapS QcapL)
  refine ⟨C,Lmin,b,Q₀,hC,hLmin,hb,hb1,hExist,?_⟩
  intro Q n c hQ hQ2 hL hTailBase hNon P cPar hcPar AP AC FP FC hFP hEqP hFC hEq hInj hRoot hCenterAC ζ z₀ hζ hPrim hAttach hz hMult η hη δ hδ hδ1 hδLog hηδ
  obtain ⟨H,hSeed⟩:=hCenter hQ2 hL hTailBase hNon P
  obtain ⟨a,b',hab,hb1',haLand,hbLand,haP,hbP,hGap,hBase,hRest⟩:=actual_prepare_center_enclosure P H
  obtain ⟨V,hV⟩:=hSeed a b' hab hb1' haLand hbLand haP hbP hGap hBase
  have hPer:∀σ:Bool,(phaseAngle (pairAngle a b' σ))^(Deg.d^P.F.n)=phaseAngle (pairAngle a b' σ):=by
    intro σ
    cases σ
    · simpa only [pairAngle] using haP
    · simpa only [pairAngle] using hbP
  let L:=Real.log (10*(Q:ℝ))
  have hL0:0≤L:=by linarith only [hLmin,hL]
  have hQbase:Qbase≤Q:=(le_max_left _ _).trans hQ
  have hQcapS:QcapS≤Q:=(le_max_left _ _).trans ((le_max_right _ _).trans hQ)
  have hQcapL:QcapL≤Q:=(le_max_right _ _).trans ((le_max_right _ _).trans hQ)
  have hQs:Qs≤Q:=(le_max_left _ _).trans hQbase
  have hQl:Ql≤Q:=((le_max_left _ _).trans (le_max_right _ _)).trans hQbase
  have hQms:Qms≤Q:=((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hQbase
  have hQml:Qml≤Q:=((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hQbase
  have hδn:0≤Real.log (1/δ):=Real.log_nonneg ((le_div_iff₀ hδ).2 (by simpa using hδ1))
  have hklog:0≤Real.log (P.F.k:ℝ):=Real.log_nonneg (by exact_mod_cast (show 1≤P.F.k by have:=P.F.two_le;omega))
  let cost:ℝ→ℝ:=fun ε=>Real.exp (A*(Real.sqrt L+Real.log (16/ε)))
  have hCaps:∃ε:ℝ,∃N j:ℕ,0<ε∧ε≤1/2∧(Q:ℝ)^(-aTarget/2)≤ε/16∧2≤N∧j≤N∧⌈4*L^2⌉₊+1≤N∧
      ∃Ψ Z B:ℂ→ℂ,EqOn Ψ AC.ψ (ball 0 1)∧Ψ 0=c∧B 0=P.G.H 1 1∧
      ∃F:Basic Deg.d P.F.nm P.F.k N (ball (0:ℂ) 1∪ball η ε) Ψ Z B,
      ∃U:ℂ→Set ℂ,∃g:ℂ→ℂ→ℂ,
      (∀m:ℕ,P.F.nm*P.F.k≤m → m≤N*(P.F.nm*P.F.k) →
        TailInput Deg.d (P.F.nm*P.F.k) N m j (last η ε '' ball (0:ℂ) 1) Ψ B
          (fun σ τ μ=>F.Y (pairAngle a b') σ τ μ) U g)∧
      ∀m γ:ℝ,1≤m → 0≤γ → γ≤1/100 → m≤(Q:ℝ)^γ →
        cost ε≤(Q:ℝ)^(1/10:ℝ)∧m*(1+cost ε)≤(Q:ℝ)^(1/10:ℝ)∧
        D₀*m*(1+cost ε)/(Q:ℝ)<ε/16∧D₀*m*(1+cost ε)/(Q:ℝ)<t₀∧
        D₀*m*(1+cost ε)/(Q:ℝ)≤D₀*(Q:ℝ)^(-9/10:ℝ):=by
    by_cases hLargeK:θ*L≤Real.log (P.F.k:ℝ)
    · have hδbl:Real.log (1/δ)≤bl*L:=hδLog.trans (mul_le_mul_of_nonneg_right hbbl hL0)
      obtain ⟨ε,N,j,hε,hε1,hN,hj,hεlog,hNbound,hlN,Ψ,Z,B,hΨEq,hΨ0,hB0,F,U,g,hTail⟩:=
        hLarge hQl P hLargeK hcPar AP AC FP FC hFP hEqP hFC hEq hInj hRoot hCenterAC ζ z₀ hζ hPrim hAttach hz hMult η hη δ hδ hδ1 hδbl hηδ a b' hPer V hV
      have huCap:Real.log (1/δ)≤aTarget*L/(8*Tl):=by
        calc
          _≤(aTarget/(8*Tl))*L:=hδLog.trans (mul_le_mul_of_nonneg_right hbCapL hL0)
          _=_:=by ring
      have hCapMin:=hCapL Q hQcapL hQ2 ε (Real.log (1/δ)) hε hδn huCap hεlog
      refine ⟨ε,N,j,hε,hε1,hCapMin,hN,hj,hlN,Ψ,Z,B,hΨEq,hΨ0,hB0,F,U,g,hTail,?_⟩
      let R:=Real.sqrt L+Real.log (1/δ)
      have hR:0≤R:=by unfold R;positivity
      have hRbig:R≤Real.sqrt L+ηl*L:=by
        unfold R
        linarith only [hδLog,mul_le_mul_of_nonneg_right hblim hL0]
      have hCost:cost ε≤Real.exp (Al*R):=by
        unfold cost Al R
        apply Real.exp_le_exp.2
        nlinarith only [mul_le_mul_of_nonneg_left hεlog hA.le,mul_nonneg hA.le hδn]
      intro m γ hm hγ hγ1 hmP
      have hmE:=power_return_to_exp (Q:=Q) (B:=0) (R:=R) (γ:=γ) (by omega) (by norm_num) hR hγ hmP
      exact hMl Q hQml R ε (cost ε) m γ hR hRbig hε (Real.exp_pos _).le hm hγ hγ1 hεlog hCost hmE
    · have hkSmall:Real.log (P.F.k:ℝ)≤θ*L:=le_of_lt (lt_of_not_ge hLargeK)
      obtain ⟨ε,N,j,hε,hε1,hN,hj,hεlog,hNbound,hlN,Ψ,Z,B,hΨEq,hΨ0,hB0,F,U,g,hTail⟩:=
        hSmall hQs P hcPar AP AC FP FC hFP hEqP hFC hEq hInj hRoot hCenterAC ζ z₀ hζ hPrim hAttach hz hMult η hη δ hδ hδ1 hηδ a b' hPer V hV
      have huCap:Real.log (P.F.k:ℝ)+Real.log (1/δ)≤aTarget*L/(8*Ts):=by
        calc
          _≤(aTarget/(16*Ts))*L+(aTarget/(16*Ts))*L:=add_le_add
            (hkSmall.trans (mul_le_mul_of_nonneg_right hθcap hL0))
            (hδLog.trans (mul_le_mul_of_nonneg_right hbCapS hL0))
          _=_:=by field_simp [hTs0.ne'] <;> ring
      have hCapMin:=hCapS Q hQcapS hQ2 ε (Real.log (P.F.k:ℝ)+Real.log (1/δ)) hε
        (add_nonneg hklog hδn) huCap (by simpa only [add_assoc] using hεlog)
      refine ⟨ε,N,j,hε,hε1,hCapMin,hN,hj,hlN,Ψ,Z,B,hΨEq,hΨ0,hB0,F,U,g,hTail,?_⟩
      let R:=Real.sqrt L+Real.log (P.F.k:ℝ)+Real.log (1/δ)
      have hR:0≤R:=by unfold R;positivity
      have hRbig:R≤Real.sqrt L+ηs*L:=by
        unfold R
        have hkBound:=hkSmall.trans (mul_le_mul_of_nonneg_right hθs hL0)
        nlinarith only [hkBound,hδLog,mul_le_mul_of_nonneg_right hbs hL0,mul_nonneg hηs0.le hL0]
      have hCost:cost ε≤Real.exp (As*R):=by
        unfold cost As R
        apply Real.exp_le_exp.2
        nlinarith only [mul_le_mul_of_nonneg_left hεlog hA.le,mul_nonneg hA.le hδn,mul_nonneg hA.le hklog]
      intro m γ hm hγ hγ1 hmP
      have hmE:=power_return_to_exp (Q:=Q) (B:=0) (R:=R) (γ:=γ) (by omega) (by norm_num) hR hγ hmP
      exact hMs Q hQms R ε (cost ε) m γ hR hRbig hε (Real.exp_pos _).le hm hγ hγ1 hεlog hCost hmE
  obtain ⟨ε,N,j,hε,hε1,hCapMin,hN,hj,hlN,Ψ,Z,B,hΨEq,hΨ0,hB0,F,U,g,hTail,hMargin⟩:=hCaps
  have hn:P.F.n=P.F.nm*P.F.k:=Nat.mul_comm _ _
  have hnC:IsCenter Deg.d c (P.F.nm*P.F.k):=hn ▸ P.hc
  have hCenter':AC.center=c:=AC.ψ_zero.symm.trans hCenterAC
  refine ⟨ε,cost ε,hε,hε1,hCapMin,(Real.exp_pos _).le,hMargin,Ψ,B,F.ΨA,hΨEq,hΨ0,F.BA,hB0,F.BP,?_⟩
  intro w hw hwM LL hU hVc hVb hVf hSkip h0 hα hRep
  dsimp only
  obtain ⟨t,ht,he⟩:=actual_last_covers_small_disk hη hε hw
  subst w
  let X:=Real.log (10*(Q:ℝ))
  let l:=⌈4*X^2⌉₊
  let U₀:=connectedComponentIn (((criticalIter Deg.d c)^[l*P.F.n])⁻¹'
      sectorBelow Deg.hd c a b' 1 (P.G.H 1 1)) (orbitPoint Deg.d c 0 1)
  let D:Fin P.F.n → Set ℂ:=fun i=>closedBall (orbitPoint Deg.d c 0 i.val)
      (spacing (centerMarks Deg.d c) (orbitPoint Deg.d c 0 i.val)/(16*S))
  let Aex:=⋃i:{i:Fin P.F.n//i.val≠1},D i.1
  obtain ⟨hUo,hUb,hUc,hCurve,hβP,hD1,hD,hY,γ,hγ,hγS,hγLen⟩:=hRest
  obtain ⟨J,T',Ccurve⟩:=hCurve
  have hCurve':CenterCurve Deg.hd c (l*(P.F.nm*P.F.k)) a b' (B 0) U₀ J T':=by rw [hB0,←hn];exact Ccurve
  have hD':∀i:Fin (P.F.nm*P.F.k),i.val≠1 → closedBall (orbitPoint Deg.d c 0 i.val)
      (spacing (centerMarks Deg.d c) (orbitPoint Deg.d c 0 i.val)/(16*S))⊆Aex:=by
    intro i hi
    exact hD (Fin.cast hn.symm i) hi
  have hTC:=hTail ((l+1)*(P.F.nm*P.F.k)) (Nat.le_mul_of_pos_left _ (by omega)) (Nat.mul_le_mul_right _ hlN)
  have hPer':∀σ:Bool,(phaseAngle (pairAngle a b' σ))^(Deg.d^(P.F.nm*P.F.k))=phaseAngle (pairAngle a b' σ):=by rw [←hn];exact hPer
  have hx:1≤X:=hLmin.trans hL
  obtain ⟨φ,Θ,hExt,β,hβ,hMark,hLen⟩:=hLoop hx hε (hε1.trans (by norm_num)) hη ht hnC AC hCenter' F hΨEq hlN hab hb1' hPer' hwM
    hUo hUb hUc hCurve' hD1 hD' hY hγ hγS hγLen hTC LL hU hVc hVb hVf hSkip h0 hα hRep
  exact ⟨φ,Θ,hExt,β,hβ,hMark,hLen⟩

end GeneralMultibrot.ActualContain

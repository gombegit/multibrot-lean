/- Uniform exact consecutive-odd physical marked loop, integrating the
same selected actual center pair, actual odd-frame capture and the
logarithmic actual-motion budget. No terminal contour is assumed. -/
module
public import GeneralMultibrot.UnboundedActualOddFrameCapture
public import GeneralMultibrot.ActualContainPreparedCenter
public import GeneralMultibrot.ActualContainBasicLogLoop
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal
open GeneralMultibrot.UnboundedActualOddFrameCapture GeneralMultibrot.UnboundedActualCaptureBasic
open GeneralMultibrot.UnboundedActualCapturedTails GeneralMultibrot.UnboundedActualMotionBoundaryProfile
open GeneralMultibrot.ActualContainRadialSteps GeneralMultibrot.ActualContainCenterCaptureSeed
open GeneralMultibrot.ActualContainChainEnclosure GeneralMultibrot.ActualMotionQuasisymmetry
open GeneralMultibrot.UnboundedActualCenterCuspFamily
open GeneralMultibrot.UnboundedActualDelayChain
open GeneralMultibrot.CanonicalWinding
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.UnboundedActualCenterCurveLabel
open GeneralMultibrot.UnboundedPLYExterior GeneralMultibrot.UnboundedPLYActualValuePhase
open GeneralMultibrot.UnboundedPLYLoopMetric GeneralMultibrot.UnboundedPLYEnclosingLoop GeneralMultibrot.UnboundedPLYActualAnnulus
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualMovingDepthFamily
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualRayStripPullback
namespace GeneralMultibrot.ActualContain
set_option maxHeartbeats 3200000
variable [Deg:CuspDegree]

/-- The actual final disk around η includes all coordinates within ε/16
when read through the actual affine map at time |t|≤1/2. -/
lemma actual_last_covers_small_disk {η:ℂ}(hη:‖η‖=1){ε:ℝ}(hε:0<ε){w:ℂ}(hw:‖w-η‖≤ε/16):
    ∃t:ℂ,‖t‖≤1/2∧last η ε t=w:=by
  let t:ℂ:=(w-last η ε 0)/((ε/4:ℝ):ℂ)
  have hε' : 0<ε/4:=by positivity
  have hne:((ε/4:ℝ):ℂ)≠0:=by exact_mod_cast hε'.ne'
  have hdiff:w-last η ε 0=(w-η)+((ε/16:ℝ):ℂ)*η:=by unfold last;push_cast;ring
  have hnorm:‖w-last η ε 0‖≤ε/8:=by
    rw [hdiff];calc _≤‖w-η‖+‖((ε/16:ℝ):ℂ)*η‖:=norm_add_le _ _
                    _≤ε/8:=by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),hη,mul_one];linarith
  refine ⟨t,?_,?_⟩
  · dsimp [t];rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hε'.le,div_le_iff₀ hε'];linarith
  · calc last η ε t=last η ε 0+((ε/4:ℝ):ℂ)*t:=by unfold last;ring
         _=w:=by dsimp only [t];rw [mul_div_cancel₀ _ hne];ring

/-- Uniform actual loop on all sufficiently large consecutive odd
record cap points with the actual true return and repelling old mark.
Every length and radius loss is explicit subexponential in log(10Q). -/
theorem actual_uniform_odd_frame_loop {δ:ℝ}(hδ:0<δ)(hδ1:δ≤1)
    (E₀:ExteriorData Deg.d)(hE:∀c,E₀.chart c=parameterPhi Deg.d Deg.hd c):
    ∃ C Lmin T A₀:ℝ,∃Q₀:ℕ,1≤C∧1≤Lmin∧1≤T∧0<A₀∧
    (∀{Q n:ℕ}{c:ℂ},1 < n → Chain Deg.d Q n c → Nonempty (ActualNFProfile C Q n c))∧
    ∀{Q n:ℕ}{c:ℂ}(hQ:Q₀≤Q)(hQ2:2≤Q)(hL:Lmin≤Real.log (10*(Q:ℝ)))(hChain:Chain Deg.d Q n c)
    (P:ActualNFProfile C Q n c)(hk:P.F.k=Q-2)
    {cPar:ℂ}(hcPar:cPar∈attractingPeriodLocus Deg.d P.F.nm)
    (AP:HyperbolicMultiplierChart Deg.d P.F.nm cPar)(AC:HyperbolicMultiplierChart Deg.d (P.F.nm*P.F.k) c)
    (FP FC:ℂ → ℂ),ContinuousOn FP (closedBall (0:ℂ) 1) → EqOn FP AP.ψ (ball 0 1) →
    ContinuousOn FC (closedBall (0:ℂ) 1) → EqOn FC AC.ψ (ball 0 1) → InjOn FC (closedBall 0 1) →
    (FC 1∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c)) → AC.ψ 0=c →
    ∀ζ z₀:ℂ,‖ζ‖=1 → IsPrimitiveRoot (ζ^(Deg.d-1)) P.F.k → FC 1=FP ζ →
    ExactPeriodicPoint Deg.d (FC 1) z₀ P.F.nm → cycleMultiplier Deg.d (FC 1) z₀ P.F.nm=ζ^(Deg.d-1) →
    ∀η:ℂ,‖η‖=1 → δ≤‖η-1‖ →
    ∃ε:ℝ,0<ε∧ε≤1/2∧Real.log (16/ε)≤T*Real.sqrt (Real.log (10*(Q:ℝ)))∧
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
        len (K∪otherCriticalValues Deg.d (Ψ w) (P.F.nm*P.F.k))ᶜ β≤ENNReal.ofReal (Real.exp (A₀*Real.sqrt (Real.log (10*(Q:ℝ))))):=by
  obtain ⟨C,B₀,S,Lmin,C₁₇,hC,hB₀,hS,hLmin,hC17,hExist,hCenter⟩:=actual_chain_cap_and_ray_seed E₀ hE
  obtain ⟨T,Q₀,hT,hCap⟩:=actual_uniform_odd_frame_capture hC (show 0≤C₁₇ by linarith) hδ hδ1 E₀ hE
  obtain ⟨A,hA,hLoop⟩:=actual_ordinary_log_loop_from_basic_capture hS (show 0≤B₀ by linarith)
  let A₀:=A*(1+T)
  refine ⟨C,Lmin,T,A₀,Q₀,hC,hLmin,hT,by dsimp [A₀];positivity,hExist,?_⟩
  intro Q n c hQ hQ2 hL hChain P hk cPar hcPar AP AC FP FC hFP hEqP hFC hEq hInj hRoot hCenterAC ζ z₀ hζ hPrim hAttach hz hMult η hη hηδ
  obtain ⟨H,hSeed⟩:=hCenter hQ2 hL hChain P
  obtain ⟨a,b,hab,hb1,haLand,hbLand,haP,hbP,hGap,hBase,hRest⟩:=actual_prepare_center_enclosure P H
  obtain ⟨V,hV⟩:=hSeed a b hab hb1 haLand hbLand haP hbP hGap hBase
  have hPer:∀σ:Bool,(phaseAngle (pairAngle a b σ))^(Deg.d^P.F.n)=phaseAngle (pairAngle a b σ):=by
    intro σ
    cases σ
    · simpa only [pairAngle] using haP
    · simpa only [pairAngle] using hbP
  obtain ⟨ε,N,j,hε,hε1,hN,hj,hεlog,hNbound,hlN,Ψ,Z,B,hΨEq,hΨ0,hB0,F,U,g,hTail⟩:=
    hCap hQ P hk hcPar AP AC FP FC hFP hEqP hFC hEq hInj hRoot hCenterAC ζ z₀ hζ hPrim hAttach hz hMult η hη hηδ a b hPer V hV
  have hn:P.F.n=P.F.nm*P.F.k:=Nat.mul_comm _ _
  have hnC:IsCenter Deg.d c (P.F.nm*P.F.k):=hn ▸ P.hc
  have hCenter':AC.center=c:=AC.ψ_zero.symm.trans hCenterAC
  refine ⟨ε,hε,hε1,hεlog,Ψ,B,F.ΨA,hΨEq,hΨ0,F.BA,hB0,F.BP,?_⟩
  intro w hw hwM L hU hVc hVb hVf hSkip h0 hα hRep
  dsimp only
  obtain ⟨t,ht,he⟩:=actual_last_covers_small_disk hη hε hw
  subst w
  let X:=Real.log (10*(Q:ℝ))
  let l:=⌈4*X^2⌉₊
  let U₀:=connectedComponentIn (((criticalIter Deg.d c)^[l*P.F.n])⁻¹'
      sectorBelow Deg.hd c a b 1 (P.G.H 1 1)) (orbitPoint Deg.d c 0 1)
  let D:Fin P.F.n → Set ℂ:=fun i=>closedBall (orbitPoint Deg.d c 0 i.val)
      (spacing (centerMarks Deg.d c) (orbitPoint Deg.d c 0 i.val)/(16*S))
  let Aex:=⋃i:{i:Fin P.F.n//i.val≠1},D i.1
  obtain ⟨hUo,hUb,hUc,hCurve,hβP,hD1,hD,hY,γ,hγ,hγS,hγLen⟩:=hRest
  obtain ⟨J,T',Ccurve⟩:=hCurve
  have hCurve':CenterCurve Deg.hd c (l*(P.F.nm*P.F.k)) a b (B 0) U₀ J T':=by rw [hB0,←hn];exact Ccurve
  have hD':∀i:Fin (P.F.nm*P.F.k),i.val≠1 → closedBall (orbitPoint Deg.d c 0 i.val)
      (spacing (centerMarks Deg.d c) (orbitPoint Deg.d c 0 i.val)/(16*S))⊆Aex:=by
    intro i hi
    exact hD (Fin.cast hn.symm i) hi
  have hTC:=hTail ((l+1)*(P.F.nm*P.F.k)) (Nat.le_mul_of_pos_left _ (by omega)) (Nat.mul_le_mul_right _ hlN)
  have hPer':∀σ:Bool,(phaseAngle (pairAngle a b σ))^(Deg.d^(P.F.nm*P.F.k))=phaseAngle (pairAngle a b σ):=by rw [←hn];exact hPer
  have hx:1≤X:=hLmin.trans hL
  obtain ⟨φ,Θ,hExt,β,hβ,hMark,hLen⟩:=hLoop hx hε (hε1.trans (by norm_num)) hη ht hnC AC hCenter' F hΨEq hlN hab hb1 hPer' hwM
    hUo hUb hUc hCurve' hD1 hD' hY hγ hγS hγLen hTC L hU hVc hVb hVf hSkip h0 hα hRep
  have heCost:A*(Real.sqrt X+Real.log (16/ε))≤A₀*Real.sqrt X:=by dsimp [A₀];nlinarith [mul_le_mul_of_nonneg_left hεlog hA.le]
  exact ⟨φ,Θ,hExt,β,hβ,hMark,hLen.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 heCost))⟩

end GeneralMultibrot.ActualContain

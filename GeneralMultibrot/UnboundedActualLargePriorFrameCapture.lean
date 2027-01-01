/- General large-prior capture theorem: the uniform actual chart,
same physical center ray pair, genuine fast moving scale and literal
large capture are combined with a uniform explicit designated-root separation budget.
All data remain in the original physical parameter sheet. -/
module
public import GeneralMultibrot.UnboundedActualCaptureChart
public import GeneralMultibrot.UnboundedActualFrameLargeCapture
public import GeneralMultibrot.UnboundedActualLargePriorSchedule
public import GeneralMultibrot.ActualContainTailFromBasic
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedActualCaptureChart GeneralMultibrot.UnboundedActualCaptureCenterMark
open GeneralMultibrot.UnboundedActualFrameLargeCapture GeneralMultibrot.UnboundedActualLargePriorSchedule
open GeneralMultibrot.UnboundedActualCaptureBasic GeneralMultibrot.UnboundedActualCapturedTails
open GeneralMultibrot.UnboundedActualCaptureRadialChain GeneralMultibrot.ActualContainRadialSteps
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualMotionQuasisymmetry GeneralMultibrot.ActualContainCenterCaptureSeed
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.UnboundedCenterIntegerIndex
open GeneralMultibrot.UnboundedActualCenterNetLift
open GeneralMultibrot.UnboundedActualMotionBoundaryProfile GeneralMultibrot.UnboundedMovingScaleChain
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalRayOrder
namespace GeneralMultibrot.UnboundedActualLargePriorFrameCapture
set_option maxHeartbeats 2600000
variable [Deg:CuspDegree]

/-- Uniform actual arbitrary-depth captured tails over the final
attachment disk whenever the previous denominator has fixed positive logarithmic ratio.
Separation δ can be polynomially small, with explicit exponent b.
The cap cost is controlled by sqrt(log Q)+log(1/δ). -/
theorem actual_uniform_large_prior_frame_capture {C C₁₇ θ:ℝ}(hC:1≤C)(hC17:0≤C₁₇)(hθ:0<θ)
    (E:ExteriorData Deg.d)(hE:∀c,E.chart c=parameterPhi Deg.d Deg.hd c):
    ∃b T:ℝ,∃Q₀:ℕ,0<b∧b≤1∧1≤T∧∀{Q n:ℕ}{c:ℂ}(hQ:Q₀≤Q)(P:ActualNFProfile C Q n c)
    (hPrior:θ*Real.log (10*(Q:ℝ))≤Real.log (P.F.k:ℝ))
    {cPar:ℂ}(hcPar:cPar∈attractingPeriodLocus Deg.d P.F.nm)
    (AP:HyperbolicMultiplierChart Deg.d P.F.nm cPar)(AC:HyperbolicMultiplierChart Deg.d (P.F.nm*P.F.k) c)
    (FP FC:ℂ → ℂ),ContinuousOn FP (closedBall (0:ℂ) 1) → EqOn FP AP.ψ (ball 0 1) → 
    ContinuousOn FC (closedBall (0:ℂ) 1) → EqOn FC AC.ψ (ball 0 1) → InjOn FC (closedBall 0 1) → 
    (FC 1∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c)) → AC.ψ 0=c → 
    ∀ζ z₀:ℂ,‖ζ‖=1 → IsPrimitiveRoot (ζ^(Deg.d-1)) P.F.k → FC 1=FP ζ → 
    ExactPeriodicPoint Deg.d (FC 1) z₀ P.F.nm → cycleMultiplier Deg.d (FC 1) z₀ P.F.nm=ζ^(Deg.d-1) → 
    ∀η:ℂ,‖η‖=1 → ∀δ:ℝ,0<δ → δ≤1 → Real.log (1/δ)≤b*Real.log (10*(Q:ℝ)) → δ≤‖η-1‖ → 
    ∀α β:ℝ,(∀σ,phaseAngle (pairAngle α β σ)^(Deg.d^P.F.n)=phaseAngle (pairAngle α β σ)) → 
    ∀V:Bool → ℝ → ℂ,CenterRaySeed P α β (Real.log (10*(Q:ℝ))) C₁₇ V → 
    ∃ε:ℝ,∃N J:ℕ,0<ε∧ε≤1/2∧2≤N∧J≤N∧
      Real.log (16/ε)≤T*(Real.sqrt (Real.log (10*(Q:ℝ)))+Real.log (1/δ))∧(N:ℝ)≤Real.exp (T*(Real.sqrt (Real.log (10*(Q:ℝ)))+Real.log (1/δ)))∧⌈4*(Real.log (10*(Q:ℝ)))^2⌉₊+1≤N∧
      ∃Ψ Z B:ℂ → ℂ,EqOn Ψ AC.ψ (ball 0 1)∧Ψ 0=c∧B 0=P.G.H 1 1∧
      ∃A:Basic Deg.d P.F.nm P.F.k N (ball (0:ℂ) 1∪ball η ε) Ψ Z B,
      ∃U:ℂ → Set ℂ,∃g:ℂ → ℂ → ℂ,
        ∀m:ℕ,P.F.nm*P.F.k≤m → m≤N*(P.F.nm*P.F.k) → 
        TailInput Deg.d (P.F.nm*P.F.k) N m J (last η ε '' ball (0:ℂ) 1) Ψ B
          (fun σ t μ=>A.Y (pairAngle α β) σ t μ) U g:=by
  obtain ⟨e,σ,a,Cξ,Kprior,he,hσ,ha,ha1,hae,hCξ,hKprior,hChart⟩:=actual_uniform_capture_chart E hE
  obtain ⟨Acenter,k₀,hAcenter,hCenterScale⟩:=actual_uniform_aligned_center_scale (Deg:=Deg) hC
  obtain ⟨rs,B₀,K,m,CE,hrs,hrs1,hB₀,hK,hm,hCE,hCapture⟩:=
    actual_uniform_frame_large_capture (Deg:=Deg) hCξ he ha ha1 hae hAcenter
  let ρ:=rs/8
  have hρ:0<ρ:=by unfold ρ;positivity
  have hρrs:ρ≤rs/4:=by unfold ρ;linarith
  let Kbig:=max Kprior (k₀:ℝ)
  obtain ⟨b,T,Q₀,hb,hb1,hT,hSchedule⟩:=large_prior_capture_schedule ha hσ hρ hC17 hθ hB₀ hAcenter hK
    (show 0≤Kbig from (by linarith:0≤Kprior).trans (le_max_left _ _)) hm hCE
  refine ⟨b,T,Q₀,hb,hb1,hT,?_⟩
  intro Q n c hQ P hPrior cPar hcPar AP AC FP FC hFP hEqP hFC hEq hInj hRoot hCenter ζ z₀ hζ hPrim hAttach hz hMult η hη δ hδ hδ1 hv hηδ α β hPhase V seed
  obtain ⟨Bδ,aL,ε,N,hkLargePrior,hk2,hL,hlog,hBδ,hδB,hδL,hBexp,hBaseB,hKB,hkBudget,hkCE,haL,hAL,hLog,hkBig,hkLarge,hε,hε1,hεa,hN,hεσ,hεlog,hNbound,hlBudget,hBound⟩:=hSchedule Q hQ P.F.k P.k_le hPrior δ hδ hδ1 hv
  have hKprior':Kprior<(P.F.k:ℝ):=(le_max_left _ _).trans_lt hkLargePrior
  have hk₀:k₀≤P.F.k:=by
    have h:(k₀:ℝ)<P.F.k:=(le_max_right _ _).trans_lt hkLargePrior
    exact_mod_cast h.le
  have hn:P.F.n=P.F.nm*P.F.k:=Nat.mul_comm _ _
  have hC0:IsCenter Deg.d c (P.F.nm*P.F.k):=hn ▸ P.hc
  obtain ⟨Ψ,B,hΨ,hΨEq,hB,hBP,hAlign,hB0,hOld,hAtOne,hLift,hNo,hCap⟩:=
    hChart P.F hKprior' hcPar hC0 AP AC FP FC hFP hEqP hFC hEq hInj hRoot hCenter P.hContact ζ z₀ hζ hPrim hAttach hz hMult
  obtain ⟨hDef,hCapData⟩:=hCap hη δ hδ hδ1 hηδ
  obtain ⟨hMap,Z,A⟩:=hCapData ε hε hε1 hεa N hN hεσ
  have hΨ0:Ψ 0=c:=(hΨEq (mem_ball_self one_pos)).trans hCenter
  have hPrimReal:IsPrimitiveRoot (cycleMultiplier Deg.d (FC 1) z₀ P.F.nm) P.F.k:=hMult.symm ▸ hPrim
  have hBase:=hCenterScale P.F hk₀ E hE c (FC 1) z₀ hC0 hRoot hz hPrimReal P.hS P.hContact P.G P.T P.hT P.hTau (B 0) hAlign
  have hOldDef:∀w∈GeneralMultibrot.UnboundedMovingActualPi.Pi 1 a η δ,a*δ^2/P.F.k≤1-(‖cycleMultiplier Deg.d (Ψ w) (B w) P.F.nm‖^P.F.k)⁻¹:=
    fun w hw=>(hDef w hw).2.2
  have hBcenter:B 0=P.G.H 1 1:=by
    have hIdx:idx P.F.n 1=1:=by rw [idx,Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast P.F.n_two)];norm_num
    have h:=(P.hT 1).A_eq 0 wire_zero
    rw [(P.hT 1).A_zero,neg_zero,Complex.exp_zero,hIdx] at h
    exact hB0.trans h
  obtain ⟨J,hJ,U,g,hFinal⟩:=hCapture CE le_rfl P hη hδ hδ1 hηδ hε hε1 hεa hρ hρrs A hΨ hB hBP
    hΨ0 hAlign hAtOne hMap hLift hNo ((ζ^(Deg.d-1))⁻¹) hPrim.inv hOld hOldDef hBase
    (L:=Real.log (10*(Q:ℝ))) (Bδ:=Bδ) (C₁₇:=C₁₇) (α:=α) (β:=β) (aL:=aL)
    hL hlog hC17 hBδ hδB hδL hBexp hBaseB hKB hkBudget
    hkCE haL hAL hLog hkBig hkLarge
    hPhase V seed hBound
  refine ⟨ε,N,J,hε,hε1,hN,hJ,hεlog,hNbound,hlBudget,Ψ,Z,B,hΨEq,hΨ0,hBcenter,A,U,g,?_⟩
  intro m hm hm'
  have hSD:last η ε '' ball (0:ℂ) 1⊆ball (0:ℂ) 1∪ball η ε:=by
    rintro μ ⟨s,hs,rfl⟩
    exact Or.inr (last_domain hη hε (by linarith) hs).1
  exact A.tail_input hSD hm hm' hJ (pairAngle α β) (by intro i;rw [←hn];exact hPhase i)
    (fun μ hμ=>(hFinal μ hμ).2) (fun μ hμ j hj hjm=>(hFinal μ hμ).1 j (by omega) (hjm.trans hm'))

end GeneralMultibrot.UnboundedActualLargePriorFrameCapture

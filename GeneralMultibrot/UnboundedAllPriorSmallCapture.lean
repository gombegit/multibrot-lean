/- General small-prior round capture theorem: the uniform actual chart,
same physical center ray pair, genuine round-domain continuation and literal
small capture are combined with a uniform explicit designated-root separation budget.
All data remain in the original physical parameter sheet. -/
module
public import GeneralMultibrot.UnboundedAllPriorCaptureChart
public import GeneralMultibrot.UnboundedActualCaptureChart
public import GeneralMultibrot.UnboundedActualSmallRadialCapture
public import GeneralMultibrot.UnboundedActualCaptureSchottkyPower
public import GeneralMultibrot.ActualContainRoundSeed
public import GeneralMultibrot.UnboundedActualSmallPriorSchedule
public import GeneralMultibrot.ActualContainTailFromBasic
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedActualCaptureChart GeneralMultibrot.UnboundedActualCaptureCenterMark
open GeneralMultibrot.UnboundedActualSmallRadialCapture GeneralMultibrot.UnboundedActualSmallPriorSchedule
open GeneralMultibrot.UnboundedActualCaptureSchottkyPower GeneralMultibrot.UnboundedActualRoundCapture GeneralMultibrot.UnboundedActualRayCapture
open GeneralMultibrot.UnboundedActualCaptureBasic GeneralMultibrot.UnboundedActualCapturedTails
open GeneralMultibrot.UnboundedActualCaptureRadialChain GeneralMultibrot.ActualContainRadialSteps
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualMotionQuasisymmetry GeneralMultibrot.ActualContainCenterCaptureSeed
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.UnboundedCenterIntegerIndex
open GeneralMultibrot.UnboundedActualCenterNetLift
open GeneralMultibrot.UnboundedActualMotionBoundaryProfile GeneralMultibrot.UnboundedMovingScaleChain
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.UnboundedAllPriorCaptureChart
namespace GeneralMultibrot.UnboundedAllPriorSmallCapture
set_option maxHeartbeats 2600000
variable [Deg:CuspDegree]

/-- Uniform actual arbitrary-depth captured tails over the final
attachment disk for every preceding relative denominator k ≥ 2.
No auxiliary lower cutoff on k is imposed.
The positive δ need only separate the attachment from designated root 1.
The cost explicitly includes log k and log(1/δ). -/
theorem actual_uniform_all_prior_small_frame_capture {C C₁₇:ℝ}(hC:1≤C)(hC17:0≤C₁₇)
    (E:ExteriorData Deg.d)(hE:∀c,E.chart c=parameterPhi Deg.d Deg.hd c):
    ∃T:ℝ,∃Q₀:ℕ,1≤T∧∀{Q n:ℕ}{c:ℂ}(hQ:Q₀≤Q)(P:ActualNFProfile C Q n c)
    {cPar:ℂ}(hcPar:cPar∈attractingPeriodLocus Deg.d P.F.nm)
    (AP:HyperbolicMultiplierChart Deg.d P.F.nm cPar)(AC:HyperbolicMultiplierChart Deg.d (P.F.nm*P.F.k) c)
    (FP FC:ℂ → ℂ),ContinuousOn FP (closedBall (0:ℂ) 1) → EqOn FP AP.ψ (ball 0 1) → 
    ContinuousOn FC (closedBall (0:ℂ) 1) → EqOn FC AC.ψ (ball 0 1) → InjOn FC (closedBall 0 1) → 
    (FC 1∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c)) → AC.ψ 0=c → 
    ∀ζ z₀:ℂ,‖ζ‖=1 → IsPrimitiveRoot (ζ^(Deg.d-1)) P.F.k → FC 1=FP ζ → 
    ExactPeriodicPoint Deg.d (FC 1) z₀ P.F.nm → cycleMultiplier Deg.d (FC 1) z₀ P.F.nm=ζ^(Deg.d-1) → 
    ∀η:ℂ,‖η‖=1 → ∀δ:ℝ,0<δ → δ≤1 → δ≤‖η-1‖ → 
    ∀α β:ℝ,(∀σ,phaseAngle (pairAngle α β σ)^(Deg.d^P.F.n)=phaseAngle (pairAngle α β σ)) → 
    ∀V:Bool → ℝ → ℂ,CenterRaySeed P α β (Real.log (10*(Q:ℝ))) C₁₇ V → 
    ∃ε:ℝ,∃N J:ℕ,0<ε∧ε≤1/2∧2≤N∧J≤N∧
      Real.log (16/ε)≤T*(Real.sqrt (Real.log (10*(Q:ℝ)))+Real.log (P.F.k:ℝ)+Real.log (1/δ))∧(N:ℝ)≤Real.exp (T*(Real.sqrt (Real.log (10*(Q:ℝ)))+Real.log (P.F.k:ℝ)+Real.log (1/δ)))∧⌈4*(Real.log (10*(Q:ℝ)))^2⌉₊+1≤N∧
      ∃Ψ Z B:ℂ → ℂ,EqOn Ψ AC.ψ (ball 0 1)∧Ψ 0=c∧B 0=P.G.H 1 1∧
      ∃A:Basic Deg.d P.F.nm P.F.k N (ball (0:ℂ) 1∪ball η ε) Ψ Z B,
      ∃U:ℂ → Set ℂ,∃g:ℂ → ℂ → ℂ,
        ∀m:ℕ,P.F.nm*P.F.k≤m → m≤N*(P.F.nm*P.F.k) → 
        TailInput Deg.d (P.F.nm*P.F.k) N m J (last η ε '' ball (0:ℂ) 1) Ψ B
          (fun σ t μ=>A.Y (pairAngle α β) σ t μ) U g:=by
  obtain ⟨e,σ,a,Cξ,he,hσ,ha,ha1,hae,hCξ,hChart⟩:=actual_uniform_all_prior_capture_chart E hE
  obtain ⟨R₀,hR₀,hR₀1,hRoundSeed⟩:=actual_center_round_seed (Deg:=Deg) hC
  obtain ⟨Es,hEs1,hEs⟩:=actual_capture_schottky_power
  let rs:ℝ:=1/2
  let ρ:ℝ:=1/16
  have hρ:0<ρ:=by norm_num [ρ]
  have hρrs:ρ≤rs/4:=by norm_num [ρ,rs]
  obtain ⟨T,Q₀,hT,hSchedule⟩:=small_prior_capture_schedule ha (by linarith) hσ hρ hC17 hR₀ (by linarith) hEs1
  refine ⟨T,Q₀,hT,?_⟩
  intro Q n c hQ P cPar hcPar AP AC FP FC hFP hEqP hFC hEq hInj hRoot hCenter ζ z₀ hζ hPrim hAttach hz hMult η hη δ hδ hδ1 hηδ α β hPhase V seed
  obtain ⟨ε,N,hL,hε,hε1,hεa,hN,hεσ,hεlog,hNbound,hlBudget,hBound⟩:=hSchedule Q hQ P.F.k P.F.two_le P.k_le δ hδ hδ1
  have hn:P.F.n=P.F.nm*P.F.k:=Nat.mul_comm _ _
  have hC0:IsCenter Deg.d c (P.F.nm*P.F.k):=hn ▸ P.hc
  obtain ⟨Ψ,B,hΨ,hΨEq,hB,hBP,hAlign,hB0,hOld,hAtOne,hLift,hNo,hCap⟩:=
    hChart P.F hcPar hC0 AP AC FP FC hFP hEqP hFC hEq hInj hRoot hCenter P.hContact ζ z₀ hζ hPrim hAttach hz hMult
  obtain ⟨hDef,hCapData⟩:=hCap hη δ hδ hδ1 hηδ
  obtain ⟨hMap,Z,A⟩:=hCapData ε hε hε1 hεa N hN hεσ
  have hΨ0:Ψ 0=c:=(hΨEq (mem_ball_self one_pos)).trans hCenter
  have hBcenter:B 0=P.G.H 1 1:=by
    have hIdx:idx P.F.n 1=1:=by rw [idx,Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast P.F.n_two)];norm_num
    have h:=(P.hT 1).A_eq 0 wire_zero
    rw [(P.hT 1).A_zero,neg_zero,Complex.exp_zero,hIdx] at h
    exact hB0.trans h
  let L:=Real.log (10*(Q:ℝ))
  let k:=P.F.k
  let n₀:=P.F.nm*P.F.k
  let x:=a*δ^2/(8*(k:ℝ))
  let v:=a*δ^2/(2*(k:ℝ))
  let j₀:=⌈2*L^2+C₁₇*Real.sqrt L+C₁₇*k*Real.log (2/(R₀*x^Es/32))⌉₊
  have hk2:(2:ℝ)≤k:=by exact_mod_cast P.F.two_le
  have hv:0<v:=by unfold v;positivity
  have hv1:v≤1/2:=by
    unfold v;rw [div_le_iff₀ (by positivity)]
    have hδ2:δ^2≤1:=by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hδ2 ha.le]
  have hx:0<x:=by unfold x;positivity
  have hxv:x≤v/4:=by unfold x v;ring_nf;exact le_rfl
  have hx1:x≤1:=by linarith
  have hxe:x^Es≤v/4:=(Real.rpow_le_self_of_le_one hx.le hx1 hEs1).trans hxv
  have hSeed:∀r:ℝ,∀g:ℂ → ℂ,RoundAt Deg.d (Ψ 0) (B 0) n₀ n₀ r g v→
      Captures (criticalIter Deg.d (Ψ 0))^[n₀] n₀ (B 0) (fun σ t=>A.Y (pairAngle α β) σ t 0)
        (ball (B 0) (x^Es*r)) j₀ g:=by
    intro r g hRound
    have hRound':RoundAt Deg.d c (P.G.H 1 1) P.F.n P.F.n r g v:=by
      simpa only [n₀,←hn,hΨ0,hBcenter] using hRound
    have hj:(P.F.n:ℝ)*(2*L^2+C₁₇*Real.sqrt L+C₁₇*P.F.k*Real.log (2/(R₀*x^Es/32)))≤(j₀*P.F.n:ℕ):=by
      have hh:(P.F.n:ℝ)*(2*L^2+C₁₇*Real.sqrt L+C₁₇*P.F.k*Real.log (2/(R₀*x^Es/32)))≤(j₀:ℝ)*(P.F.n:ℝ):=by
        rw [mul_comm (j₀:ℝ)]
        exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
      simpa only [Nat.cast_mul] using hh
    have hh:=hRoundSeed P seed hRound' hv hv1 (by positivity:0<x^Es) hxe hj
    simpa only [n₀,←hn,hΨ0,hBcenter,Basic.Y] using hh
  obtain ⟨J,hJ,U,g,hFinal⟩:=actual_small_radial_capture A hη hδ hδ1 hηδ ha (by linarith) hε hε1 hεa
    (by norm_num [rs]:0<rs) (by norm_num [rs]:rs≤1/2) hρ hρrs
    (by exact subset_rfl)
    (fun μ hμ=>(hDef μ hμ.1).2.2) hEs1 hEs (pairAngle α β) (by intro i;rw [←hn];exact hPhase i)
    hSeed hBound
  refine ⟨ε,N,J,hε,hε1,hN,hJ,hεlog,hNbound,hlBudget,Ψ,Z,B,hΨEq,hΨ0,hBcenter,A,U,g,?_⟩
  intro m hm hm'
  have hSD:last η ε '' ball (0:ℂ) 1⊆ball (0:ℂ) 1∪ball η ε:=by
    rintro μ ⟨s,hs,rfl⟩
    exact Or.inr (last_domain hη hε (by linarith) hs).1
  exact A.tail_input hSD hm hm' hJ (pairAngle α β) (by intro i;rw [←hn];exact hPhase i)
    (fun μ hμ=>(hFinal μ hμ).2) (fun μ hμ j hj hjm=>(hFinal μ hμ).1 j (by omega) (hjm.trans hm'))

end GeneralMultibrot.UnboundedAllPriorSmallCapture

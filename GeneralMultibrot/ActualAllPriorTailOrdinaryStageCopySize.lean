/- Actual common ordinary Stage diameter: all old/new mark and LittleReturn
geometry supplied by actual consecutive stage nesting, not assumed.
Only genuine younger survivor-copy connectedness remains the global
combinatorial input. Actual named chart identities identify the stages. -/
module
public import GeneralMultibrot.ActualConsecutiveStagePLYGeometry
public import GeneralMultibrot.ActualAllPriorTailOrdinaryCopyClamp
public import GeneralMultibrot.ActualSatelliteStageConnected
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedActualCenterFrame
open GeneralMultibrot.UnboundedActualTailDelay GeneralMultibrot.UnboundedActualDelayChain GeneralMultibrot.ActualMotionQuasisymmetry
open GeneralMultibrot.ActualAllPriorTailOrdinaryCopyClamp
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualStageOldMarkBundle
open GeneralMultibrot.ActualConsecutiveStagePLYGeometry
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.CenterContactDynamics
namespace GeneralMultibrot.ActualAllPriorTailOrdinaryStageCopySize
set_option maxHeartbeats 2300000
variable [Deg:CuspDegree]

private def chart_rebase {d n:ℕ}{c c':ℂ}(h:c=c')(A:HyperbolicMultiplierChart d n c):HyperbolicMultiplierChart d n c':=h ▸ A
private lemma chart_rebase_ψ {d n:ℕ}{c c':ℂ}(h:c=c')(A:HyperbolicMultiplierChart d n c):
    (chart_rebase h A).ψ=A.ψ:=by subst c';rfl

/-- At every sufficiently large ordinary record stage with prior k>K_d, the
whole actual younger copy contracts in units of the older physical
center conformal radius. The assumption of connectivity concerns the
actual narrow survivor copy and is not a substitute diameter bound. -/
theorem actual_all_prior_tail_ordinary_stage_copy_size {p₀:ℕ}{c₀:ℂ}(hc₀:IsCenter Deg.d c₀ p₀) (E:ExteriorData Deg.d)(hE:∀c,E.chart c=parameterPhi Deg.d Deg.hd c):
    ∃ C Lmin D b:ℝ,∃Q₀:ℕ,1≤C∧1≤Lmin∧0<D∧0<b∧b≤1∧
    (∀{Q n:ℕ}{c:ℂ},p₀<n→Tail Deg.d Q p₀ c₀ n c→Nonempty (ActualNFProfile C Q n c))∧
    ∀{Q n ν:ℕ}{c a:ℂ}(hQ:Q₀≤Q)(hQ2:2≤Q)(ha:IsCoprime (ν:ℤ) (Q:ℤ))
      {ν':ℤ}(hInv:(Q:ℤ)∣(ν:ℤ)*ν'-1)
      (hL:Lmin≤Real.log (10*(Q:ℝ)))(hTail:Tail Deg.d Q p₀ c₀ n c)(hNon:p₀<n)
      (F:ActualNFProfile C Q n c)
      (P:Stage Deg.hd E a F.F.nm F.F.k)
      (S:Stage Deg.hd E a (F.F.nm*F.F.k) Q)
      (hPcenter:P.center=c)
      {cPar:ℂ}(hcPar:cPar∈attractingPeriodLocus Deg.d F.F.nm)
      (AP:HyperbolicMultiplierChart Deg.d F.F.nm cPar)(AC:HyperbolicMultiplierChart Deg.d (F.F.nm*F.F.k) c)
      (FP FC:ℂ→ℂ),ContinuousOn FP (closedBall (0:ℂ) 1)→EqOn FP AP.ψ (ball 0 1)→
      ContinuousOn FC (closedBall (0:ℂ) 1)→EqOn FC AC.ψ (ball 0 1)→InjOn FC (closedBall 0 1)→
      FC 1∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c)→AC.ψ 0=c→
      ∀ζ z₀:ℂ,‖ζ‖=1→IsPrimitiveRoot (ζ^(Deg.d-1)) F.F.k→FC 1=FP ζ→
      ExactPeriodicPoint Deg.d (FC 1) z₀ F.F.nm→cycleMultiplier Deg.d (FC 1) z₀ F.F.nm=ζ^(Deg.d-1)→
      ∀η:ℂ,‖η‖=1→FC η=S.r→η^(Deg.d-1)=cycleMultiplier Deg.d S.r S.rootPoint (F.F.nm*F.F.k)→
      cycleMultiplier Deg.d S.r S.rootPoint (F.F.nm*F.F.k)=phaseAngle ((ν:ℝ)/Q)→
      η^(Deg.d-1)≠1→∀δ:ℝ,0<δ→δ≤1→Real.log (1/δ)≤b*Real.log (10*(Q:ℝ))→δ≤‖η-1‖→
      ∀x∈S.copy,∀y∈S.copy,‖x-y‖≤D*‖deriv AC.ψ 0‖*(Q:ℝ)^(-(9/10:ℝ)):=by
  let d:=Deg.d
  have hd:2≤d:=Deg.hd
  obtain ⟨C,Lmin,D,b,Q₀,hC,hLm,hD,hb,hb1,hExist,hClamp⟩:=actual_all_prior_tail_ordinary_copy_clamp hc₀ E hE
  refine ⟨C,Lmin,D,b,Q₀,hC,hLm,hD,hb,hb1,hExist,?_⟩
  intro Q n ν c a hQ hQ2 ha ν' hInv hL hTail hNon F P S hPcenter cPar hcPar AP AC FP FC hFP hEqP hFC hEqC hInj hRoot hCenter ζ z₀ hζ hPrim hAttach hz hMult η hη hChild hEta hXi hNe δ hδ hδ1 hδL hηδ
  have hConn:=S.connected hE
  let A:=chart_rebase hPcenter.symm AC
  have hA:A.ψ=AC.ψ:=chart_rebase_ψ hPcenter.symm AC
  have hContact:F.G.H 1 1∈phaseContacts d P.center (F.F.nm*F.F.k) 1:=by
    rw [hPcenter,Nat.mul_comm]
    exact actual_profile_phase_one_contact F
  obtain ⟨Y,W,hY,hYP,hYr,hYRep,hW,hW0,hWP,hWRep,hGeo⟩:=
    actual_consecutive_stage_ply_geometry hd E hE P S hConn A hContact hXi hInv
  rw [hA] at hW hWP hWRep
  rw [hPcenter] at hW0
  have hηξ:η^(d-1)=phaseAngle ((ν:ℝ)/Q):=hEta.trans hXi
  have hExp:η^(d-1)=exp (2*π*I*((ν:ℤ)/Q)):=by
    rw [hηξ]
    unfold phaseAngle
    push_cast
    congr 1
    ring
  obtain ⟨hN,hr⟩:=S.compact_root hE
  have hNM:S.copy⊆multibrotSet d:=fun x hx=>(S.copy_in_wake_or_root hx).1
  have hYr':cycleMultiplier d (FC η) (Y (FC η)) (F.F.nm*F.F.k)=η^(d-1):=by rw [hChild,hYr,←hEta]
  have hR:FC η∈S.copy:=hChild.symm ▸ hr
  exact hClamp hQ hQ2 hL hTail hNon F hcPar AP AC FP FC hFP hEqP hFC hEqC hInj hRoot hCenter ζ z₀ hζ hPrim hAttach hz hMult
    η hη δ hδ hδ1 hδL hηδ (ν:ℤ) ha hExp hNe S.copy hN hConn.isPreconnected hNM hR Y W hY hYP hYr'
    (fun x hx hne=>hYRep x hx (by rwa [hChild] at hne)) hW hW0 hWP hWRep
    (fun x hx hne=>hGeo x hx (by rwa [hChild] at hne))
end GeneralMultibrot.ActualAllPriorTailOrdinaryStageCopySize

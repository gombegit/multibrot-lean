/- Actual source SatFun model and uniform buffered multiplier deficit on
true child conformal parameters. -/
module
public import GeneralMultibrot.UnboundedMovingActualSatFunction
public import GeneralMultibrot.UnboundedAllPriorMovingMarkLog
public import GeneralMultibrot.UnboundedMovingMarkedLog
public import GeneralMultibrot.UnboundedMovingSuccessor
public import GeneralMultibrot.UnboundedMovingSatFunctionLower
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedMovingMarkedLog GeneralMultibrot.UnboundedMovingSuccessor
open GeneralMultibrot.UnboundedMovingSatFunction GeneralMultibrot.UnboundedMovingSatFunctionLower
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.UnboundedActualDelayChain
open GeneralMultibrot.UnboundedMovingActualSatFunction GeneralMultibrot.UnboundedAllPriorMovingMarkLog GeneralMultibrot.UnboundedCuspTheory
namespace GeneralMultibrot.UnboundedAllPriorSatFunction
set_option maxHeartbeats 1600000

/-- Every physical normalized chart has the full all-degree SatFun field,
with actual successor excursion rather than a formal outward test. -/
theorem actual_uniform_all_prior_sat_function [Deg:CuspDegree](E:ExteriorData Deg.d)
    (hE:∀c,E.chart c=parameterPhi Deg.d Deg.hd c):
    ∃ e C cV:ℝ,0<e∧1≤C∧0<cV∧
    ∀ p k:ℕ,2≤k→∀ cPar c:ℂ,
      cPar∈attractingPeriodLocus Deg.d p→IsCenter Deg.d c (p*k)→
      ∀(AP:HyperbolicMultiplierChart Deg.d p cPar)(AC:HyperbolicMultiplierChart Deg.d (p*k) c)
        (FP F:ℂ→ℂ),
      ContinuousOn FP (closedBall (0:ℂ) 1)→EqOn FP AP.ψ (ball 0 1)→
      ContinuousOn F (closedBall (0:ℂ) 1)→EqOn F AC.ψ (ball 0 1)→InjOn F (closedBall 0 1)→
      F 1∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c)→
      ∀ζ z₀:ℂ,‖ζ‖=1→IsPrimitiveRoot (ζ^(Deg.d-1)) k→F 1=FP ζ→
      ExactPeriodicPoint Deg.d (F 1) z₀ p→cycleMultiplier Deg.d (F 1) z₀ p=ζ^(Deg.d-1)→
      ∃ Ψ Z B:ℂ→ℂ,
        AnalyticOnNhd ℂ Ψ (ball (0:ℂ) (1+e))∧EqOn Ψ AC.ψ (ball 0 1)∧Ψ 1=F 1∧B 1=z₀∧
        MarkLog Deg.d p k e C ζ Ψ Z B∧∀w:ℂ,‖w‖≤1→cV*(1-w.re)≤(Z w).re:=by
  have hd:2≤Deg.d:=Deg.hd
  obtain ⟨e,C,D,he,hC,hD,hMark⟩:=actual_uniform_all_prior_moving_mark_log E hE
  obtain ⟨A,x₀,hA,hx₀,hSucc⟩:=actual_uniform_successor_excursion Deg.hd he hD
  obtain ⟨cV,hcV,hLower⟩:=re_lower (m:=Deg.d-1) (by omega) he (by linarith:0≤C) hA hx₀
  refine ⟨e,C,cV,he,hC,hcV,?_⟩
  intro p k hk cPar c hcPar hc AP AC FP F hFP hEqP hF hEq hInj hCl ζ z₀ hζ hPrim hAttach hz hMu
  obtain ⟨Ψ,Z,B,hΨ,hEqΨ,hΨ1,hB1,hΨB,hΨD,hΨZero,hM⟩:=hMark p k hk cPar c hcPar hc AP AC FP F hFP hEqP hF hEq hInj hCl ζ z₀ hζ hPrim hAttach hz hMu
  have hcA:=actual_center_mem_locus Deg.hd hc
  have hSF:SatFun (Deg.d-1) e C A x₀ Z:=by
    refine ⟨hM.hol.differentiableOn,hM.bound,hM.root,hM.der,hM.pos,hM.inactive,?_⟩
    intro r η hr hη hηM x hx hx₀
    obtain ⟨q,hq,_,Δ,hΔ,hΔD,hΔP⟩:=hSucc (p*k) c hcA AC F Ψ hF hEq hΨ hEqΨ hΨD hΨZero r η hr hη hηM x hx hx₀
    let w:=η*Complex.exp ((x+Δ)/r^2)
    have hpq:p<(p*k)*q:=by
      have hp0:=hz.1
      have h1:p<p*k:=by nlinarith
      have h2:p*k≤(p*k)*q:=Nat.le_mul_of_pos_right _ (by omega)
      exact h1.trans_le h2
    have hRep:=old_cycle_repelling Deg.hd hpq hΔP (hM.period w hΔD)
    rw [old_norm_multiplier hζ hM hΔD,Real.one_lt_exp_iff] at hRep
    refine ⟨Δ,hΔ,?_⟩
    change 0≤(Z w).re
    have hM0:0<((Deg.d-1:ℕ):ℝ):=by exact_mod_cast (show 0<Deg.d-1 by omega)
    have hk0:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
    exact (pos_of_mul_pos_right ((div_pos_iff_of_pos_right (sq_pos_of_pos hk0)).1 hRep) hM0.le).le
  exact ⟨Ψ,Z,B,hΨ,hEqΨ,hΨ1,hB1,hM,hLower Z hSF⟩

end GeneralMultibrot.UnboundedAllPriorSatFunction

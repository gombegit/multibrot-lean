/- Actual source SatFun model and uniform buffered multiplier deficit on
true child conformal parameters. -/
module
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
namespace GeneralMultibrot.UnboundedMovingActualSatFunction
set_option maxHeartbeats 1600000

lemma old_norm_multiplier {d p k:ℕ}{e C:ℝ}{ζ:ℂ}{Ψ Z B:ℂ→ℂ}(hζ:‖ζ‖=1)
    (hM:MarkLog d p k e C ζ Ψ Z B){w:ℂ}(hw:w∈ball (0:ℂ) (1+e)):
    ‖cycleMultiplier d (Ψ w) (B w) p‖=Real.exp (((d-1:ℕ):ℝ)*(Z w).re/(k:ℝ)^2):=by
  rw [hM.multiplier _ hw,norm_mul,norm_pow,hζ,one_pow,one_mul,Complex.norm_exp]
  congr 1
  rw [show (k:ℂ)^2=(((k:ℝ)^2:ℝ):ℂ) by push_cast;rfl,Complex.div_ofReal_re,←Complex.ofReal_natCast,Complex.re_ofReal_mul]

/-- Every physical normalized chart has the full all-degree SatFun field,
with actual successor excursion rather than a formal outward test. -/
theorem actual_uniform_sat_function {d:ℕ}(hd:2≤d)(E:ExteriorData d)
    (hE:∀c,E.chart c=parameterPhi d hd c):
    ∃ e C K cV:ℝ,0<e∧1≤C∧1≤K∧0<cV∧
    ∀ p k:ℕ,2≤k→K<(k:ℝ)→∀ cPar c:ℂ,
      cPar∈attractingPeriodLocus d p→IsCenter d c (p*k)→
      ∀(AP:HyperbolicMultiplierChart d p cPar)(AC:HyperbolicMultiplierChart d (p*k) c)
        (FP F:ℂ→ℂ),
      ContinuousOn FP (closedBall (0:ℂ) 1)→EqOn FP AP.ψ (ball 0 1)→
      ContinuousOn F (closedBall (0:ℂ) 1)→EqOn F AC.ψ (ball 0 1)→InjOn F (closedBall 0 1)→
      F 1∈closure (connectedComponentIn (hyperbolicLocus d) c)→
      ∀ζ z₀:ℂ,‖ζ‖=1→IsPrimitiveRoot (ζ^(d-1)) k→F 1=FP ζ→
      ExactPeriodicPoint d (F 1) z₀ p→cycleMultiplier d (F 1) z₀ p=ζ^(d-1)→
      ∃ Ψ Z B:ℂ→ℂ,
        AnalyticOnNhd ℂ Ψ (ball (0:ℂ) (1+e))∧EqOn Ψ AC.ψ (ball 0 1)∧Ψ 1=F 1∧B 1=z₀∧
        MarkLog d p k e C ζ Ψ Z B∧∀w:ℂ,‖w‖≤1→cV*(1-w.re)≤(Z w).re:=by
  obtain ⟨e,C,K,D,he,hC,hK,hD,hMark⟩:=actual_uniform_moving_mark_log hd E hE
  obtain ⟨A,x₀,hA,hx₀,hSucc⟩:=actual_uniform_successor_excursion hd he hD
  obtain ⟨cV,hcV,hLower⟩:=re_lower (m:=d-1) (by omega) he (by linarith:0≤C) hA hx₀
  refine ⟨e,C,K,cV,he,hC,hK,hcV,?_⟩
  intro p k hk hkK cPar c hcPar hc AP AC FP F hFP hEqP hF hEq hInj hCl ζ z₀ hζ hPrim hAttach hz hMu
  obtain ⟨Ψ,Z,B,hΨ,hEqΨ,hΨ1,hB1,hΨB,hΨD,hΨZero,hM⟩:=hMark p k hk hkK cPar c hcPar hc AP AC FP F hFP hEqP hF hEq hInj hCl ζ z₀ hζ hPrim hAttach hz hMu
  have hcA:=actual_center_mem_locus hd hc
  have hSF:SatFun (d-1) e C A x₀ Z:=by
    refine ⟨hM.hol.differentiableOn,hM.bound,hM.root,hM.der,hM.pos,hM.inactive,?_⟩
    intro r η hr hη hηM x hx hx₀
    obtain ⟨q,hq,_,Δ,hΔ,hΔD,hΔP⟩:=hSucc (p*k) c hcA AC F Ψ hF hEq hΨ hEqΨ hΨD hΨZero r η hr hη hηM x hx hx₀
    let w:=η*Complex.exp ((x+Δ)/r^2)
    have hpq:p<(p*k)*q:=by
      have hp0:=hz.1
      have h1:p<p*k:=by nlinarith
      have h2:p*k≤(p*k)*q:=Nat.le_mul_of_pos_right _ (by omega)
      exact h1.trans_le h2
    have hRep:=old_cycle_repelling hd hpq hΔP (hM.period w hΔD)
    rw [old_norm_multiplier hζ hM hΔD,Real.one_lt_exp_iff] at hRep
    refine ⟨Δ,hΔ,?_⟩
    change 0≤(Z w).re
    have hM0:0<((d-1:ℕ):ℝ):=by exact_mod_cast (show 0<d-1 by omega)
    have hk0:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
    exact (pos_of_mul_pos_right ((div_pos_iff_of_pos_right (sq_pos_of_pos hk0)).1 hRep) hM0.le).le
  exact ⟨Ψ,Z,B,hΨ,hEqΨ,hΨ1,hB1,hM,hLower Z hSF⟩

/-- Literal real-part and inverse-multiplier defect of (7.1), but with
conformal roots and actual degree-d multiplier power. -/
theorem buffered_deficit {d:ℕ}(hd:2≤d){e C cV:ℝ}(he:0<e)(hC:1≤C)(hcV:0<cV):
    ∃ c₈:ℝ,0<c₈∧c₈≤e/2∧
    ∀ p k:ℕ,2≤k→∀ζ:ℂ,‖ζ‖=1→∀Ψ Z B:ℂ→ℂ,MarkLog d p k e C ζ Ψ Z B→
      (∀ w:ℂ,‖w‖≤1→cV*(1-w.re)≤(Z w).re)→
      ∀η:ℂ,‖η‖=1→∀δ:ℝ,0<δ→δ≤1→δ≤‖1-η‖→
      ∀w:ℂ,(‖w‖<1∧δ/4≤‖1-w‖)∨w∈ball η (c₈*δ^2)→
      ‖w‖<1+e/2∧δ/4≤‖1-w‖∧c₈*δ^2/(k:ℝ)≤1-(‖cycleMultiplier d (Ψ w) (B w) p‖^k)⁻¹:=by
  set c₈:=min (e/2) (min (cV*e/(4*(2*C+1))) (min (cV/64) (1/64)))
  have e1:c₈≤e/2:=min_le_left _ _
  have e2:c₈≤cV*e/(4*(2*C+1)):=(min_le_right _ _).trans (min_le_left _ _)
  have e3:c₈≤cV/64:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4:c₈≤1/64:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have h8:0<c₈:=by positivity
  refine ⟨c₈,h8,e1,?_⟩
  intro p k hk ζ hζ Ψ Z B hM hLower η hη δ hδ hδ1 hηδ w hw
  have hδ2:δ^2≤δ:=by nlinarith
  have hsq:∀z:ℂ,‖z‖≤1→‖1-z‖^2≤2*(1-z.re):=fun z hz=>by
    have h4:‖1-z‖^2=1-2*z.re+‖z‖^2:=by rw [Complex.sq_norm,Complex.sq_norm,normSq_apply,normSq_apply];simp;ring
    rw [h4];nlinarith [norm_nonneg z]
  have hre:∀z:ℂ,‖z‖≤1→cV/2*‖1-z‖^2≤(Z z).re:=fun z hz=>by
    refine le_trans ?_ (hLower z hz);nlinarith [hsq z hz]
  have h1:‖w‖<1+e/2∧δ/4≤‖1-w‖∧cV*δ^2/32≤(Z w).re:=by
    rcases hw with ⟨h1,h2⟩|h1
    · refine ⟨by linarith,h2,le_trans ?_ (hre w h1.le)⟩
      have :(δ/4)^2≤‖1-w‖^2:=by gcongr
      nlinarith
    · rw [mem_ball_iff_norm] at h1
      have h2:‖w‖≤‖η‖+‖w-η‖:=by simpa using norm_add_le η (w-η)
      have h3:‖1-η‖≤‖1-w‖+‖w-η‖:=by simpa using norm_add_le (1-w) (w-η)
      have h4:c₈*δ^2≤c₈:=by nlinarith
      have h5:c₈*δ^2≤δ/4:=by nlinarith
      refine ⟨by linarith,by linarith,?_⟩
      have hsub:ball η e⊆ball (0:ℂ) (1+e):=ball_subset_ball' (by rw [dist_zero_right,hη];linarith)
      have h6:=dist_le_div_mul_dist_of_mapsTo_ball (f:=Z) (c:=η) (R₁:=e) (R₂:=2*C+1) (hM.hol.differentiableOn.mono hsub)
        (fun z hz=>by rw [mem_closedBall_iff_norm];linarith [norm_sub_le (Z z) (Z η),hM.bound z (hsub hz),hM.bound η (hsub (mem_ball_self he))])
        (z:=w) (by rw [mem_ball_iff_norm];linarith)
      rw [dist_eq_norm,dist_eq_norm] at h6
      have h7:‖Z w-Z η‖≤cV*δ^2/4:=by
        refine h6.trans ?_
        calc _≤(2*C+1)/e*(cV*e/(4*(2*C+1))*δ^2):=by gcongr;exact h1.le.trans (by gcongr)
             _=_:=by field_simp
      have h8':=(abs_le.1 ((abs_re_le_norm (Z w-Z η)).trans h7)).1
      rw [sub_re] at h8'
      have h9:=hre η hη.le
      have h10:δ^2≤‖1-η‖^2:=by gcongr
      nlinarith
  refine ⟨h1.1,h1.2.1,?_⟩
  have hb:w∈ball (0:ℂ) (1+e):=mem_ball_zero_iff.2 (by linarith [h1.1])
  have hk0:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have hk1:1≤(k:ℝ):=by exact_mod_cast (show 1≤k by omega)
  have hm:1≤((d-1:ℕ):ℝ):=by exact_mod_cast (show 1≤d-1 by omega)
  have hExp:(‖cycleMultiplier d (Ψ w) (B w) p‖^k)⁻¹=Real.exp (-(((d-1:ℕ):ℝ)*(Z w).re/(k:ℝ))):=by
    rw [old_norm_multiplier hζ hM hb,←Real.exp_nat_mul,←Real.exp_neg]
    congr 1
    field_simp
  set x:=2*c₈*δ^2
  have hx0:0<x:=by positivity
  have hx1:x≤1:=by unfold x;nlinarith
  have hy1:x/(k:ℝ)≤1:=by rw [div_le_one hk0];linarith
  have hy0:0<x/(k:ℝ):=by positivity
  have hL:x≤((d-1:ℕ):ℝ)*(Z w).re:=by
    have hpos:0< (Z w).re:=(by positivity:0<cV*δ^2/32).trans_le h1.2.2
    have h2:x≤(Z w).re:=by unfold x;nlinarith [h1.2.2]
    exact h2.trans (le_mul_of_one_le_left hpos.le hm)
  have h2:Real.exp (-(((d-1:ℕ):ℝ)*(Z w).re/(k:ℝ)))≤Real.exp (-(x/(k:ℝ))):=by
    apply Real.exp_le_exp.2;apply neg_le_neg;gcongr
  have h3:Real.exp (-(x/(k:ℝ)))≤1-x/(k:ℝ)/2:=by
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by linarith)]
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [inv_le_iff_one_le_mul₀ (by linarith)];nlinarith
  rw [hExp]
  have hxEq:x/(k:ℝ)/2=c₈*δ^2/(k:ℝ):=by unfold x;ring
  linarith

end GeneralMultibrot.UnboundedMovingActualSatFunction

/- Exact cycle identity at the terminal moved normalized cap, including
at primitive inactive co-roots. Return to the attracting overlap through
the genuine filled marking; analyticity pins the same phase. -/
module
public import GeneralMultibrot.UnboundedFilledUnitCapLabels
public import GeneralMultibrot.UnboundedMovingCycleMatching
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedParameterChart GeneralMultibrot.UnboundedMovingGoodMark
open GeneralMultibrot.UnboundedFilledMarkCover GeneralMultibrot.UnboundedMovingNavigation
open GeneralMultibrot.UnboundedMovingScaleChain GeneralMultibrot.UnboundedMovingCycleMatching
open GeneralMultibrot.ActualOrbitHighRayMotion GeneralMultibrot.ActualShortestPortraitSector
namespace GeneralMultibrot.UnboundedFilledCycleMatching
set_option maxHeartbeats 1500000

theorem actual_filled_good_mark_cycle_eq {d n:ℕ}(hd:2≤d)(hn:0<n){η:ℂ}(hη:‖η‖=1){ε e:ℝ}
    (hε:0<ε)(hε1:ε≤1)(he:0<e){Ψ Z:ℂ→ℂ}
    (hΨ:AnalyticOnNhd ℂ Ψ (ball 0 (1+e)))
    (hZ:AnalyticOnNhd ℂ Z (ball (0:ℂ) 1∪ball η ε))
    (hMark:∀w∈ball (0:ℂ) 1∪ball η ε,ExactPeriodicPoint d (Ψ w) (Z w) n∧cycleMultiplier d (Ψ w) (Z w) n=w^(d-1))
    (hAtOne:∀x∈Om 1 e,x^(d-1)=1→∀z,PeriodicPointOfPeriod d (Ψ x) z n→
      cycleMultiplier d (Ψ x) z n=1→GoodMark d n Ψ x z)
    (hMap:ball η ε⊆Om 1 e)
    {x z:ℂ}(hx:x∈ball (0:ℂ) 1∪ball η ε)(hG:GoodMark d n Ψ x z):
    cycleSet d n (Ψ x) z=cycleSet d n (Ψ x) (Z x):=by
  have hm:0<d-1:=by omega
  have hAtt:∀w∈ball (0:ℂ) 1,‖w^(d-1)‖<1:=fun w hw=>by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hw) hm.ne'
  rcases hx with hx|hx
  · have hz:=hG.mark
    have hZx:=hMark x (Or.inl hx)
    exact attracting_cycleSet_eq hd hz.1 hZx.1 (by rw [hz.2];exact hAtt x hx) (by rw [hZx.2];exact hAtt x hx)
  let y:ℂ:=((1-ε/2:ℝ):ℂ)*η
  have hyD:y∈ball (0:ℂ) 1:=by
    dsimp [y];rw [mem_ball_zero_iff,norm_mul,norm_real,Real.norm_of_nonneg (by linarith),hη,mul_one];linarith
  have hyB:y∈ball η ε:=by
    dsimp [y];rw [mem_ball_iff_norm,show ((1-ε/2:ℝ):ℂ)*η-η=(-((ε/2:ℝ):ℂ))*η by push_cast;ring,norm_mul,norm_neg,norm_real,Real.norm_of_nonneg (by positivity),hη,mul_one];linarith
  obtain ⟨Y,hY,hYx,hGood⟩:=actual_filled_good_step hd hn (isOpen_Om (by norm_num) e)
    (hΨ.mono (fun _ hw=>mem_ball_zero_iff.2 hw.1)) hAtOne isOpen_ball (convex_ball η ε)
    (fun _ _=>analyticAt_id) hMap hx hG
  have hYMark:∀w∈ball η ε,ExactPeriodicPoint d (Ψ w) (Y w) n∧cycleMultiplier d (Ψ w) (Y w) n=w^(d-1):=fun w hw=>(hGood w hw).mark
  have hYy:=hYMark y hyB
  have hZy:=hMark y (Or.inl hyD)
  obtain ⟨j,hj⟩:=attracting_cycles_same_orbit hd hZy.1.periodic hYy.1.periodic (by rw [hZy.2];exact hAtt y hyD) (by rw [hYy.2];exact hAtt y hyD)
  let Z':ℂ→ℂ:=fun w=>orbitPoint d (Ψ w) (Z w) j
  have hΨcap:AnalyticOnNhd ℂ Ψ (ball η ε):=hΨ.mono (fun w hw=>mem_ball_zero_iff.2 (hMap hw).1)
  have hZ'd:DifferentiableOn ℂ Z' (ball η ε):=moving_marked_orbit_holo hΨcap.differentiableOn (hZ.differentiableOn.mono subset_union_right) j
  have hZ'a:AnalyticOnNhd ℂ Z' (ball η ε):=hZ'd.analyticOnNhd isOpen_ball
  have hZ'M:∀w∈ball η ε,ExactPeriodicPoint d (Ψ w) (Z' w) n∧cycleMultiplier d (Ψ w) (Z' w) n=w^(d-1):=by
    intro w hw
    have h:=hMark w (Or.inr hw)
    exact ⟨exact_periodic_shift h.1 j,(cycleMultiplier_periodic_shift h.1.periodic j).trans h.2⟩
  have hZ'0:Z' y=Y y:=hj
  have hν:cycleMultiplier d (Ψ y) (Y y) n≠1:=by
    intro he
    have hh:=hAtt y hyD
    rw [←hYy.2,he,norm_one] at hh
    exact (lt_irrefl _) hh
  have hc:Tendsto Ψ (𝓝 y) (𝓝 (Ψ y)):=(hΨcap y hyB).continuousAt.tendsto
  have hYlim:Tendsto Y (𝓝 y) (𝓝 (Y y)):=(hY y hyB).continuousAt.tendsto
  have hZlim:Tendsto Z' (𝓝 y) (𝓝 (Y y)):=hZ'0 ▸ (hZ'a y hyB).continuousAt.tendsto
  have hLoc:Y=ᶠ[𝓝 y] Z':=by
    have hU:∀ᶠ w in 𝓝 y, orbitPoint d (Ψ w) (Y w) n=Y w→ orbitPoint d (Ψ w) (Z' w) n=Z' w→Y w=Z' w:=
      (hc.prodMk_nhds (hYlim.prodMk_nhds hZlim)).eventually (simplePeriodic_unique_near hν)
    filter_upwards [hU,isOpen_ball.eventually_mem hyB] with w hw hwB
    exact hw (hYMark _ hwB).1.periodic.2 (hZ'M _ hwB).1.periodic.2
  have hEq:=hY.eqOn_of_preconnected_of_eventuallyEq hZ'a isPreconnected_ball hyB hLoc
  rw [←hYx,hEq hx]
  exact cycleSet_shift (hMark x (Or.inr hx)).1.periodic j

end GeneralMultibrot.UnboundedFilledCycleMatching

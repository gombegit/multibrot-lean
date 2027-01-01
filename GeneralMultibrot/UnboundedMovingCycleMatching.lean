/- The fast scale-navigation chain may move through the full punctured
collar. Its terminal marked cycle is nonetheless the genuine cycle on
the unit-plus-cap branch: return to the attracting overlap and use
the exact covering. No independent monodromy assumption. -/
module
public import GeneralMultibrot.UnboundedMovingScaleChain
public import GeneralMultibrot.UnboundedMovingUnitCapLabels
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedMovingScaleChain GeneralMultibrot.UnboundedMovingOrbitTrack
open GeneralMultibrot.UnboundedMovingGoodMark GeneralMultibrot.UnboundedMarkedMultiplierCover GeneralMultibrot.UnboundedLogSatelliteMarking
open GeneralMultibrot.UnboundedCenterIntegerIndex GeneralMultibrot.ActualOrbitHighRayMotion
open GeneralMultibrot.ActualShortestPortraitSector
namespace GeneralMultibrot.UnboundedMovingCycleMatching
set_option maxHeartbeats 1800000

lemma cycleSet_range {d n:ℕ}{c z:ℂ}(hp:PeriodicPointOfPeriod d c z n):
    cycleSet d n c z=range (orbitPoint d c z):=by
  ext u;constructor
  · rintro ⟨i,rfl⟩;exact ⟨idx n i,rfl⟩
  · rintro ⟨i,rfl⟩
    have hi:i%n<n:=Nat.mod_lt _ hp.1
    have hidx:idx n ((i%n:ℕ):ℤ)=i%n:=by unfold idx;rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hi),Int.toNat_natCast]
    refine ⟨((i%n:ℕ):ℤ),?_⟩
    change orbitPoint d c z (idx n ((i%n:ℕ):ℤ))=orbitPoint d c z i
    rw [hidx,orbitPoint_mod_period hp i]

lemma cycleSet_shift {d n:ℕ}{c z:ℂ}(hp:PeriodicPointOfPeriod d c z n)(j:ℕ):
    cycleSet d n c (orbitPoint d c z j)=cycleSet d n c z:=by
  rw [cycleSet_range (hp.iterate j),cycleSet_range hp]
  ext u;constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i+j,orbitPoint_add _ _ _ _ _⟩
  · rintro ⟨i,rfl⟩
    let k:=n*(j+1)-j
    have hk:k+j=n*(j+1):=Nat.sub_add_cancel ((Nat.le_succ j).trans (Nat.le_mul_of_pos_left _ hp.1))
    refine ⟨i+k,?_⟩
    rw [←orbitPoint_add,show i+k+j=i+(k+j) by omega,hk,orbitPoint_add]
    have hFix:orbitPoint d c z (n*(j+1))=z:=by
      change (criticalIter d c)^[n*(j+1)] z=z
      rw [Function.iterate_mul]
      exact Function.iterate_fixed hp.2 (j+1)
    rw [hFix]

lemma attracting_cycleSet_eq {d n:ℕ}(hd:2≤d){c z w:ℂ}
    (hz:ExactPeriodicPoint d c z n)(hw:ExactPeriodicPoint d c w n)
    (hzm:‖cycleMultiplier d c z n‖<1)(hwm:‖cycleMultiplier d c w n‖<1):
    cycleSet d n c z=cycleSet d n c w:=by
  obtain ⟨j,hj⟩:=attracting_cycles_same_orbit hd hz.periodic hw.periodic hzm hwm
  rw [←hj,cycleSet_shift hz.periodic]

/-- At every point of the chosen cap, even a mark reached via arbitrary
fast navigation has exactly the actual cap cycle (up to cyclic shift).
Attraction on the overlap removes any possible monodromy in the cycle. -/
theorem actual_good_mark_cycle_eq {d n:ℕ}(hd:2≤d)(hn:0<n){η:ℂ}(hη:‖η‖=1){ε:ℝ}(hε:0<ε)(hε1:ε≤1)
    {Ψ Z:ℂ→ℂ}(hΨ:AnalyticOnNhd ℂ Ψ (ball (0:ℂ) 1∪ball η ε))
    (hZ:AnalyticOnNhd ℂ Z (ball (0:ℂ) 1∪ball η ε))
    (hMark:∀w∈ball (0:ℂ) 1∪ball η ε,ExactPeriodicPoint d (Ψ w) (Z w) n∧cycleMultiplier d (Ψ w) (Z w) n=w^(d-1))
    {U:Set ℂ}(hU1:(1:ℂ)∉U)
    (hCrit:∀v∈exactMarkedLocus d n U,∀γ:ℂ→ℂ,γ v.1=v.2 → AnalyticAt ℂ γ v.1 →
      (∀ᶠ t in 𝓝 v.1,orbitPoint d t (γ t) n=γ t) → deriv (fun t=>cycleMultiplier d t (γ t) n) v.1≠0)
    (hMap:MapsTo (fun w:ℂ=>w^(d-1)) (ball η ε) U)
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
  let L:ℂ→ℂ:=fun w=>w^(d-1)
  have hL:AnalyticOnNhd ℂ L (ball η ε):=fun _ _=>analyticAt_id.pow _
  obtain ⟨C,Y,hC,hY,hCx,hYx,hM⟩:=actual_mark_lift_on_convex hd hn hU1 hCrit isOpen_ball (convex_ball _ _) hL hMap hx hG.mark.1 hG.mark.2
  obtain ⟨G,hGa,hGx,hGM⟩:=hG
  have hLocal:=local_mark_lifts_eq hd hn hU1 hCrit (hL x hx).continuousAt (hC x hx).continuousAt (hY x hx).continuousAt
    (hΨ x (Or.inr hx)).continuousAt hGa.continuousAt
    ((isOpen_ball.eventually_mem hx).mono (fun t ht=>hMap ht))
    ((isOpen_ball.eventually_mem hx).mono hM) hGM
    (analytic_eventually_continuous (hL x hx)) (analytic_eventually_continuous (hC x hx)) (analytic_eventually_continuous (hY x hx))
    (analytic_eventually_continuous (hΨ x (Or.inr hx))) (analytic_eventually_continuous hGa) hCx (hYx.trans hGx.symm)
  have hCE:EqOn C Ψ (ball η ε):=hC.eqOn_of_preconnected_of_eventuallyEq (hΨ.mono subset_union_right) isPreconnected_ball hx (hLocal.mono fun _ h=>h.1)
  have hYMark:∀w∈ball η ε,ExactPeriodicPoint d (Ψ w) (Y w) n∧cycleMultiplier d (Ψ w) (Y w) n=w^(d-1):=by
    intro w hw
    have h:=hM w hw
    rw [hCE hw] at h
    exact h
  have hYy:=hYMark y hyB
  have hZy:=hMark y (Or.inl hyD)
  obtain ⟨j,hj⟩:=attracting_cycles_same_orbit hd hZy.1.periodic hYy.1.periodic (by rw [hZy.2];exact hAtt y hyD) (by rw [hYy.2];exact hAtt y hyD)
  let Z':ℂ→ℂ:=fun w=>orbitPoint d (Ψ w) (Z w) j
  have hZ'd:DifferentiableOn ℂ Z' (ball η ε):=moving_marked_orbit_holo (hΨ.differentiableOn.mono subset_union_right) (hZ.differentiableOn.mono subset_union_right) j
  have hZ'M:∀w∈ball η ε,ExactPeriodicPoint d (Ψ w) (Z' w) n∧cycleMultiplier d (Ψ w) (Z' w) n=L w:=by
    intro w hw
    have h:=hMark w (Or.inr hw)
    exact ⟨GeneralMultibrot.ActualShortestPortraitSector.exact_periodic_shift h.1 j,(cycleMultiplier_periodic_shift h.1.periodic j).trans h.2⟩
  have he:=actual_mark_lift_unique_convex hd hn hU1 hCrit isOpen_ball (convex_ball _ _) hL.continuousOn hMap
    (hΨ.continuousOn.mono subset_union_right) hY.continuousOn (hΨ.continuousOn.mono subset_union_right) hZ'd.continuousOn
    hYMark hZ'M hyB rfl hj.symm
  have hEq:Y x=Z' x:=(he x hx).2
  rw [←hYx,hEq]
  exact cycleSet_shift (hMark x (Or.inr hx)).1.periodic j

end GeneralMultibrot.UnboundedMovingCycleMatching

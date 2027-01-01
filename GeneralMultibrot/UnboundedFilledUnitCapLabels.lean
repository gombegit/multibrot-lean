/- Actual interior-plus-cap marked cycle with the inactive co-root
punctures filled and only the designated satellite root excluded.
Interior anchoring uses the genuine attracting center, not an arbitrary
phase assignment. -/
module
public import GeneralMultibrot.UnboundedActualFilledStep
public import GeneralMultibrot.UnboundedMovingUnitCapLabels
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedParameterChart GeneralMultibrot.UnboundedMovingGoodMark
open GeneralMultibrot.UnboundedInactiveCorootGerm GeneralMultibrot.UnboundedFilledMarkCover
open GeneralMultibrot.UnboundedMovingNavigation GeneralMultibrot.UnboundedMovingOrbitTrack
namespace GeneralMultibrot.UnboundedFilledUnitCapLabels
set_option maxHeartbeats 1200000

theorem actual_filled_unit_cap_cycle {d n:ℕ}(hd:2≤d){c:ℂ}(A:HyperbolicMultiplierChart d n c)
    {η:ℂ}(hη:‖η‖=1){ε e:ℝ}(hε:0<ε)(hε1:ε≤1)(he:0<e)
    {Ψ:ℂ→ℂ}(hΨ:AnalyticOnNhd ℂ Ψ (ball 0 (1+e)))(hEq:EqOn Ψ A.ψ (ball 0 1))
    (hAtOne:∀x∈Om 1 e,x^(d-1)=1→∀z,PeriodicPointOfPeriod d (Ψ x) z n→
      cycleMultiplier d (Ψ x) z n=1→GoodMark d n Ψ x z)
    (hMap:ball η ε⊆Om 1 e):
    ∃Z:ℂ→ℂ,AnalyticOnNhd ℂ Z (ball (0:ℂ) 1∪ball η ε)∧Z 0=0∧
      ∀w∈ball (0:ℂ) 1∪ball η ε,ExactPeriodicPoint d (Ψ w) (Z w) n∧cycleMultiplier d (Ψ w) (Z w) n=w^(d-1):=by
  classical
  have hn:=A.center_exact.1
  obtain ⟨Z0,hZ0,hZ00,hPer⟩:=actual_initial_attracting_branch hd A
  let W:=ball (0:ℂ) 1∩ball η ε
  let x:ℂ:=((1-ε/2:ℝ):ℂ)*η
  have hx:x∈W:=by
    constructor
    · change x∈ball (0:ℂ) 1
      dsimp [x]
      rw [mem_ball_zero_iff,norm_mul,norm_real,Real.norm_of_nonneg (by linarith:0≤1-ε/2),hη,mul_one];linarith
    · change x∈ball η ε
      dsimp [x]
      rw [mem_ball_iff_norm,show (((1-ε/2:ℝ):ℂ)*η-η)= -((ε/2:ℝ):ℂ)*η by push_cast;ring,norm_mul,norm_neg,norm_real,Real.norm_of_nonneg (by positivity),hη,mul_one];linarith
  have hInt:∀w∈ball (0:ℂ) 1,ExactPeriodicPoint d (Ψ w) (Z0 w) n∧cycleMultiplier d (Ψ w) (Z0 w) n=w^(d-1):=by
    intro w hw;rw [hEq hw];exact hPer w hw
  have hGood:GoodMark d n Ψ x (Z0 x):=⟨Z0,hZ0 x hx.1,rfl,(isOpen_ball.eventually_mem hx.1).mono hInt⟩
  obtain ⟨Z1,hZ1,hZx,hG⟩:=actual_filled_good_step hd hn (isOpen_Om (by norm_num) e)
    (hΨ.mono (fun _ hw=>mem_ball_zero_iff.2 hw.1)) hAtOne isOpen_ball (convex_ball η ε)
    (fun _ _=>analyticAt_id) hMap hx.2 hGood
  have hMark:∀w∈ball η ε,ExactPeriodicPoint d (Ψ w) (Z1 w) n∧cycleMultiplier d (Ψ w) (Z1 w) n=w^(d-1):=fun w hw=>(hG w hw).mark
  have hWopen:IsOpen W:=isOpen_ball.inter isOpen_ball
  have hWconv:Convex ℝ W:=(convex_ball _ _).inter (convex_ball _ _)
  have hxM:cycleMultiplier d (Ψ x) (Z0 x) n≠1:=by
    rw [(hInt x hx.1).2]
    intro h
    have hU:=Complex.norm_eq_one_of_pow_eq_one h (show d-1≠0 by omega)
    exact (not_le_of_gt (mem_ball_zero_iff.1 hx.1)) hU.ge
  have hc:Tendsto Ψ (𝓝 x) (𝓝 (Ψ x)):=(hΨ x (ball_subset_ball (by linarith) hx.1)).continuousAt.tendsto
  have h0:Tendsto Z0 (𝓝 x) (𝓝 (Z0 x)):=(hZ0 x hx.1).continuousAt.tendsto
  have h1:Tendsto Z1 (𝓝 x) (𝓝 (Z0 x)):=hZx ▸ (hZ1 x hx.2).continuousAt.tendsto
  have hLoc:Z0=ᶠ[𝓝 x] Z1:=by
    have hU:∀ᶠ w in 𝓝 x,orbitPoint d (Ψ w) (Z0 w) n=Z0 w→ orbitPoint d (Ψ w) (Z1 w) n=Z1 w→Z0 w=Z1 w:=
      (hc.prodMk_nhds (h0.prodMk_nhds h1)).eventually (simplePeriodic_unique_near hxM)
    filter_upwards [hU,isOpen_ball.eventually_mem hx.1,isOpen_ball.eventually_mem hx.2] with w hw hw0 hw1
    exact hw (hInt _ hw0).1.periodic.2 (hMark _ hw1).1.periodic.2
  have hAgree:EqOn Z0 Z1 W:=(hZ0.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (hZ1.mono inter_subset_right) hWconv.isPreconnected hx hLoc
  let Z:ℂ→ℂ:=fun w=>if w∈ball (0:ℂ) 1 then Z0 w else Z1 w
  have hEq0:EqOn Z Z0 (ball 0 1):=fun w hw=>by unfold Z;rw [if_pos hw]
  have hEq1:EqOn Z Z1 (ball η ε):=by
    intro w hw
    unfold Z
    split_ifs with h
    · exact hAgree ⟨h,hw⟩
    · rfl
  have hZa:AnalyticOnNhd ℂ Z (ball (0:ℂ) 1∪ball η ε):=by
    rintro w (hw|hw)
    · exact (hZ0 w hw).congr ((isOpen_ball.eventually_mem hw).mono (fun u hu=>(hEq0 hu).symm))
    · exact (hZ1 w hw).congr ((isOpen_ball.eventually_mem hw).mono (fun u hu=>(hEq1 hu).symm))
  refine ⟨Z,hZa,(hEq0 (mem_ball_self one_pos)).trans hZ00,?_⟩
  rintro w (hw|hw)
  · rw [hEq0 hw];exact hInt w hw
  · rw [hEq1 hw];exact hMark w hw

end GeneralMultibrot.UnboundedFilledUnitCapLabels

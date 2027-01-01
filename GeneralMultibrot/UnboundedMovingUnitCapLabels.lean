/- The true attracting cycle labels over the unit conformal disk and
one small final parameter cap, glued by exact marked covering uniqueness.
This is the actual GeneralMultibrot counterpart of Transport124.exists_labels. -/
module
public import GeneralMultibrot.UnboundedMovingOrbitTrack
public import GeneralMultibrot.UnboundedMovingGoodMark
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedMovingOrbitTrack GeneralMultibrot.UnboundedMovingGoodMark
open GeneralMultibrot.UnboundedMarkedMultiplierCover GeneralMultibrot.UnboundedLogSatelliteMarking
namespace GeneralMultibrot.UnboundedMovingUnitCapLabels
set_option maxHeartbeats 1400000

/-- No choice of a moving root on unrelated components: the cap branch
is anchored in the overlap with the genuine actual attracting branch. -/
theorem actual_unit_cap_cycle {d n:ℕ}(hd:2≤d){c:ℂ}(A:HyperbolicMultiplierChart d n c)
    {η:ℂ}(hη:‖η‖=1){ε:ℝ}(hε:0<ε)(hε1:ε≤1)
    {Ψ:ℂ→ℂ}(hΨ:AnalyticOnNhd ℂ Ψ (ball (0:ℂ) 1∪ball η ε))(hEq:EqOn Ψ A.ψ (ball 0 1))
    {U:Set ℂ}(hU1:(1:ℂ)∉U)
    (hcrit:∀v∈exactMarkedLocus d n U,∀γ:ℂ→ℂ,γ v.1=v.2→AnalyticAt ℂ γ v.1→
      (∀ᶠ t in 𝓝 v.1,orbitPoint d t (γ t) n=γ t)→deriv (fun t=>cycleMultiplier d t (γ t) n) v.1≠0)
    (hMap:MapsTo (fun w:ℂ=>w^(d-1)) (ball η ε) U):
    ∃ Z:ℂ→ℂ,AnalyticOnNhd ℂ Z (ball (0:ℂ) 1∪ball η ε)∧Z 0=0∧
    ∀ w∈ball (0:ℂ) 1∪ball η ε,ExactPeriodicPoint d (Ψ w) (Z w) n∧cycleMultiplier d (Ψ w) (Z w) n=w^(d-1):=by
  classical
  have hn:=A.center_exact.1
  obtain ⟨Z0,hZ0,hZ00,hPer⟩:=actual_initial_attracting_branch hd A
  let W:=ball (0:ℂ) 1∩ball η ε
  let x:ℂ:=((1-ε/2:ℝ):ℂ)*η
  have hx: x∈W:=by
    constructor
    · change x∈ball (0:ℂ) 1
      dsimp [x]
      rw [mem_ball_zero_iff,norm_mul,norm_real,Real.norm_of_nonneg (by linarith:0≤1-ε/2),hη,mul_one];linarith
    · change x∈ball η ε
      dsimp [x]
      rw [mem_ball_iff_norm,show (((1-ε/2:ℝ):ℂ)*η-η)= -((ε/2:ℝ):ℂ)*η by push_cast;ring,norm_mul,norm_neg,norm_real,Real.norm_of_nonneg (by positivity),hη,mul_one];linarith
  have hPow:AnalyticOnNhd ℂ (fun w:ℂ=>w^(d-1)) (ball η ε):=fun _ _=>analyticAt_id.pow _
  have hxP:ExactPeriodicPoint d (Ψ x) (Z0 x) n:=by rw [hEq hx.1];exact (hPer x hx.1).1
  have hxM:cycleMultiplier d (Ψ x) (Z0 x) n=x^(d-1):=by rw [hEq hx.1];exact (hPer x hx.1).2
  obtain ⟨C,Z1,hC,hZ1,hCx,hZx,hMark⟩:=actual_mark_lift_on_convex hd hn hU1 hcrit isOpen_ball (convex_ball _ _) hPow hMap hx.2 hxP hxM
  have hWopen:IsOpen W:=isOpen_ball.inter isOpen_ball
  have hWconv:Convex ℝ W:=(convex_ball _ _).inter (convex_ball _ _)
  have hAgree:=actual_mark_lift_unique_convex hd hn hU1 hcrit hWopen hWconv (hPow.continuousOn.mono inter_subset_right)
    (hMap.mono_left inter_subset_right) (hC.continuousOn.mono inter_subset_right) (hZ1.continuousOn.mono inter_subset_right)
    (hΨ.continuousOn.mono (inter_subset_left.trans subset_union_left)) (hZ0.continuousOn.mono inter_subset_left)
    (fun w hw=>hMark w hw.2) (fun w hw=>by rw [hEq hw.1];exact hPer w hw.1) hx hCx hZx
  have hLocal:C=ᶠ[𝓝 x] Ψ:=(hWopen.eventually_mem hx).mono (fun w hw=>(hAgree w hw).1)
  have hCeq:EqOn C Ψ (ball η ε):=hC.eqOn_of_preconnected_of_eventuallyEq (hΨ.mono subset_union_right) isPreconnected_ball hx.2 hLocal
  let Z:ℂ→ℂ:=fun w=>if w∈ball (0:ℂ) 1 then Z0 w else Z1 w
  have hZeq0:EqOn Z Z0 (ball 0 1):=fun w hw=>by unfold Z;rw [if_pos hw]
  have hZeq1:EqOn Z Z1 (ball η ε):=by
    intro w hw
    unfold Z
    split_ifs with h
    · exact (hAgree w ⟨h,hw⟩).2.symm
    · rfl
  have hZa:AnalyticOnNhd ℂ Z (ball (0:ℂ) 1∪ball η ε):=by
    rintro w (hw|hw)
    · exact (hZ0 w hw).congr ((isOpen_ball.eventually_mem hw).mono (fun u hu=>(hZeq0 hu).symm))
    · exact (hZ1 w hw).congr ((isOpen_ball.eventually_mem hw).mono (fun u hu=>(hZeq1 hu).symm))
  refine ⟨Z,hZa,(hZeq0 (mem_ball_self one_pos)).trans hZ00,?_⟩
  rintro w (hw|hw)
  · rw [hZeq0 hw,hEq hw];exact hPer w hw
  · rw [hZeq1 hw,←hCeq hw];exact hMark w hw

/-- An actual positive critical prefix cannot hit any periodic mark
of return p before the exact no-repetition horizon N. -/
lemma prefix_avoids_periodic {d p N:ℕ}{c x:ℂ}(hp:0<p)
    (hx:PeriodicPointOfPeriod d c x p)(hNo:InjOn (fun l:ℕ=>criticalOrbit d c l) (Iic N))
    {j:ℕ}(hj:j+p≤N):criticalOrbit d c j≠x:=by
  intro h
  have he:criticalOrbit d c (p+j)=criticalOrbit d c j:=by
    rw [criticalOrbit,iterate_add_apply,←criticalOrbit,h]
    exact hx.2
  have h2:=hNo (show p+j≤N by omega) (show j≤N by omega) he
  omega

end GeneralMultibrot.UnboundedMovingUnitCapLabels

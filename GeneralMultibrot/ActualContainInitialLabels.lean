/- Actual anchored holomorphic cycle's critical phase and initial near-cycle estimate. The labels are shifted once to the true critical-value Fatou phase; this is proved globally on the attracting multiplier disk, not inferred from a center-only equality. -/
module
public import GeneralMultibrot.ActualContainBranchLabels
public import GeneralMultibrot.UnboundedActualDiskCriticalMark
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedActualDiskCriticalMark
open GeneralMultibrot.AttractingBasinImmediate GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPeriodicParameterLanding
open GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.CriticalValueBlaschkeMotion
open GeneralMultibrot.UnboundedActualTransportInitialMarks
namespace GeneralMultibrot.ActualContainRadialSteps
set_option maxHeartbeats 1800000

/-- The branch anchored at Z(0)=0 is the actual critical phase at
every attracting multiplier. If another rotated branch contained the
critical point, the checked critical-phase continuation would force
that rotated branch to equal 0 at the exact center, impossible. -/
theorem actual_anchored_critical_phase {d n:ℕ}(hd:2≤d){c₀:ℂ}(A:HyperbolicMultiplierChart d n c₀)
    {Z:ℂ → ℂ}(hZ:AnalyticOnNhd ℂ Z (ball (0:ℂ) 1))(hZ0:Z 0=0)
    (hPer:∀μ∈ball (0:ℂ) 1,ExactPeriodicPoint d (A.ψ μ) (Z μ) n∧cycleMultiplier d (A.ψ μ) (Z μ) n=μ^(d-1))
    {μ:ℂ}(hμ:μ∈ball (0:ℂ) 1):(0:ℂ)∈fatouComponent d (A.ψ μ) (Z μ):=by
  have hn:=A.center_exact.1
  have hp:ExactPeriodicPoint d (A.ψ μ) (Z μ) n:=(hPer μ hμ).1
  have hAttr:‖cycleMultiplier d (A.ψ μ) (Z μ) n‖<1:=by
    rw [(hPer μ hμ).2,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hμ) (by omega)
  obtain ⟨i,hi,hCrit⟩:=actual_attracting_cycle_immediate_critical hd hn hp.periodic.2 hAttr
  let O:ℂ → ℂ:=fun ν=>orbitPoint d (A.ψ ν) (Z ν) i
  have hO:AnalyticOnNhd ℂ O (ball (0:ℂ) 1):=fun ν hν=>
    (analyticAt_orbitPoint_joint d i (A.ψ ν,Z ν)).comp_of_eq ((A.ψ_analytic ν hν).prod (hZ ν hν)) rfl
  have hOP:∀ν∈ball (0:ℂ) 1,ExactPeriodicPoint d (A.ψ ν) (O ν) n:=fun ν hν=>exact_periodic_shift (hPer ν hν).1 i
  have hOM:‖cycleMultiplier d (A.ψ μ) (O μ) n‖<1:=by dsimp [O];rw [cycleMultiplier_periodic_shift hp.periodic i];exact hAttr
  have hO0:=actual_disk_critical_mark_zero hd A hO hOP hμ hOM hCrit
  dsimp [O] at hO0
  rw [A.ψ_zero,hZ0] at hO0
  have hI:=Function.iterate_injOn_Iio_minimalPeriod (f:=criticalIter d A.center) (x:=0)
  rw [A.center_exact.2] at hI
  have hi0:i = 0:=hI hi hn hO0
  simpa [hi0,orbitPoint] using hCrit

/-- Exact initial physical near-center estimate for the chosen
anchored labels shifted to the critical-value cycle point. No
unproved assumption about which attracting phase continues Z. -/
theorem actual_near_shifted_cycle_labels {d n:ℕ}(hd:2≤d){c₀:ℂ}(A:HyperbolicMultiplierChart d n c₀)
    {Z:ℂ → ℂ}(hZ:AnalyticOnNhd ℂ Z (ball (0:ℂ) 1))(hZ0:Z 0=0)
    (hPer:∀μ∈ball (0:ℂ) 1,ExactPeriodicPoint d (A.ψ μ) (Z μ) n∧cycleMultiplier d (A.ψ μ) (Z μ) n=μ^(d-1))
    {μ:ℂ}(hμ:μ∈ball (0:ℂ) 1){i:ℕ}(hi:0 < i){j:ℕ}(hj:j < n)(hne:j≠(i-1)%n):
    let w:=fun l:ℕ=>orbitPoint d (A.ψ μ) (orbitPoint d (A.ψ μ) (Z μ) 1) l
    ‖criticalOrbit d (A.ψ μ) i-w ((i-1)%n)‖≤4*‖μ‖/(1-‖μ‖)^2*‖w j-w ((i-1)%n)‖:=by
  dsimp only
  have hn:=A.center_exact.1
  let c:=A.ψ μ
  let z:=Z μ
  let z₁:=orbitPoint d c z 1
  have hp:ExactPeriodicPoint d c z n:=(hPer μ hμ).1
  have hm:cycleMultiplier d c z n=μ^(d-1):=(hPer μ hμ).2
  have hAttr:‖cycleMultiplier d c z n‖<1:=by rw [hm,norm_pow];exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hμ) (by omega)
  have hCrit:(0:ℂ)∈fatouComponent d c z:=actual_anchored_critical_phase hd A hZ hZ0 hPer hμ
  have hzI:=attracting_point_interior_filled hd hp.periodic hAttr
  have hcIn:c∈fatouComponent d c z₁:=by
    have h:=mem_image_of_mem ((criticalIter d c)^[1]) hCrit
    rw [iterate_image_fatouComponent hd hzI 1] at h
    simpa [criticalIter,zero_pow (show d≠0 by omega),z₁,orbitPoint] using h
  let V:=attractingPeriodLocus d n
  obtain ⟨G⟩:=exists_family hd (H:=V) (subset_rfl)
  let v:V:=⟨c,⟨z,hp,hAttr⟩⟩
  have hFa:=G.a_spec v
  have hz₁P:=exact_periodic_shift hp 1
  have hz₁M:‖cycleMultiplier d c z₁ n‖<1:=by dsimp [z₁];rw [cycleMultiplier_periodic_shift hp.periodic 1];exact hAttr
  have hz₁I:=attracting_point_interior_filled hd hz₁P.periodic hz₁M
  have hFcomp:fatouComponent d c c=fatouComponent d c (G.a v):=connectedComponentIn_eq hFa.1
  have hzcomp:fatouComponent d c z₁=fatouComponent d c c:=connectedComponentIn_eq hcIn
  have hz₁In:z₁∈fatouComponent d c (G.a v):=by rw [←hFcomp,←hzcomp];exact mem_connectedComponentIn hz₁I
  have he:z₁=G.a v:=actual_attracting_return_fixed_unique hd hn hFa.2.1.periodic.2 hFa.2.2 hz₁In hz₁P.periodic.2
  have hGm:cycleMultiplier d (v:ℂ) (G.a v) n=μ^(d-1):=by change cycleMultiplier d c (G.a v) n=_;rw [←he];dsimp [z₁];rw [cycleMultiplier_periodic_shift hp.periodic 1,hm]
  have hNear:=actual_mark_near_phase_center hd G v (mem_ball_zero_iff.1 hμ) hGm hi hj hne
  change ‖criticalOrbit d c i-orbitPoint d c z₁ ((i-1)%n)‖≤4*‖μ‖/(1-‖μ‖)^2*‖orbitPoint d c z₁ j-orbitPoint d c z₁ ((i-1)%n)‖
  simpa only [he,show (v:ℂ)=c from rfl,orbitPoint_at_critical] using hNear

end GeneralMultibrot.ActualContainRadialSteps

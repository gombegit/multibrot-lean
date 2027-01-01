/- Every real satellite attachment of the named component has one
genuine normalized phase in its closed conformal chart; its actual
boundary multiplier is the corresponding (d−1)st power. The
designated root and other co-roots remain physically distinct. -/
module
public import GeneralMultibrot.ActualHardClosedLimb
public import GeneralMultibrot.UnboundedActualNamedNeutralOrbit
public import GeneralMultibrot.HyperbolicBoundaryJordan
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ActualNormalizedAttachmentMark
open UnboundedActualNamedNeutralOrbit
open ActualHardLimbSideTransfer
set_option maxHeartbeats 1500000

theorem closed_disk_extension_unique {F G A:ℂ→ℂ}
    (hF:ContinuousOn F (closedBall (0:ℂ) 1))(hG:ContinuousOn G (closedBall (0:ℂ) 1))
    (hFA:EqOn F A (ball 0 1))(hGA:EqOn G A (ball 0 1)):
    EqOn F G (closedBall (0:ℂ) 1):=by
  intro w hw
  have hwcl:w∈closure (ball (0:ℂ) 1):=by rwa [closure_ball _ (by norm_num:1≠(0:ℝ))]
  let l:=𝓝[ball (0:ℂ) 1] w
  haveI:l.NeBot:=mem_closure_iff_nhdsWithin_neBot.1 hwcl
  have h₁:Tendsto F l (𝓝 (F w)):=(hF w hw).tendsto.mono_left (nhdsWithin_mono _ ball_subset_closedBall)
  have h₂:Tendsto G l (𝓝 (G w)):=(hG w hw).tendsto.mono_left (nhdsWithin_mono _ ball_subset_closedBall)
  have he:F=ᶠ[l] G:=
    (show ∀ᶠ z:ℂ in l,z∈ball (0:ℂ) 1 from self_mem_nhdsWithin).mono
      (fun z hz=>(hFA hz).trans (hGA hz).symm)
  exact tendsto_nhds_unique h₁ (h₂.congr' he.symm)

theorem actual_closed_chart_multiplier_relation {d n:ℕ}(hd:2≤d)
    {c:ℂ}(hc:c∈attractingPeriodLocus d n)(A:HyperbolicMultiplierChart d n c)
    {F:ℂ→ℂ}(hF:ContinuousOn F (closedBall (0:ℂ) 1))(hEq:EqOn F A.ψ (ball 0 1)):
    ∀ ζ∈closedBall (0:ℂ) 1,∃ z:ℂ,PeriodicPointOfPeriod d (F ζ) z n∧cycleMultiplier d (F ζ) z n=ζ^(d-1):=by
  obtain ⟨G,hG,hGA,_,_,hRel⟩:=A.continuous_closedDisk_extension hd hc
  have he:=closed_disk_extension_unique hF hG hEq hGA
  intro ζ hζ
  rw [he hζ]
  exact hRel ζ hζ

theorem actual_normalized_satellite_attachment {d n m:ℕ}(hd:2≤d)(hm:2≤m)
    {c r b:ℂ}(hc:c∈attractingPeriodLocus d n)(A:HyperbolicMultiplierChart d n c)
    {F:ℂ→ℂ}(hF:ContinuousOn F (closedBall (0:ℂ) 1))(hEq:EqOn F A.ψ (ball 0 1))
    (hImg:F '' closedBall 0 1=closure (connectedComponentIn (hyperbolicLocus d) c))
    (hr:r∈closure (connectedComponentIn (hyperbolicLocus d) c))
    (hb:ExactPeriodicPoint d r b n)(hPrim:IsPrimitiveRoot (cycleMultiplier d r b n) m):
    ∃ ζ:ℂ,‖ζ‖=1∧F ζ=r∧ζ^(d-1)=cycleMultiplier d r b n := by
  obtain ⟨ζ,hζ,hFζ⟩:=hImg.symm ▸ hr
  have hζle:‖ζ‖≤1:=mem_closedBall_zero_iff.1 hζ
  have hζ1:‖ζ‖=1:=by
    by_contra hne
    have hζin:ζ∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 (lt_of_le_of_ne hζle hne)
    have hrH:r∈hyperbolicLocus d:=by
      rw [←hFζ,hEq hζin]
      exact connectedComponentIn_subset _ _ (A.ψ_maps hζin)
    exact actual_satellite_root_not_hyperbolic hd hm hb hPrim hrH
  obtain ⟨z,hz,hμ⟩:=actual_closed_chart_multiplier_relation hd hc A hF hEq ζ hζ
  rw [hFζ] at hz hμ
  have hbμ:‖cycleMultiplier d r b n‖=1:=
    Complex.norm_eq_one_of_pow_eq_one hPrim.pow_eq_one (by omega)
  have hzμ:‖cycleMultiplier d r z n‖=1:=by rw [hμ,norm_pow,hζ1,one_pow]
  obtain ⟨i,hi⟩:=neutral_periodic_point_same_orbit hd hb hbμ.le hz hzμ.le
  have hShift:cycleMultiplier d r z n=cycleMultiplier d r b n:=by
    rw [←hi]
    exact cycleMultiplier_periodic_shift hb.periodic i
  exact ⟨ζ,hζ1,hFζ,hμ.symm.trans hShift⟩

end GeneralMultibrot.ActualNormalizedAttachmentMark

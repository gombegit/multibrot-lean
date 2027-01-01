/- Literal older physical loop cap contains both the tested new
multiplier clamp and the marked radial segment from the true child
root, by the independently established local normalized transfer. -/
module
public import GeneralMultibrot.ActualMixedCapMark
public import GeneralMultibrot.UnboundedActualLocalExpTransfer
public import GeneralMultibrot.UnboundedActualNormalizedParentTransfer
public import GeneralMultibrot.ActualOddClampMark
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedParameterChart GeneralMultibrot.UnboundedParentChildStrip
open GeneralMultibrot.ActualOddClampMark GeneralMultibrot.UnboundedChartCollarGlue
namespace GeneralMultibrot.ActualMixedCapTransport
set_option maxHeartbeats 1300000

theorem actual_mixed_cap_transport {ζ η:ℂ}(hζ:‖ζ‖=1){r e ε A b:ℝ}
    (hr:0<r)(he:0<e)(hε:0<ε)(hA:0<A)(hb:0≤b)
    {s:ℝ}(hs:0≤s)(hη:‖η-1‖≤b)(hR:s+b<r)(hCap:A*(s+b)≤ε/16)(hE:A*(s+b)<e/2)
    {J ΨP ΨC ΨLoop AP:ℂ→ℂ}
    (hJ:ContinuousOn J (ball 1 r))
    (hLocal:∀w∈ball (1:ℂ) r,ΨP (J w)=ΨC w∧‖J w-ζ‖≤A*‖w-1‖)
    (hΨP:AnalyticOnNhd ℂ ΨP (ball 0 (1+e)))(hPEq:EqOn ΨP AP (ball 0 1))
    (hΨLoop:AnalyticOnNhd ℂ ΨLoop (ball (0:ℂ) 1∪ball ζ ε))(hLoopEq:EqOn ΨLoop AP (ball 0 1)):
    ContinuousOn J (closedBall η s)∧
      (∀w∈closedBall η s,‖J w-ζ‖≤ε/16∧ΨLoop (J w)=ΨC w)∧
      ContinuousOn J (segment ℝ (1:ℂ) η)∧
      ∀w∈segment ℝ (1:ℂ) η,‖J w-ζ‖≤ε/16∧ΨLoop (J w)=ΨC w:=by
  have hSub:ball ζ (e/2)⊆ball (0:ℂ) (1+e):=by
    intro w hw
    rw [mem_ball_zero_iff]
    have h:=norm_add_le (w-ζ) ζ
    rw [sub_add_cancel,hζ] at h
    linarith [mem_ball_iff_norm.1 hw]
  have hAgree:=unit_center_disks_extension_agree hζ hζ (show 0<e/2 by positivity) hε
    (hΨP.mono hSub) (hΨLoop.mono subset_union_right)
    (hPEq.mono inter_subset_right) (hLoopEq.mono inter_subset_right)
  have hW(w:ℂ)(hw:‖w-1‖≤s+b):w∈ball (1:ℂ) r:=mem_ball_iff_norm.2 (hw.trans_lt hR)
  have hT(w:ℂ)(hw:‖w-1‖≤s+b):‖J w-ζ‖≤ε/16∧ΨLoop (J w)=ΨC w:=by
    have h:=hLocal w (hW w hw)
    have hBound:‖J w-ζ‖≤A*(s+b):=h.2.trans (mul_le_mul_of_nonneg_left hw hA.le)
    have h1:J w∈ball ζ (e/2):=mem_ball_iff_norm.2 (hBound.trans_lt hE)
    have h2:J w∈ball ζ ε:=mem_ball_iff_norm.2 (hBound.trans_lt (hCap.trans_lt (by linarith)))
    exact ⟨hBound.trans hCap,(hAgree ⟨h1,h2⟩).symm.trans h.1⟩
  have hClamp(w:ℂ)(hw:w∈closedBall η s):‖w-1‖≤s+b:=by
    have h:=norm_add_le (w-η) (η-1)
    rw [sub_add_sub_cancel] at h
    linarith [mem_closedBall_iff_norm.1 hw,hη]
  have hSegment:segment ℝ (1:ℂ) η⊆closedBall 1 b:=
    (convex_closedBall (1:ℂ) b).segment_subset (mem_closedBall_self hb) (mem_closedBall_iff_norm.2 hη)
  have hSeg(w:ℂ)(hw:w∈segment ℝ (1:ℂ) η):‖w-1‖≤s+b:=
    (mem_closedBall_iff_norm.1 (hSegment hw)).trans (by linarith)
  exact ⟨hJ.mono (fun w hw=>hW w (hClamp w hw)),fun w hw=>hT w (hClamp w hw),
    hJ.mono (fun w hw=>hW w (hSeg w hw)),fun w hw=>hT w (hSeg w hw)⟩

/-- Proper segment between distinct unit points is inside the unit
disk; endpoints are the only possible boundary points. -/
theorem actual_unit_segment_cases {η w:ℂ}(hη:‖η‖=1)(hNe:η≠1)
    (h:w∈segment ℝ (1:ℂ) η):w=1∨w=η∨w∈ball (0:ℂ) 1:=by
  obtain ⟨a,b,ha,hb,hab,rfl⟩:=h
  by_cases ha0:a=0
  · right;left
    have hb1:b=1:=by linarith
    rw [ha0,hb1,zero_smul,one_smul,zero_add]
  by_cases hb0:b=0
  · left
    have ha1:a=1:=by linarith
    rw [ha1,hb0,one_smul,zero_smul,add_zero]
  right;right
  have h1:(1:ℂ)∈closedBall (0:ℂ) 1:=by simp
  have h2:η∈closedBall (0:ℂ) 1:=mem_closedBall_zero_iff.2 hη.le
  have hh: a • (1:ℂ)+b • η∈interior (closedBall (0:ℂ) 1):=
    strictConvex_closedBall ℝ (0:ℂ) 1 h1 h2 hNe.symm (lt_of_le_of_ne ha (Ne.symm ha0)) (lt_of_le_of_ne hb (Ne.symm hb0)) hab
  rwa [interior_closedBall (0:ℂ) (by norm_num: (1:ℝ)≠0)] at hh
end GeneralMultibrot.ActualMixedCapTransport

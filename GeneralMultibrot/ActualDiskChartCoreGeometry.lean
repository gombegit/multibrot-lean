/- True Euclidean size and margin of a genuine Riemann chart
subdisk. The normalized constants depend on radii only. -/
module
public import GeneralMultibrot.ActualPhaseARoundReturnPower
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.ActualReturnDiskNormalForm
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_disk_chart_compact_subdisk_geometry {U:Set ℂ}{p:ℂ}(C:DiskCoordinates U p)
    {t T:ℝ}(ht:0≤t)(htT:t<T)(hT: T<1):
    let gap:=((T-t)/2)*((1-t)/(1+t)^3)/4
    (∀w:ℂ,‖w‖≤t →
      ball (C.φ w) (gap*‖deriv C.φ 0‖)⊆C.φ '' ball (0:ℂ) T)∧
      (∀w∈ball (0:ℂ) T,dist (C.φ w) p≤‖deriv C.φ 0‖/(1-T)^2):=by
  intro gap
  have hgap:0<gap:=by
    dsimp[gap]
    have h1:0<T-t:=sub_pos.2 htT
    have h2:0<1-t:=sub_pos.2 (htT.trans hT)
    positivity
  refine ⟨?_,?_⟩
  · intro w hw
    let r:=(T-t)/2
    have hr:0<r:=half_pos (sub_pos.2 htT)
    have hw1:‖w‖<1:=hw.trans_lt (htT.trans hT)
    have hSub:ball w r⊆ball (0:ℂ) T:=by
      intro z hz
      rw [mem_ball_zero_iff]
      have H:=norm_add_le (z-w) w
      rw [sub_add_cancel,←dist_eq_norm] at H
      dsimp[r] at hz
      linarith [mem_ball.1 hz]
    have hSub':ball (0:ℂ) T⊆ball (0:ℂ) 1:=ball_subset_ball hT.le
    have hC:=KoebeQuarter.quarter' hr (C.φd.mono (hSub.trans hSub'))
      (C.φb.injOn.mono (hSub.trans hSub'))
    have hD:= (UnboundedKoebeGrowth.distortion C.φd C.φb.injOn hw1).2
    have hl:‖deriv C.φ 0‖*(1-t)/(1+t)^3≤‖deriv C.φ w‖:=by
      refine (div_le_div₀ (by positivity) ?_ (by positivity) ?_).trans hD
      · exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      · exact pow_le_pow_left₀ (by positivity) (by linarith) 3
    have hRad:gap*‖deriv C.φ 0‖≤r*‖deriv C.φ w‖/4:=by
      have H:=mul_le_mul_of_nonneg_left hl hr.le
      have he:gap*‖deriv C.φ 0‖=r*(‖deriv C.φ 0‖*(1-t)/(1+t)^3)/4:=by dsimp[gap,r];ring
      rw [he]
      exact div_le_div_of_nonneg_right H (by norm_num)
    exact (ball_subset_ball hRad).trans (hC.trans (image_mono hSub))
  · intro w hw
    have hwN:‖w‖<T:=mem_ball_zero_iff.1 hw
    have H:=UnboundedKoebeGrowth.growth C.φd C.φb.injOn (hwN.trans hT)
    rw [C.φ0] at H
    rw [dist_eq_norm]
    refine H.trans (div_le_div₀ (by positivity)
      (mul_le_of_le_one_right (norm_nonneg _) (hwN.trans hT).le)
      (sq_pos_of_pos (sub_pos.2 hT)) ?_)
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2

end GeneralMultibrot.ActualCircleEnergySeparation

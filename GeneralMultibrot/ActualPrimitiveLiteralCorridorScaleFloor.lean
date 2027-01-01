/- A genuine original corridor frame cannot converge to an earlier
critical collision: its physical target is bounded by radius 8,
while its normalized conformal size is bounded below. The actual
polynomial normalization therefore has a fixed positive floor,
also when its model labels approach zero. -/
module
public import GeneralMultibrot.ActualPrimitiveCorridorFrameData
public import GeneralMultibrot.ActualGRLocalReturnShrink
public import Mathlib.Analysis.Complex.CauchyIntegral
@[expose] public section
open Set Metric Complex Filter Function Topology Polynomial
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
open GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualPrimitiveLiteralCorridorScaleFloor
set_option maxHeartbeats 2000000

theorem actual_literal_corridor_scale_floor {d p:ℕ}{Y:Set ℂ}{b B C ρ:ℝ}
    (T:CorridorFrame d Y b B C ρ){c α:ℂ}(R:MarkedReturnData d p c)
    (hV:T.L.V=(fun z:ℂ=>α*z) ''R.L.V)(hRoom:R.L.V⊆ball (0:ℂ) 8):
    b/16≤‖α‖:=by
  have hBound:∀w∈ball (0:ℂ) 1,‖T.L.target.φ w‖≤8*‖α‖:=by
    intro w hw
    have hv:T.L.target.φ w∈T.L.V:=T.L.target.φb.mapsTo hw
    obtain ⟨z,hz,he⟩ := (show T.L.V ⊆ (fun z:ℂ=>α*z) '' R.L.V from hV.le) hv
    rw[←he,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (mem_ball_zero_iff.1 (hRoom hz)).le (norm_nonneg α)
  have hSub:closure (ball (0:ℂ) (1/2))⊆ball (0:ℂ) 1:=by
    rw[closure_ball _ (by norm_num: (1/2:ℝ)≠0)]
    exact closedBall_subset_ball (by norm_num)
  have hDif:DiffContOnCl ℂ T.L.target.φ (ball (0:ℂ) (1/2)):=
    (T.L.target.φd.mono hSub).diffContOnCl
  have hDer:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (c:=(0:ℂ)) (R:=(1/2:ℝ)) (C:=8*‖α‖) (by norm_num) hDif
    (fun w hw=>hBound w (closedBall_subset_ball (by norm_num: (1/2:ℝ)<1) (sphere_subset_closedBall hw)))
  have hb:=T.gLo.trans hDer
  linarith

end GeneralMultibrot.ActualPrimitiveLiteralCorridorScaleFloor

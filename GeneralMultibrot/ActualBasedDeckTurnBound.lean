/- Uniform based displacement of the literal integer deck turn:
one checked near middle point and the genuine strip metric
suffice, even if the chosen base point is not itself on the
middle line. This bounds all finitely many possible d-ary
monodromy turns. -/
module
public import GeneralMultibrot.ActualEmbeddedRoundsStep
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2000000

theorem actual_based_deck_turn_bound {P Q:ℂ→ℂ}{h m C:ℝ}
    (hm:0<m)(hmh:m≤h)(L:ActualLiftedEnd P Q h)
    {w:ℂ}(hw:w∈S h)(hwi:w.im=h/2)(hNear:dd 0 (L.T' w)≤C)
    (n:ℤ):
    dd 0 (L.T' (L.T 0+n))≤2*C+π*|(n:ℝ)|/m:=by
  have hh:=hm.trans_le hmh
  have h0:(0:ℂ)∈ball 0 1:=by simp
  have hA:=L.maps h0
  have hAn:=add_mem hA n
  have hwn:=add_mem hw n
  have hwni:(w+(n:ℂ)).im=h/2:=by simpa using hwi
  have hDist:=actual_lifted_strip_translate_isometry hh L hA hw n
  rw[L.left _ h0] at hDist
  have hDmid:=actual_lifted_axis_distance_exact hh L hwi hwni
  have hRe:w.re-(w+(n:ℂ)).re= -(n:ℝ):=by simp
  rw[hRe,abs_neg] at hDmid
  have hMid:dd (L.T' w) (L.T' (w+n))≤π*|(n:ℝ)|/m:=by
    rw[hDmid]
    exact div_le_div_of_nonneg_left (by positivity) hm hmh
  have hD₁:=dd_tri (show ‖(0:ℂ)‖<1 by simp) (mem_ball_zero_iff.1 (L.maps' hw))
    (mem_ball_zero_iff.1 (L.maps' hwn))
  have hD₂:=dd_tri (show ‖(0:ℂ)‖<1 by simp) (mem_ball_zero_iff.1 (L.maps' hwn))
    (mem_ball_zero_iff.1 (L.maps' hAn))
  rw[dd_comm (L.T' (w+n)) (L.T' (L.T 0+n))] at hD₂
  linarith

theorem actual_based_deck_inverse_shift_bound {P Q:ℂ→ℂ}{h m C:ℝ}
    (hm:0<m)(hmh:m≤h)(L:ActualLiftedEnd P Q h)
    {w:ℂ}(hw:w∈S h)(hwi:w.im=h/2)(hNear:dd 0 (L.T' w)≤C)
    {G:ℂ→ℂ}(hG:DifferentiableOn ℂ G (ball 0 1))
    (hGm:MapsTo G (ball 0 1) (ball 0 1))(hG0:G 0=0)(n:ℤ):
    dd 0 (G (L.T' (L.T 0+n)))≤2*C+π*|(n:ℝ)|/m:=by
  have h0:(0:ℂ)∈ball 0 1:=by simp
  have H:=dd_map hG hGm (show ‖(0:ℂ)‖<1 by simp)
    (mem_ball_zero_iff.1 (L.maps' (add_mem (L.maps h0) n)))
  rw[hG0] at H
  exact H.trans (actual_based_deck_turn_bound hm hmh L hw hwi hNear n)

end GeneralMultibrot.ActualNormalizedFilledEnd

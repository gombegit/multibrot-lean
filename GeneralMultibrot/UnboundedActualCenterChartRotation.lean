/- Any actual attracting disk chart at the genuine superattracting
critical-value center differs from the chosen closed phase chart
by a true unit rotation. No arbitrary marking can enter. -/
module
public import GeneralMultibrot.CenterPhaseJordan
public import GeneralMultibrot.ActualBasinBlaschke
public import GeneralMultibrot.CenterBasinChart
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualCenterChartRotation
open CenterPhaseJordan CenterBasinChart
set_option maxHeartbeats 1800000

theorem actual_chart_rotation {U:Set ℂ} {a:ℂ}
    (D:BasinDisc U a) (H:ClosedPhaseChart U a):
    ∃ e:ℂ,‖e‖=1∧∀ z∈ball (0:ℂ) 1,H.H z=D.ψ (e*z) := by
  let T:ℂ→ℂ:=D.φ ∘ H.H
  have hTh:DifferentiableOn ℂ T (ball 0 1):=D.normφ.differentiableOn.comp H.holo H.bijInner.mapsTo
  have hTbij:BijOn T (ball 0 1) (ball 0 1):=D.normφ.bijOn.comp H.bijInner
  have hT0:T 0=0:=by change D.φ (H.H 0)=0;rw [H.base,D.normφ.map_base]
  obtain ⟨e,he⟩:=TauCeti.exists_eqOn_const_mul_of_image_eq_ball_of_apply_eq_zero
    isOpen_ball differentiableOn_id hTh injective_id.injOn hTbij.injOn (by simp)
    hTbij.image_eq (mem_ball_self one_pos) rfl hT0
  refine ⟨e,Circle.norm_coe e,?_⟩
  intro z hz
  have hh:T z=(e:ℂ)*z:=he hz
  rw [←hh]
  exact (D.inv.2 (H.bijInner.mapsTo hz)).symm

end GeneralMultibrot.UnboundedActualCenterChartRotation

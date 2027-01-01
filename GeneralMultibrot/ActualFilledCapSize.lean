/- The genuine filled cap in a normalized disk has both uniform
inner containment from bounded peripheral width and uniform positive
diameter from the complementary upper bound for annular height.
No boundary extension of the compact cap is used. -/
module
public import GeneralMultibrot.ActualNormalizedRingDiameter
public import GeneralMultibrot.ActualDiskCutRadius
public import GeneralMultibrot.ActualAnnularEquilibriumEnergy
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped Real ENNReal
open GeneralMultibrot
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualAnalyticRingLevel
open GeneralMultibrot.ActualAnnularEquilibriumEnergy
namespace GeneralMultibrot.ActualCircleEnergySeparation
set_option maxHeartbeats 1500000

theorem actual_filled_cap_inner_radius {D K:Set ℂ}(hD:IsOpen D)(hDb:IsBounded D)
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKD:K⊆D){p:ℂ}(hp:p∈K)
    (A:RingCoordinates D K)(C:DiskCoordinates D p)
    {B L:ℝ}(hB:0<B)(hW:A.h⁻¹≤B)(hL0:0≤L)
    (hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    ∀z∈K,‖C.ψ z‖≤1/(1+Real.exp (-(2*π*(16*L^2*B)+1))):=by
  obtain ⟨M⟩:=marked_ring_height_exists hD hK hKD A
  let u:=smoothCut M
  let Z:=tsupport u
  have hZ:IsCompact Z:=smoothCut_compact M hDb
  have hZD:Z⊆D:=smoothCut_support_inside M
  have hSupp:Function.support u⊆Z:=subset_closure
  have hEnergy:=actual_annular_cut_energy M hL0 hL
  have hB':16*L^2/A.h≤16*L^2*B:=by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hW (by positivity)
  have hEnergy':(∫⁻z,ENNReal.ofReal (‖CanonicalGauss.W u z‖^2))≤ENNReal.ofReal (16*L^2*B):=
    hEnergy.trans (ENNReal.ofReal_le_ofReal hB')
  exact actual_disk_cutoff_compact_radius C hZ hZD hKc hKD hp (smoothCut_contDiff M)
    hSupp (fun z hz=>smoothCut_one M (by rw [M.low z hz];norm_num)) (by positivity) hEnergy'

theorem actual_normalized_filled_cap_size {K:Set ℂ}(hK:IsCompact K)
    (hKc:IsPreconnected K)(hKn:K.Nontrivial)(hKD:K⊆ball (0:ℂ) 1)
    (h0:(0:ℂ)∈K)(A:RingCoordinates (ball (0:ℂ) 1) K)
    {B H L:ℝ}(hB:0<B)(hW:A.h⁻¹≤B)(hH:A.h≤H)(hL0:0≤L)
    (hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    Real.exp (-(2*π*H))≤Metric.diam K∧
    K⊆closedBall (0:ℂ) (1/(1+Real.exp (-(2*π*(16*L^2*B)+1)))):=by
  have hLow:=actual_normalized_ring_diameter_lower hK hKn A h0
  have hLow':Real.exp (-(2*π*H))≤Metric.diam K:=
    (Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hH (show 0≤2*π by positivity)])).trans hLow
  let C:DiskCoordinates (ball (0:ℂ) 1) 0:=
    ⟨id,id,by fun_prop,by fun_prop,
      ⟨mapsTo_id _,injOn_id _,surjOn_id _⟩,⟨mapsTo_id _,injOn_id _,surjOn_id _⟩,
      fun _ _=>rfl,fun _ _=>rfl,rfl,rfl⟩
  have Hinner:=actual_filled_cap_inner_radius isOpen_ball isBounded_ball hK hKc hKD h0 A C hB hW hL0 hL
  exact ⟨hLow',fun z hz=>mem_closedBall_zero_iff.2 (Hinner z hz)⟩

end GeneralMultibrot.ActualCircleEnergySeparation

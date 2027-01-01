/- SPDX-License-Identifier: Apache-2.0
Exact physical conversion between critical-centered and fixed-center
closed disks. The degree-independent correction map is a true disk
automorphism; boundary return is derived by density from the exact
open physical conjugacy, not postulated. -/
module
public import GeneralMultibrot.SatelliteCriticalClosedChart
public import GeneralMultibrot.SatelliteStageCMarkControls
public import GeneralMultibrot.SatelliteBoundaryReturn
public import GeneralMultibrot.SatelliteFarReturnQuantitative

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.SatelliteTwoCoords GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.SatelliteNormalizedHalfPlaneModel GeneralMultibrot.SatelliteNegativeMarkQuantitative
open GeneralMultibrot.SatelliteStageCMarkControls GeneralMultibrot.SatelliteBoundaryReturn
open GeneralMultibrot.SatelliteDiskReturnFarAnalytic GeneralMultibrot.SatelliteActualParentReturn
open GeneralMultibrot.SatelliteFarReturnQuantitative GeneralMultibrot.SatelliteComplexDiskNormalization
open GeneralMultibrot.LittleCycleDynamics
namespace GeneralMultibrot.SatelliteFixedClosedChart
noncomputable section
set_option maxHeartbeats 1800000

lemma stageChi_closed {q:ℝ} (hq:0<q) (hQ:q≤1):
    MapsTo (stageChi q) (closedBall (0:ℂ) 1) (closedBall 0 1):=by
  intro w hw
  exact mem_closedBall_zero_iff.2 (GeneralMultibrot.ActualMotionQuasisymmetry.norm_chi_le hq hQ (mem_closedBall_zero_iff.1 hw))

lemma stageChi_open {q:ℝ} (hq:0<q) (hQ:q≤1):
    MapsTo (stageChi q) (ball (0:ℂ) 1) (ball 0 1):=by
  intro w hw
  have hwN:=mem_ball_zero_iff.1 hw
  have hN:=GeneralMultibrot.ActualMotionQuasisymmetry.norm_chi_le hq hQ hwN.le
  apply mem_ball_zero_iff.2
  apply lt_of_le_of_ne hN
  intro h
  have hh:=GeneralMultibrot.ActualMotionQuasisymmetry.norm_chi_eq hq hQ h
  rw [GeneralMultibrot.ActualMotionQuasisymmetry.chi_chi hq hQ hwN.le] at hh
  exact hwN.ne hh

lemma stageChi_closed_bij {q:ℝ} (hq:0<q) (hQ:q≤1):
    BijOn (stageChi q) (closedBall (0:ℂ) 1) (closedBall 0 1):=by
  refine ⟨stageChi_closed hq hQ,?_,?_⟩
  · intro u hu v hv h
    have h' := congrArg (stageChi q) h
    change GeneralMultibrot.ActualMotionQuasisymmetry.chi q (GeneralMultibrot.ActualMotionQuasisymmetry.chi q u)=GeneralMultibrot.ActualMotionQuasisymmetry.chi q (GeneralMultibrot.ActualMotionQuasisymmetry.chi q v) at h'
    rwa [GeneralMultibrot.ActualMotionQuasisymmetry.chi_chi hq hQ (mem_closedBall_zero_iff.1 hu),
      GeneralMultibrot.ActualMotionQuasisymmetry.chi_chi hq hQ (mem_closedBall_zero_iff.1 hv)] at h'
  · intro v hv
    exact ⟨stageChi q v,stageChi_closed hq hQ hv,GeneralMultibrot.ActualMotionQuasisymmetry.chi_chi hq hQ (mem_closedBall_zero_iff.1 hv)⟩

lemma stageChi_open_bij {q:ℝ} (hq:0<q) (hQ:q≤1):
    BijOn (stageChi q) (ball (0:ℂ) 1) (ball 0 1):=by
  refine ⟨stageChi_open hq hQ,(stageChi_closed_bij hq hQ).injOn.mono ball_subset_closedBall,?_⟩
  intro v hv
  exact ⟨stageChi q v,stageChi_open hq hQ hv,GeneralMultibrot.ActualMotionQuasisymmetry.chi_chi hq hQ (mem_ball_zero_iff.1 hv).le⟩

lemma stageChi_joint_cont {q:ℝ} (hq:0<q) (hQ:q≤1) {w:ℂ} (hw:‖w‖≤1):
    ContinuousAt (fun p:ℝ × ℂ=>stageChi p.1 p.2) (q,w):=by
  have hD:=GeneralMultibrot.ActualMotionQuasisymmetry.chi_den_ne hq hQ hw
  unfold stageChi GeneralMultibrot.ActualMotionQuasisymmetry.chi
  fun_prop (disch := exact hD)

lemma stageChi_holo {q:ℝ} (hq:0<q) (hQ:q≤1):
    DifferentiableOn ℂ (stageChi q) (ball 0 1):=by
  intro w hw
  have hD:=GeneralMultibrot.ActualMotionQuasisymmetry.chi_den_ne hq hQ (mem_ball_zero_iff.1 hw).le
  unfold stageChi GeneralMultibrot.ActualMotionQuasisymmetry.chi
  fun_prop (disch := exact hD)

lemma stageChi_fromHalfPlane {q:ℝ} (hq:0<q) (hQ:q<1) {v:ℂ} (hv:v∈Hp):
    stageChi q (fromHalfPlane (radius q) v)=SatelliteTwoCoords.chi v := by
  have ht:=radius_in q hq hQ
  have hvM:(scaleWidth (radius q):ℂ)*v∈Hp:=by
    change 0<((scaleWidth (radius q):ℂ)*v).im
    simpa [mul_im] using mul_pos (scaleWidth_pos ht.1.le ht.2) hv
  rw [stageChi_eq_coord hq]
  exact critical_ratio_fromHalfPlane ht.1.le ht.2 (add_I_ne hv) (add_I_ne hvM)

theorem actual_fixed_closed_of_critical {q:ℝ} (hq:0<q) (hQ:q<1)
    {Φ Ξ:ℂ→ℂ} {U:Set ℂ}
    (hXi:GeneralMultibrot.ActualMotionQuasisymmetry.JordanChart Ξ)
    (hBi:BijOn Ξ (closedBall 0 1) (closure U))
    (hBo:BijOn Ξ (ball 0 1) U)
    (hEq:∀ v∈Hp, Ξ (SatelliteTwoCoords.chi v)=Φ v):
    let Ψ:=Ξ∘stageChi q
    GeneralMultibrot.ActualMotionQuasisymmetry.JordanChart Ψ ∧
    BijOn Ψ (closedBall 0 1) (closure U) ∧ BijOn Ψ (ball 0 1) U ∧
    EqOn Ψ (Φ∘toHalfPlane (radius q)) (ball 0 1) ∧
    ∀ v∈Hp,Φ v=Ψ (stageChi q (SatelliteTwoCoords.chi v)) := by
  have ht:=radius_in q hq hQ
  have hC : ContinuousOn (stageChi q) (closedBall (0:ℂ) 1):=by
    intro w hw
    exact ((stageChi_joint_cont hq hQ.le (mem_closedBall_zero_iff.1 hw)).comp
      (f:=fun w:ℂ=>(q,w)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hBC:=stageChi_closed_bij hq hQ.le
  have hBO:=stageChi_open_bij hq hQ.le
  refine ⟨⟨hXi.cont.comp hC hBC.mapsTo,hXi.inj.comp hBC.injOn hBC.mapsTo,
      hXi.diff.comp (stageChi_holo hq hQ.le) hBO.mapsTo⟩,
      hBi.comp hBC,hBo.comp hBO,?_,?_⟩
  · intro w hw
    have hv:=width_to_half_maps ht.1.le ht.2 hw
    have h:=stageChi_fromHalfPlane hq hQ hv
    rw [width_from_to ht.1.le ht.2 hw] at h
    change Ξ (stageChi q w)=Φ (toHalfPlane (radius q) w)
    rw [h,hEq _ hv]
  · intro v hv
    change Φ v=Ξ (GeneralMultibrot.ActualMotionQuasisymmetry.chi q (GeneralMultibrot.ActualMotionQuasisymmetry.chi q (SatelliteTwoCoords.chi v)))
    rw [GeneralMultibrot.ActualMotionQuasisymmetry.chi_chi hq hQ.le (mem_ball_zero_iff.1 (chi_mem hv)).le,hEq _ hv]

lemma diskPhase_closed_maps {d:ℕ}(hd:0<d){ξ:ℂ}(hξ:‖ξ‖=1){t:ℝ}(ht:0≤t)(ht':t<1):
    MapsTo (diskPhase d ξ t) (closedBall (0:ℂ) 1) (closedBall 0 1):=by
  intro w hw
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hw) with h|h
  · exact ball_subset_closedBall (diskPhase_maps hd hξ ht ht' (mem_ball_zero_iff.2 h))
  · exact mem_closedBall_zero_iff.2 (diskPhase_unit hd hξ ht ht' h).le

lemma diskPhase_closed_cont {d:ℕ}(hd:0<d){ξ:ℂ}(hξ:‖ξ‖=1){t:ℝ}(ht:0≤t)(ht':t<1):
    ContinuousOn (diskPhase d ξ t) (closedBall (0:ℂ) 1):=by
  intro w hw
  have hT:‖(t:ℂ)‖<1:=by rw [norm_real,Real.norm_of_nonneg ht];exact ht'
  have hA:=norm_ne_prod_one hT (mem_closedBall_zero_iff.1 hw)
  have hR:=ratio_norm_le_one ht ht'.le (mem_closedBall_zero_iff.1 hw)
  have hTd:‖(t:ℂ)^d‖<1:=by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) hT hd.ne'
  have hRd:‖(ratio (t:ℂ) w)^d‖≤1:=by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hR
  have hD:=norm_ne_prod_one hTd hRd
  have hf:ContinuousAt (diskPhase d ξ t) w:=by
    change ContinuousAt (fun z:ℂ=>ξ*(((t:ℂ)^d-(ratio (t:ℂ) z)^d)/(1-(t:ℂ)^d*(ratio (t:ℂ) z)^d))) w
    unfold ratio at *
    fun_prop (disch := assumption)
  exact hf.continuousWithinAt

theorem actual_boundary_return {d n:ℕ}(hd:2≤d){c ξ:ℂ}(hξ:‖ξ‖=1)
    {q:ℝ}(hq:0<q)(hQ:q<1){Φ Ψ:ℂ→ℂ}
    (hJ:GeneralMultibrot.ActualMotionQuasisymmetry.JordanChart Ψ)
    (hEq:EqOn Ψ (Φ∘toHalfPlane (radius q)) (ball 0 1))
    (hRet:∀ v∈Hp,(criticalIter d c)^[n] (Φ v)=Φ (normalizedReturn d ξ (radius q) v)):
    ∀ w∈closedBall (0:ℂ) 1,
      (criticalIter d c)^[n] (Ψ w)=Ψ (diskPhase d ξ (radius q) w) := by
  have ht:=radius_in q hq hQ
  let B:=diskPhase d ξ (radius q)
  have hBo:=diskPhase_maps (by omega:0<d) hξ ht.1.le ht.2
  have hBC:=diskPhase_closed_maps (by omega:0<d) hξ ht.1.le ht.2
  have hL:EqOn (fun w=>(criticalIter d c)^[n] (Ψ w)) (fun w=>Ψ (B w)) (ball 0 1) := by
    intro w hw
    change (criticalIter d c)^[n] (Ψ w)=Ψ (B w)
    rw [hEq hw,hEq (hBo hw)]
    change (criticalIter d c)^[n] (Φ (toHalfPlane (radius q) w))=Φ (toHalfPlane (radius q) (B w))
    rw [hRet _ (width_to_half_maps ht.1.le ht.2 hw)]
    unfold normalizedReturn
    rw [width_from_to ht.1.le ht.2 hw]
    rfl
  exact hL.of_subset_closure ((iterate_holo d c n).continuous.comp_continuousOn hJ.cont)
    (hJ.cont.comp (diskPhase_closed_cont (by omega) hξ ht.1.le ht.2) hBC)
    ball_subset_closedBall (by rw [closure_ball _ one_ne_zero])

end
end GeneralMultibrot.SatelliteFixedClosedChart

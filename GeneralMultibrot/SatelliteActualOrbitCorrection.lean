/- SPDX-License-Identifier: Apache-2.0
Actual polynomial orbit/normalized disk correction correspondence.
The complete finite marked orbit is evaluated physically, not replaced
by its scalar or limiting root-coordinate model. -/
module
public import GeneralMultibrot.SatelliteActualAttractingModel
public import GeneralMultibrot.SatelliteFinalMarkQuantitative

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.SatelliteTwoCoords GeneralMultibrot.SatelliteNormalizedHalfPlaneModel
open GeneralMultibrot.SatelliteActualAttractingModel GeneralMultibrot.SatelliteActualParentReturn
open GeneralMultibrot.SatelliteNegativeMarkQuantitative GeneralMultibrot.SatelliteFinalMarkQuantitative
namespace GeneralMultibrot.SatelliteActualOrbitCorrection
noncomputable section
open scoped Classical
set_option maxHeartbeats 1300000

lemma coord_physical {q : ℝ} (hq : 0<q) (hq' : q<1) {w : ℂ} (hw : w∈ball (0:ℂ) 1) :
    coord q w=chi (toHalfPlane (radius q) w) := by
  have ht := radius_in q hq hq'
  have hz := width_to_half_maps ht.1.le ht.2 hw
  have hz' : (scaleWidth (radius q):ℂ)*toHalfPlane (radius q) w∈Hp := by
    change 0<((scaleWidth (radius q):ℂ)*toHalfPlane (radius q) w).im
    simpa [mul_im] using mul_pos (scaleWidth_pos ht.1.le ht.2) hz
  have h := critical_ratio_fromHalfPlane ht.1.le ht.2 (add_I_ne hz) (add_I_ne hz')
  rw [width_from_to ht.1.le ht.2 hw] at h
  exact h

theorem actual_orbit_marks {d p : ℕ} (hd : 2≤d) {ξ c : ℂ} (hξ : ‖ξ‖=1)
    {q : ℝ} (hq : 0<q) (hq' : q<1) {Φ : ℂ→ℂ}
    (hΦ0:Φ I=0)
    (hConj:∀ z∈Hp,(criticalIter d c)^[p] (Φ z)=Φ (normalizedReturn d ξ (radius q) z)) :
    ∀ j:ℕ,((criticalIter d c)^[p])^[j] 0=Φ (toHalfPlane (radius q) (marks d ξ q j)) ∧
      coord q (marks d ξ q j)=chi (toHalfPlane (radius q) (marks d ξ q j)) := by
  let t:=radius q
  let G:=normalizedReturn d ξ t
  let F:=(criticalIter d c)^[p]
  have ht:=radius_in q hq hq'
  have hG:=normalizedReturn_maps (by omega : 0<d) hξ ht.1.le ht.2
  have hF (j:ℕ) : F^[j] (Φ I)=Φ (G^[j] I) := by
    induction j with
    | zero=>rfl
    | succ j ih=>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
      exact hConj _ (hG.iterate j I_mem)
  intro j
  have h:=hF j
  rw [hΦ0,normalized_iter_disk (by omega) hξ ht.1.le ht.2 I_mem j,fromHalfPlane_I ht.1.le] at h
  refine ⟨h,coord_physical hq hq' ?_⟩
  exact (diskPhase_maps (by omega) hξ ht.1.le ht.2).iterate j
    (by rw [mem_ball_zero_iff,norm_real,Real.norm_of_nonneg ht.1.le];exact ht.2)

theorem actual_negative_correction_marks {d p k : ℕ} (hd : 2≤d) (hk : 2≤k)
    {ξ c : ℂ} (hξ : IsPrimitiveRoot ξ k) {q : ℝ} (hq : 0<q)
    (hs : q*(d:ℝ)^3*(k:ℝ)^2≤1/10000) {Φ : ℂ→ℂ}
    (hΦ0:Φ I=0)
    (hConj:∀ z∈Hp,(criticalIter d c)^[p] (Φ z)=Φ (normalizedReturn d ξ (radius q) z)) :
    (∀ j:ℕ,((criticalIter d c)^[p])^[j] 0=Φ (toHalfPlane (radius q) (marks d ξ q j))) ∧
    (∀ j:ℕ,0<j→j<k→‖chi (toHalfPlane (radius q) (marks d ξ q j))-1‖≤2*(k:ℝ)*q) ∧
    1/(4*((d:ℝ)+1))≤(chi (toHalfPlane (radius q) (marks d ξ q k))).re ∧
    ‖chi (toHalfPlane (radius q) (marks d ξ q k))‖≤1-1/(2*((d:ℝ)+1)) := by
  have hGeo := actual_negative_mark_geometry hd hk hξ hq hs
  have hq' : q<1 := by
    have hkR : (2:ℝ)≤k := by exact_mod_cast hk
    have h := hGeo.2.2.2.2
    have h' := mul_le_mul_of_nonneg_right hkR hq.le
    nlinarith
  have hMarks := actual_orbit_marks (d:=d) (p:=p) hd (hξ.norm'_eq_one (by omega)) hq hq' hΦ0 hConj
  refine ⟨fun j=>(hMarks j).1,fun j hj hjk=>?_,?_,?_⟩
  · rw [←(hMarks j).2];exact hGeo.1 j hj hjk
  · rw [←(hMarks k).2];exact hGeo.2.2.1
  · rw [←(hMarks k).2];exact hGeo.2.2.2.1

end
end GeneralMultibrot.SatelliteActualOrbitCorrection

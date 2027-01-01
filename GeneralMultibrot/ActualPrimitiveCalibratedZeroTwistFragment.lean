/- Calibrate the actual QC outer fragment against the small
canonical logarithm on a literal compact round annulus. The
checked two-end collar calibration extends it by identity,
with exactly zero lifted twist on the inner open cap. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualAKLSLogCollarCalibration
public import GeneralMultibrot.ActualPrimitiveCalibratedLogCore
public import GeneralMultibrot.ActualPrimitiveZeroTwistExteriorLift
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualAKLSLogCollarCalibration
open GeneralMultibrot.CanonicalWinding
open GeneralMultibrot.ActualPrimitiveZeroTwistExteriorLift
namespace GeneralMultibrot.ActualPrimitiveCalibratedZeroTwistFragment
set_option maxHeartbeats 5500000

/-- A genuine global QC round map and specified small log on
the compact annulus determine an exact calibrated fragment,
zero on both open end collars in physical and logarithmic
coordinates. -/
theorem actual_calibrated_zero_twist_fragment
    {H:ℂ→ℂ}{β:BeltramiCoeff}(hH:IsQCAnalytic H β)(hH0:H 0=0)
    {r a b R:ℝ}(hr:1<r)(hra:r<a)(hab:a<b)(hbR:b<R)
    (hHK:∀ w:ℂ, a ≤ ‖w‖ → ‖w‖ ≤ b → r < ‖H w‖ ∧ ‖H w‖ < R)
    {L:ℂ→ℂ}(hL:ContinuousOn L {w:ℂ|a≤‖w‖∧‖w‖≤b})
    (hLog:∀ w:ℂ, a ≤ ‖w‖ → ‖w‖ ≤ b → Complex.exp (L w)=H w/w):
    ∃M_H:ℂ→ℂ,Continuous M_H∧(∀z,Complex.exp (M_H z)=H (Complex.exp z))∧
      (∀z:ℂ,a≤‖Complex.exp z‖ → ‖Complex.exp z‖≤ b → M_H z=z+L (Complex.exp z))∧
      ∃G:ℂ→ℂ,∃γ:BeltramiCoeff,IsQCAnalytic G γ∧G 0=0∧
      ∃M:ℂ→ℂ,Continuous M∧(∀z,Complex.exp (M z)=G (Complex.exp z))∧
      (∀w:ℂ,a≤‖w‖ → ‖w‖≤ b → G w=H w)∧
      (∀z:ℂ,a≤‖Complex.exp z‖ → ‖Complex.exp z‖≤ b → M z=z+L (Complex.exp z))∧
      ∃r' R':ℝ,r<r'∧R'<R∧
        (∀w:ℂ,‖w‖≤ r' ∨ R' ≤ ‖w‖ → G w=w)∧
        ∀z:ℂ,‖Complex.exp z‖≤ r' ∨ R' ≤ ‖Complex.exp z‖ → M z=z:=by
  have hr0:0<r:=zero_lt_one.trans hr
  have ha0:0<a:=hr0.trans hra
  have hb0:0<b:=ha0.trans hab
  let K: Set ℂ:={w|a≤‖w‖∧‖w‖≤b}
  have hK:IsCompact K:=by
    have he:K=closedBall (0:ℂ) b∩{w|a≤‖w‖}:=by ext w;simp[K,mem_closedBall_zero_iff,and_comm]
    rw[he]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hKn:K.Nonempty:=⟨(a:ℂ),by simp[K,abs_of_pos ha0,hab.le]⟩
  have hHne (w:ℂ)(hw:w≠0):H w≠0:=by
    intro h
    exact hw (hH.1.1.injective (h.trans hH0.symm))
  obtain ⟨M,hM,hME,hMMatch⟩:=
    actual_marked_global_annular_log hH.1.1.continuous hHne ha0 hab hL hLog
  obtain ⟨G,γ,hG,hG0,M',hM',hME',⟨V,hV,hKV,hGV,hMV⟩,r',R',hr',hR',hId,hLiftId⟩:=
    actual_round_annulus_QC_fragment_calibrated hH hH0 hM hME hr0
      (hra.trans (hab.trans hbR)) hK hKn
      (fun w hw=>⟨hra.trans_le hw.1,hw.2.trans_lt hbR⟩) (fun w hw=>hHK _ hw.1 hw.2)
  refine ⟨M,hM,hME,hMMatch,
    G,γ,hG,hG0,M',hM',hME',?_,?_,r',R',hr',hR',hId,hLiftId⟩
  · intro w hw₁ hw₂
    exact hGV (hKV ⟨hw₁,hw₂⟩)
  · intro z hz₁ hz₂
    have hzK:Complex.exp z∈K:=⟨hz₁,hz₂⟩
    exact (hMV z (hKV hzK)).trans (hMMatch z hz₁ hz₂)


end GeneralMultibrot.ActualPrimitiveCalibratedZeroTwistFragment

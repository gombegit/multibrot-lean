/- The normalized limit is the exact physical starting postcritical
point, including at the parabolic root, not only its scalar limit. -/
module
public import GeneralMultibrot.ActualRootCommonLogMarks
public import GeneralMultibrot.SatelliteActualRootModel
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.SatelliteTwoCoords
open GeneralMultibrot.SatelliteNegativeMarkQuantitative GeneralMultibrot.SatelliteNormalizedHalfPlaneModel
open GeneralMultibrot.ActualMotionQuasisymmetry.RootArmMix
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1800000

lemma rootW_cinv {d:ℕ}(hd:2≤d) : cinv (rootW d 0)=rootHalfPlaneModel d I:=by
  rw [rootW_initial]
  have hD:(d:ℂ)+1≠0:=by
    exact_mod_cast (show (d:ℝ)+1≠0 by positivity)
  have hPow:(I+I)^d≠0:=pow_ne_zero _ (by
    rw [show I+I=2*I by ring];exact mul_ne_zero two_ne_zero I_ne_zero)
  unfold cinv rootHalfPlaneModel
  rw [sub_self,zero_pow (show d≠0 by omega),add_zero,sub_zero,mul_div_cancel_right₀ _ hPow]
  push_cast [Nat.cast_sub (show 1≤d by omega)]
  have hden:1-((d:ℂ)-1)/((d:ℂ)+1)≠0:=by
    have hh:1-((d:ℂ)-1)/((d:ℂ)+1)=2/((d:ℂ)+1):=by field_simp [hD];ring
    rw [hh]; exact div_ne_zero two_ne_zero hD
  field_simp [hD,hden]
  ring

theorem actual_root_corrected_start {d n:ℕ}(hd:2≤d){c:ℂ}{Φ:ℂ→ℂ}
    (hΦ0:Φ I=0)(hConj:∀ z∈Hp,(criticalIter d c)^[n] (Φ z)=Φ (rootHalfPlaneModel d z)):
    Φ (cinv (rootW d 0))=orbitPoint d c 0 n:=by
  rw [rootW_cinv hd,←hConj I (by simp [Hp]),hΦ0]
  rfl

end GeneralMultibrot.ActualMotionQuasisymmetry

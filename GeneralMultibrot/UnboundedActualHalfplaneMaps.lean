/- Actual lifted holomorphic disk maps and actual lifted internal
arms in the common half-plane metric of the admissible paths. -/
module
public import GeneralMultibrot.UnboundedActualAdmissiblePull
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real UpperHalfPlane ENNReal
open GeneralMultibrot.UnboundedFiniteOrbitArea
open GeneralMultibrot.UnboundedShortenDiskAdapter
open GeneralMultibrot.UnboundedShorten
open GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.UnboundedActualArmHalfplane
open GeneralMultibrot.UnboundedActualCenterNetLift GeneralMultibrot.UnboundedActualRayPairEnd
open GeneralMultibrot.UnboundedActualPairPath
namespace GeneralMultibrot.UnboundedActualHalfplaneMaps
set_option maxHeartbeats 1800000
variable [Deg:DynamicsDegree]

lemma dd_toHp {u v:ℂ} (hu:‖u‖<1) (hv:‖v‖<1):
    dist (toHp u) (toHp v)=dd u v:=by
  rw [←dd_ycay UpperHalfPlane.I,toHp_ycay u hu,toHp_ycay v hv]

/-- Actual disk holomorphic map conjugated to the common half-plane. -/
def hpLift (F:ℂ→ℂ) (z:ℍ):ℍ:=toHp (F (ycay UpperHalfPlane.I z))

lemma hpLift_ycay {F:ℂ→ℂ} (hFm:MapsTo F (ball (0:ℂ) 1) (ball 0 1)) (z:ℍ):
    ycay UpperHalfPlane.I (hpLift F z)=F (ycay UpperHalfPlane.I z):=
  toHp_ycay _ (mem_ball1.1 (hFm (mem_ball1.2 (norm_ycay_lt _ _))))

lemma hpLift_dist_le {F:ℂ→ℂ} (hFd:DifferentiableOn ℂ F (ball 0 1))
    (hFm:MapsTo F (ball (0:ℂ) 1) (ball 0 1)) (z w:ℍ):dist (hpLift F z) (hpLift F w)≤dist z w:=by
  have hz:=norm_ycay_lt UpperHalfPlane.I z
  have hw:=norm_ycay_lt UpperHalfPlane.I w
  unfold hpLift
  rw [dd_toHp (mem_ball1.1 (hFm (mem_ball1.2 hz))) (mem_ball1.1 (hFm (mem_ball1.2 hw))),←dd_ycay UpperHalfPlane.I z w]
  exact dd_map hFd hFm hz hw

lemma hpLift_cont {F:ℂ→ℂ} (hFd:DifferentiableOn ℂ F (ball 0 1))
    (hFm:MapsTo F (ball (0:ℂ) 1) (ball 0 1)):Continuous (hpLift F):=
  (LipschitzWith.of_dist_le_mul (K:=1) (by simpa using hpLift_dist_le hFd hFm)).continuous

def hpArm (A:ℂ→ℂ) (z:ℍ):ℍ:=toHp (A (logHp z))

lemma hpArm_ycay {A:ℂ→ℂ} (hAm:∀ y∈H,‖A y‖<1) (z:ℍ):
    ycay UpperHalfPlane.I (hpArm A z)=A (logHp z):=toHp_ycay _ (hAm _ (logHp_H z.im_pos))

lemma hpArm_dist_le {A:ℂ→ℂ} (hAd:DifferentiableOn ℂ A {y|0<y.re})
    (hAm:∀y∈H,‖A y‖<1) (z w:ℍ):dist (hpArm A z) (hpArm A w)≤dist z w:=by
  unfold hpArm
  rw [dd_toHp (hAm _ (logHp_H z.im_pos)) (hAm _ (logHp_H w.im_pos))]
  exact dd_arm_log hAd hAm z w

lemma hpArm_cont {A:ℂ→ℂ} (hAd:DifferentiableOn ℂ A {y|0<y.re}) (hAm:∀y∈H,‖A y‖<1):
    Continuous (hpArm A):=(LipschitzWith.of_dist_le_mul (K:=1) (by simpa using hpArm_dist_le hAd hAm)).continuous

lemma logHp_pt (α t:ℝ) (ht:0<t):
    logHp (pt α t:ℂ)=((2*π*t:ℝ):ℂ)+angleLog α:=by
  have he:pt α t=phasePt α t ht:=by
    apply UpperHalfPlane.ext
    rw [pt_coe ht]
    change (⟨α,t⟩:ℂ)=(α:ℂ)+(t:ℂ)*I
    apply Complex.ext <;> simp
  rw [he,logHp_phasePt]

lemma arm_start_H (α t:ℝ) (ht:0≤t):((t:ℂ)+angleLog α)∈H:=by
  change 0≤((t:ℂ)+angleLog α).re
  rwa [add_re,ofReal_re,angleLog_re,add_zero]

lemma hpArm_start (A:ℂ→ℂ) (α:ℝ):
    hpArm A (pt α (Real.log 2/(2*π)))=toHp (A ((Real.log 2:ℂ)+angleLog α)):=by
  unfold hpArm
  rw [logHp_pt _ _ armMidHeight_pos,show 2*π*(Real.log 2/(2*π))=Real.log 2 by field_simp]

end GeneralMultibrot.UnboundedActualHalfplaneMaps

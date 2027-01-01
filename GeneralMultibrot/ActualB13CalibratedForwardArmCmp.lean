/- Once the genuine normalized finite rank comparison has
ONE common integer calibration of its real lower marks, every
actual forward arm is transported in its fixed-end class.
The full d^j unwrapped angular label is retained; the exact
same integer correction is made on both physical sides. -/
module
public import GeneralMultibrot.ActualB13HighArmForward
public import GeneralMultibrot.ActualB13HighArmIntegerTurns
public import GeneralMultibrot.ActualB13HighArmBaseChange
public import GeneralMultibrot.ActualCoLandingPeriod
@[expose] public section
noncomputable section
open Set Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.DynamicalRays
open Filter Topology
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1800000

theorem actual_calibrated_forward_high_arm_Cmp {d M j:ℕ}(hd:2≤d)
    {a b x y:ℂ}(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    {R H A₀ A U:ℝ}(hR:0<R)(hH:R≤H)
    (hA:U∈landingAngles d hd a ((criticalIter d a)^[j] x))
    (hB:U∈landingAngles d hd b ((criticalIter d b)^[j] y))
    (hPhase:phaseAngle ((d:ℝ)^j*A)=phaseAngle U)
    (F:ℂ≃ₜℂ)(hF:MapsTo F (finitePostcritical d a M)ᶜ (finitePostcritical d b M)ᶜ)
    (hOuter:∀t≥R,∀θ:ℝ,F (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ))
    (hClass:Lnd (finitePostcritical d b M)ᶜ
      (F∘highPhysicalArm hd a ((criticalIter d a)^[j] x) H A₀ U)
      (highPhysicalArm hd b ((criticalIter d b)^[j] y) H A₀ U)):
    Lnd (finitePostcritical d b M)ᶜ
      (F∘(criticalIter d a)^[j]∘highPhysicalArm hd a x H A₀ A)
      ((criticalIter d b)^[j]∘highPhysicalArm hd b y H A₀ A):=by
  obtain ⟨k,hk⟩:=phaseAngle_eq_iff.1 hPhase
  have hC:=actual_paired_high_arm_integer_shift hd ha hb hR hH hA hB F hF hOuter hClass k
  have hU:(d:ℝ)^j*A∈landingAngles d hd a ((criticalIter d a)^[j] x):=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle ((d:ℝ)^j*A))) _ _
    rw[hPhase]
    exact hA
  have hV:(d:ℝ)^j*A∈landingAngles d hd b ((criticalIter d b)^[j] y):=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle ((d:ℝ)^j*A))) _ _
    rw[hPhase]
    exact hB
  rw[←hk] at hC
  have hdR:1≤(d:ℝ)^j:=one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))
  have hH':R≤(d:ℝ)^j*H:=hH.trans (le_mul_of_one_le_left (hR.trans_le hH).le hdR)
  have H:=actual_paired_high_arm_base_change hd ha hb (A₀':=(d:ℝ)^j*A₀) hR hH hH' hU hV F hF hOuter hC
  have haF:=actual_high_physical_arm_iterate hd ha (hR.trans_le hH) (y:=x) (A₀:=A₀) (A:=A) j
  have hbF:=actual_high_physical_arm_iterate hd hb (hR.trans_le hH) (y:=y) (A₀:=A₀) (A:=A) j
  exact H.congr (fun t ht=>congrArg F (haF ht).symm) (fun t ht=>(hbF ht).symm)

end GeneralMultibrot.ActualNormalizedFilledEnd

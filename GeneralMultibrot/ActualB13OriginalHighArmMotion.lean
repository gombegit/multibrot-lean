/- The original finite physical ray motion transports the
entire actual high arm literally: the initial interpolating
angle lies above the true common exterior cutoff, and the
remaining part is the selected actual marked ray. -/
module
public import GeneralMultibrot.ActualB13RelativeExteriorArmCap
public import GeneralMultibrot.ActualB13PairedOriginalRankFamily
@[expose] public section
noncomputable section
open Set Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1600000

theorem actual_original_high_arm_motion {d:ℕ}(hd:2≤d){a b x y:ℂ}
    (Q:ℂ≃ₜℂ){R H A₀ A:ℝ}(hR:0<R)(hRH:R≤H)
    (hA:A∈landingAngles d hd a x)(hB:A∈landingAngles d hd b y)
    (hRay:∀t:ℝ,0<t→Q (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle A) t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle A) t)
    (hOuter:∀t≥R,∀θ:ℝ,Q (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ)):
    EqOn (Q∘highPhysicalArm hd a x H A₀ A) (highPhysicalArm hd b y H A₀ A) (Icc 0 1):=by
  have hFull:=actual_direct_landed_ray_from_positive_motion hd Q hA hB hRay
  have hX:Q x=y:=by simpa[directLandedPhysicalRay] using hFull 0 le_rfl
  intro t ht
  by_cases e:t=1
  · simp[e,highPhysicalArm,hX,Function.comp_def]
  by_cases e':t≤1/2
  · have hZ:highLogArm H A₀ A t=(H:ℂ)+(2*Real.pi*(A₀+(A-A₀)*min 1 (2*t)):ℝ)*I:=by
      dsimp[highLogArm]
      rw[min_eq_left (by linarith)]
      simp
    simp only[Function.comp_def,highPhysicalArm,e,ite_false,hZ,exp_add,←ofReal_exp]
    change Q (directPhysicalStrip hd a (H,A₀+(A-A₀)*min 1 (2*t)))=
      directPhysicalStrip hd b (H,A₀+(A-A₀)*min 1 (2*t))
    exact hOuter H hRH _
  · have h:=actual_highLogArm_tail H A₀ A (le_of_not_ge e')
    simp only[Function.comp_def,highPhysicalArm,e,ite_false,h,exp_add,←ofReal_exp]
    exact hRay _ (mul_pos (mul_pos (by norm_num) (hR.trans_le hRH))
      (sub_pos.2 (lt_of_le_of_ne ht.2 e)))

end GeneralMultibrot.ActualNormalizedFilledEnd

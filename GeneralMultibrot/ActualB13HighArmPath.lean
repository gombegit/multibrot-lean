/- Actual completed high physical arms are genuine proper
paths in the full positive orbit complement. This verifies
continuity at the real landed endpoint by its radial cone,
and compactness of each actual finite reference arm. -/
module
public import GeneralMultibrot.ActualB13RelativeExteriorArmCap
public import GeneralMultibrot.ActualB13OneLandedExteriorLogClass
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1600000

theorem actual_high_physical_arm_path {d:ℕ}(hd:2≤d){c y:ℂ}(hc:c∈multibrotSet d)
    {H A₀ A:ℝ}(hH:0<H)(hA:A∈landingAngles d hd c y):
    LandedPath (positivePostcritical d c)ᶜ (directPhysicalStrip hd c (H,A₀)) y (highPhysicalArm hd c y H A₀ A):=by
  let G:=highLogArm H A₀ A
  let a:ℂ:=(H:ℂ)+(2*Real.pi*A₀:ℝ)*I
  let b:ℂ:=(2*Real.pi*A:ℝ)*I
  have ha:0<a.re:=by simpa[a,add_re,mul_re] using hH
  have hb:b.re=0:=by simp[b,mul_re]
  have h0:G 0=a:=actual_highLogArm_zero H A₀ A
  have h1:G 1=b:=actual_highLogArm_one H A₀ A
  have hC:∀ᶠ t in 𝓝[<] (1:ℝ),‖G t-b‖≤1*(G t).re∧‖G t-b‖≤1*(G t).re:=by
    have HT:∀ᶠ t in 𝓝[<] (1:ℝ),t∈Ioo (1/2) 1:=Ioo_mem_nhdsLT (by norm_num)
    filter_upwards[HT] with t ht
    have he:G t=(2*H*(1-t):ℝ)+b:=actual_highLogArm_tail H A₀ A ht.1.le
    have h:‖G t-b‖≤1*(G t).re:=by
      rw[he,add_sub_cancel_right,add_re,hb,add_zero,ofReal_re,norm_real,
        Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hH.le) (sub_nonneg.2 ht.2.le)),one_mul]
    exact ⟨h,h⟩
  have T:=actual_one_landed_exterior_log_class hd hc ha hb hA
    (actual_highLogArm_continuous H A₀ A).continuousOn (actual_highLogArm_continuous H A₀ A).continuousOn
    h0 h0 h1 h1 (fun t ht=>⟨actual_highLogArm_pos hH ht.2,actual_highLogArm_pos hH ht.2⟩) zero_le_one hC
  have h:=T.left_path
  change LandedPath (positivePostcritical d c)ᶜ (oneLandedExteriorLogPath hd c y G 0)
    (oneLandedExteriorLogPath hd c y G 1) (oneLandedExteriorLogPath hd c y G) at h
  have he0:oneLandedExteriorLogPath hd c y G 0=directPhysicalStrip hd c (H,A₀):=by
    simp only[oneLandedExteriorLogPath,zero_ne_one,ite_false,h0,a,exp_add,←ofReal_exp]
    rfl
  rw[he0,show oneLandedExteriorLogPath hd c y G 1=y by simp[oneLandedExteriorLogPath]] at h
  exact h

end GeneralMultibrot.ActualNormalizedFilledEnd

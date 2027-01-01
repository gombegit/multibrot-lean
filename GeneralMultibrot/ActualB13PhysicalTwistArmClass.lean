/- A genuine exterior integer calibration changes the lower
real arm label by precisely the negative indicated integer
while fixing the chosen normalized high starting logarithm.
The full relative class follows from the actual radial cone;
no unspecified winding homotopy is introduced. -/
module
public import GeneralMultibrot.ActualB13RelativeExteriorArmCap
public import GeneralMultibrot.ActualB13OneLandedExteriorLogClass
public import GeneralMultibrot.AnnularCollarCover
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.AnnularCollarCover
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2100000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1

theorem actual_physical_twist_high_arm_class {d:ℕ}(hd:2≤d){c y:ℂ}
    (hc:c∈multibrotSet d)(hy:y∈filledJuliaSet d c)
    (T:ℂ≃ₜℂ)(hFix:EqOn T id (filledJuliaSet d c))
    {r R:ℝ}(hr:1<r)(k:ℤ){L:ℂ→ℂ}(hLc:Continuous L)
    (hLr:∀z,(L z).re=z.re)
    (hLE:∀z:ℂ,0<z.re→T (globalChi d hd c (exp z))=globalChi d hd c (exp (L z)))
    (hLow:∀z,‖exp z‖≤r→L z=z-(k:ℂ)*(2*(Real.pi:ℂ)*I))
    (hHigh:∀z,R≤‖exp z‖→L z=z)
    {H A₀ A:ℝ}(hH:0<H)(hRH:R≤Real.exp H)
    (hA:A∈landingAngles d hd c y):
    Lnd (positivePostcritical d c)ᶜ (T∘highPhysicalArm hd c y H A₀ A)
      (highPhysicalArm hd c y H A₀ (A-k)):=by
  let U:=highLogArm H A₀ A
  let V:=highLogArm H A₀ (A-k)
  let G:=L∘U
  let a:ℂ:=(H:ℂ)+(2*Real.pi*A₀:ℝ)*I
  let b:ℂ:=(2*Real.pi*(A-k):ℝ)*I
  have ha:0<a.re:=by simpa[a,add_re,mul_re] using hH
  have hb:b.re=0:=by simp[b,mul_re]
  have hU0:U 0=a:=actual_highLogArm_zero H A₀ A
  have hU1:U 1=(2*Real.pi*A:ℝ)*I:=actual_highLogArm_one H A₀ A
  have hG0:G 0=a:=by
    change L (U 0)=a
    rw[hU0]
    exact hHigh a (by rw[norm_exp];simpa[a,add_re,mul_re] using hRH)
  have hG1:G 1=b:=by
    change L (U 1)=b
    rw[hU1]
    have hE:‖exp ((2*Real.pi*A:ℝ)*I)‖≤r:=by
      rw[norm_exp];simpa[mul_re] using hr.le
    rw[hLow _ hE]
    dsimp[b]
    push_cast
    ring
  have hV0:V 0=a:=actual_highLogArm_zero H A₀ (A-k)
  have hV1:V 1=b:=actual_highLogArm_one H A₀ (A-k)
  have hGc:Continuous G:=hLc.comp (actual_highLogArm_continuous H A₀ A)
  have hVc:Continuous V:=actual_highLogArm_continuous H A₀ (A-k)
  have hPos:∀t∈I₀,0<(G t).re∧0<(V t).re:=by
    intro t ht
    refine ⟨?_,actual_highLogArm_pos hH ht.2⟩
    change 0<(L (U t)).re
    rw[hLr]
    exact actual_highLogArm_pos hH ht.2
  have hLowNear:∀ᶠ t in 𝓝[<] (1:ℝ),‖exp (U t)‖≤r:=by
    have H:=((continuous_norm.comp continuous_exp).continuousAt.tendsto).comp
      ((actual_highLogArm_continuous H A₀ A).continuousAt.tendsto.mono_left
        (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds))
    have H':Tendsto (fun t=>‖exp (U t)‖) (𝓝[<] (1:ℝ)) (𝓝 1):=by
      change Tendsto (fun t=>‖exp (U t)‖) (𝓝[<] (1:ℝ)) (𝓝 ‖exp (U 1)‖) at H
      rwa[hU1,norm_exp,show (((2*Real.pi*A:ℝ):ℂ)*I).re=0 by simp[mul_re],Real.exp_zero] at H
    exact (H'.eventually (Iio_mem_nhds hr)).mono fun _ h=>h.le
  have hCone:∀ᶠ t in 𝓝[<] (1:ℝ),‖G t-b‖≤1*(G t).re∧‖V t-b‖≤1*(V t).re:=by
    filter_upwards[hLowNear,(show ∀ᶠ t in 𝓝[<] (1:ℝ),t∈Ioo (1/2) 1 from Ioo_mem_nhdsLT (by norm_num))]
      with t ht ht'
    have hU:U t=(2*H*(1-t):ℝ)+(2*Real.pi*A:ℝ)*I:=actual_highLogArm_tail H A₀ A ht'.1.le
    have hG:G t=(2*H*(1-t):ℝ)+b:=by
      change L (U t)=_
      rw[hLow _ ht,hU]
      dsimp[b]
      push_cast
      ring
    have hV:V t=(2*H*(1-t):ℝ)+b:=actual_highLogArm_tail H A₀ (A-k) ht'.1.le
    have he:‖((2*H*(1-t):ℝ):ℂ)+b-b‖≤1*(((2*H*(1-t):ℝ):ℂ)+b).re:=by
      rw[add_sub_cancel_right,add_re,hb,add_zero,ofReal_re,norm_real,Real.norm_of_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) hH.le) (sub_nonneg.2 ht'.2.le)),one_mul]
    rw[hG,hV]
    exact ⟨he,he⟩
  have hLand:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (exp b)) (𝓝[>]0) (𝓝 y):=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle (A-k))) (𝓝[>]0) (𝓝 y)
    rw[show A-k=A+(-k:ℤ) by push_cast;ring,phaseAngle_add_int]
    exact hA
  have Hc:=actual_one_landed_exterior_log_class hd hc ha hb hLand hGc.continuousOn hVc.continuousOn
    hG0 hV0 hG1 hV1 hPos zero_le_one hCone
  refine Hc.congr ?_ (fun _ _=>rfl)
  intro t ht
  by_cases e:t=1
  · simp[e,oneLandedExteriorLogPath,highPhysicalArm,Function.comp_def,hFix hy]
  · simp only[oneLandedExteriorLogPath,highPhysicalArm,e,ite_false,Function.comp_def,G]
    exact (hLE _ (actual_highLogArm_pos hH (lt_of_le_of_ne ht.2 e))).symm

end GeneralMultibrot.ActualNormalizedFilledEnd

/- Transfer literal same-model zero-twist pullbacks to actual
physical normalized germs. Conformality propagates from the
whole unbounded exterior collar through true noncritical
holomorphic local inverses. No Julia boundary extension. -/
module
public import GeneralMultibrot.ActualPrimitiveModelZeroTwistTower
public import GeneralMultibrot.ActualPrimitivePhysicalGreenCollarGeometry
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualPrimitivePhysicalGreenCollarGeometry
namespace GeneralMultibrot.ActualPrimitiveModelTowerPhysicalConformality
set_option maxHeartbeats 6500000

theorem actual_model_tower_physical_eventual_holo
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {B:ℕ→ℂ≃ₜℂ}{H₀ H₁:ℂ≃ₜℂ}{f₀ f₁:ℂ→ℂ}
    {U₀ U₁:Set ℂ}(hU₀:IsOpen U₀)(hU₁:IsOpen U₁)
    (hf₀:DifferentiableOn ℂ f₀ U₀)(hf₁:DifferentiableOn ℂ f₁ U₁)
    (hConj₀:∀z,H₀ z∈U₀→f₀ (H₀ z)=H₀ (criticalIter d y z))
    (hConj₁:∀z,H₁ z∈U₁→f₁ (H₁ z)=H₁ (criticalIter d y z))
    {r t:ℝ}(hr:1<r)(hrt:r<t)
    (hBU:∀n,B n '' (filledJuliaSet d y)ᶜ=(filledJuliaSet d y)ᶜ)
    (hStable:∀n,∀z∉filledJuliaSet d y,r<‖globalPhi d hd y z‖→B n z=B 0 z)
    (hPower:∀n,∀z∉filledJuliaSet d y,‖globalPhi d hd y z‖≤t→
       criticalIter d y (B (n+1) z)=B n (criticalIter d y z))
    (hSource:∀n,∀z∉filledJuliaSet d y,‖globalPhi d hd y z‖<t→
      H₀ z∈U₀∧H₁ (B (n+1) z)∈U₁)
    (hOuter:DifferentiableOn ℂ ((H₀.symm.trans (B 0)).trans H₁)
      (H₀ '' {z:ℂ|z∉filledJuliaSet d y∧r<‖globalPhi d hd y z‖})):
    ∀w∉H₀ '' filledJuliaSet d y,∃O:Set ℂ,IsOpen O∧w∈O∧
       ∀ᶠ n in atTop,DifferentiableOn ℂ ((H₀.symm.trans (B n)).trans H₁) O:=by
  let U: Set ℂ:=(filledJuliaSet d y)ᶜ
  let φ:=globalPhi d hd y
  let C (n:ℕ):ℂ≃ₜℂ:=(H₀.symm.trans (B n)).trans H₁
  have hUo:IsOpen U:=(isClosed_filledJuliaSet hd y).isOpen_compl
  have hG0:=greenPotential_zero_of_mem hd hy
  have hDom (z:ℂ)(hz:z∈U):(y,z)∈dynamicalDomain d:=by
    change greenPotential d y 0<greenPotential d y z
    rw[hG0];exact greenPotential_pos_of_not_mem_filled hd hz
  have hφ:DifferentiableOn ℂ φ U:=by
    change DifferentiableOn ℂ (globalPhi d hd y) (filledJuliaSet d y)ᶜ
    rw[←actual_domain_eq_basin d hd hy];exact differentiableOn_globalPhi d hd y
  have hφnorm (z:ℂ)(hz:z∈U):1<‖φ z‖:=by
    rw[(globalChart d hd).phi_norm (y,z) (hDom z hz),←Real.exp_zero]
    exact Real.exp_lt_exp.mpr (greenPotential_pos_of_not_mem_filled hd hz)
  have hF (z:ℂ)(hz:z∈U):criticalIter d y z∈U:=by
    intro he;exact hz (by rw[←preimage_filledJuliaSet hd y];exact he)
  have hφpow (z:ℂ)(hz:z∈U):φ (criticalIter d y z)=(φ z)^d:=
    (globalChart d hd).conjugacy (y,z) (hDom z hz)
  have hBm (n:ℕ):MapsTo (B n) U U:=fun z hz=>(show B n '' U=U from hBU n) ▸ mem_image_of_mem (B n) hz
  let V (n:ℕ):Set ℂ:=U∩{z:ℂ|r<‖φ z‖^(d^n)}
  have hV (n:ℕ):IsOpen (V n):=
    ((hφ.continuousOn.norm.pow _).isOpen_inter_preimage hUo isOpen_Ioi)
  have hImage (n:ℕ):IsOpen (H₀ '' V n):=H₀.isOpenMap _ (hV n)
  have hCformula (n:ℕ)(z:ℂ):C n (H₀ z)=H₁ (B n z):=by simp[C]
  have hOuter':DifferentiableOn ℂ (C 0) (H₀ '' V 0):=by
    convert hOuter using 1
    ext w;constructor <;> rintro ⟨z,hz,rfl⟩ <;> refine ⟨z,?_,rfl⟩ <;>
      simpa[V,U,φ] using hz
  have hD:∀n,∀z∈V n,DifferentiableAt ℂ (C n) (H₀ z):=by
    intro n
    induction n with
    |zero=>intro z hz;exact hOuter'.differentiableAt ((hImage 0).mem_nhds (mem_image_of_mem _ hz))
    |succ n ih=>
      intro z hz
      have hzU:z∈U:=hz.1
      by_cases hzOuter:r<‖φ z‖
      · have hz0:z∈V 0:=⟨hzU,by simpa using hzOuter⟩
        have hEq:C (n+1)=ᶠ[𝓝 (H₀ z)]C 0:=
          Filter.eventually_of_mem ((hImage 0).mem_nhds (mem_image_of_mem _ hz0)) (by
            rintro w ⟨x,hx,rfl⟩
            rw[hCformula,hCformula,hStable _ _ hx.1 (by simpa using hx.2)])
        exact (hOuter'.differentiableAt ((hImage 0).mem_nhds (mem_image_of_mem _ hz0))).congr_of_eventuallyEq hEq
      · have hzt:‖φ z‖<t:=(not_lt.mp hzOuter).trans_lt hrt
        have hRoom:=hSource n z hzU hzt
        have hzF:criticalIter d y z∈V n:=by
          refine ⟨hF z hzU,?_⟩
          change r<‖φ (criticalIter d y z)‖^(d^n)
          rw[hφpow z hzU,norm_pow,←pow_mul,←Nat.pow_succ']
          exact hz.2
        have hEq:(f₁∘C (n+1))=ᶠ[𝓝 (H₀ z)](C n∘f₀):=by
          have hOpen:IsOpen (H₀ ''(U∩{x:ℂ|‖φ x‖<t})):=
            H₀.isOpenMap _ ((hφ.continuousOn.norm).isOpen_inter_preimage hUo isOpen_Iio)
          filter_upwards[hOpen.mem_nhds (mem_image_of_mem _ ⟨hzU,hzt⟩)] with w hw
          obtain ⟨x,hx,rfl⟩:=hw
          have hh:=hSource n x hx.1 hx.2
          change f₁ (C (n+1) (H₀ x))=C n (f₀ (H₀ x))
          rw[hCformula,hConj₁ _ hh.2,hConj₀ _ hh.1,hCformula,hPower _ _ hx.1 hx.2.le]
        have hComp:DifferentiableAt ℂ (C n∘f₀) (H₀ z):=by
          have hC:=ih _ hzF
          rw[←hConj₀ _ hRoom.1] at hC
          exact hC.comp _ (hf₀.differentiableAt (hU₀.mem_nhds hRoom.1))
        have hPos:0<physicalGreen d y H₁.symm (H₁ (B (n+1) z)):=by
          change 0<greenPotential d y (H₁.symm (H₁ (B (n+1) z)))
          rw[H₁.symm_apply_apply]
          exact greenPotential_pos_of_not_mem_filled hd (hBm _ hzU)
        have hRev:∀w∈U₁,H₁.symm (f₁ w)=criticalIter d y (H₁.symm w):=by
          intro w hw
          have h:=hConj₁ (H₁.symm w) (by rwa[H₁.apply_symm_apply])
          rw[H₁.apply_symm_apply] at h
          exact (congrArg H₁.symm h).trans (H₁.symm_apply_apply _)
        have hReg:=physicalGreen_regular hd hy H₁.symm hU₁ hf₁ hRev hRoom.2 hPos
        have hF1D:=hf₁.differentiableAt (hU₁.mem_nhds hRoom.2)
        have hStrict:HasStrictDerivAt f₁ (deriv f₁ (C (n+1) (H₀ z))) (C (n+1) (H₀ z)):=by
          rw[hCformula]
          exact (hf₁.analyticAt (hU₁.mem_nhds hRoom.2)).hasStrictDerivAt
        have hReg':deriv f₁ (C (n+1) (H₀ z))≠0:=by rwa[hCformula]
        let I:=hStrict.localInverse f₁ _ _ hReg'
        have hI:DifferentiableAt ℂ I (f₁ (C (n+1) (H₀ z))):=
          (hStrict.to_localInverse hReg').hasDerivAt.differentiableAt
        have hStep:=hComp.congr_of_eventuallyEq hEq
        have hLeft:I∘(f₁∘C (n+1))=ᶠ[𝓝 (H₀ z)] C (n+1):=
          ((C (n+1)).continuous.continuousAt.tendsto.eventually (hStrict.eventually_left_inverse hReg'))
        exact (hI.comp (f := f₁ ∘ (⇑(C (n+1)))) (H₀ z) hStep).congr_of_eventuallyEq hLeft.symm
  intro w hw
  let z:=H₀.symm w
  have hz: z∈U:=fun h=>hw ⟨z,h,H₀.apply_symm_apply _⟩
  have hPow:Tendsto (fun n:ℕ=>‖φ z‖^(d^n)) atTop atTop:=
    (tendsto_pow_atTop_atTop_of_one_lt (hφnorm z hz)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by omega:1<d))
  obtain ⟨N,hN⟩:=(hPow.eventually_gt_atTop r).exists
  refine ⟨H₀ ''V N,hImage N,⟨z,⟨hz,hN⟩,H₀.apply_symm_apply _⟩,?_⟩
  filter_upwards[eventually_ge_atTop N] with n hn
  intro x hx
  obtain ⟨v,hv,rfl⟩:=hx
  have hvn:v∈V n:=by
    refine ⟨hv.1,?_⟩
    exact hv.2.trans_le (pow_le_pow_right₀ (hφnorm v hv.1).le
      (pow_le_pow_right₀ (by omega:1≤d) hn))
  exact (hD n v hvn).differentiableWithinAt
end GeneralMultibrot.ActualPrimitiveModelTowerPhysicalConformality

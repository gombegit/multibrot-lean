/- The inverse exterior correspondence of the actual transported
centralizer is its literal inverse round germ, not an independently
selected hybrid. Thus both directional exterior limits hold. -/
module
public import GeneralMultibrot.ActualPrimitiveMovingCentralizerExteriorJoint
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveMovingCentralizerExteriorJoint
namespace GeneralMultibrot.ActualPrimitiveMovingCentralizerInverseExterior
set_option autoImplicit false

theorem actual_transported_inverse_exterior
    {d:ℕ}(hd:2≤d){y a:ℂ}(hy:y∈multibrotSet d)(ha:a∈multibrotSet d)
    {C B:ℂ≃ₜℂ}(hCore:C '' filledJuliaSet d y=filledJuliaSet d y)
    (hFormula:∀z∉filledJuliaSet d a,
      B z=globalChi d hd a
        (globalPhi d hd y (C (globalChi d hd y (globalPhi d hd a z))))):
    ∀z∉filledJuliaSet d a,B.symm z=globalChi d hd a
      (globalPhi d hd y (C.symm (globalChi d hd y (globalPhi d hd a z)))):=by
  have hDom(c:ℂ)(hc:c∈multibrotSet d)(z:ℂ)(hz:z∉filledJuliaSet d c):(c,z)∈dynamicalDomain d:=by
    change greenPotential d c 0<greenPotential d c z
    rw[greenPotential_zero_of_mem hd hc];exact greenPotential_pos_of_not_mem_filled hd hz
  have hPhi(c:ℂ)(hc:c∈multibrotSet d)(z:ℂ)(hz:z∉filledJuliaSet d c):1<‖globalPhi d hd c z‖:=by
    rw[(globalChart d hd).phi_norm (c,z) (hDom c hc z hz),←Real.exp_zero]
    exact Real.exp_lt_exp.mpr (greenPotential_pos_of_not_mem_filled hd hz)
  have hRound(c:ℂ)(hc:c∈multibrotSet d)(w:ℂ)(hw:1<‖w‖):(c,w)∈dynamicalRound d:=by
    change Real.exp (greenPotential d c 0)<‖w‖
    rwa[greenPotential_zero_of_mem hd hc,Real.exp_zero]
  have hChi(c:ℂ)(hc:c∈multibrotSet d)(w:ℂ)(hw:1<‖w‖):globalChi d hd c w∉filledJuliaSet d c:=by
    have he:globalChi d hd c w∈{z|greenPotential d c 0<greenPotential d c z}:=
      (globalChart d hd).chi_maps (c,w) (hRound c hc w hw)
    rwa[actual_domain_eq_basin d hd hc] at he
  intro z hz
  let x:=globalChi d hd y (globalPhi d hd a z)
  have hx:x∉filledJuliaSet d y:=hChi y hy _ (hPhi a ha z hz)
  have hx':C.symm x∉filledJuliaSet d y:=by
    intro he
    apply hx
    rw[←hCore]
    exact ⟨_,he,C.apply_symm_apply x⟩
  let w:=globalChi d hd a (globalPhi d hd y (C.symm x))
  have hw:w∉filledJuliaSet d a:=hChi a ha _ (hPhi y hy _ hx')
  apply B.injective
  rw[B.apply_symm_apply,hFormula _ hw]
  change z=globalChi d hd a (globalPhi d hd y
    (C (globalChi d hd y (globalPhi d hd a w))))
  have hWφ:globalPhi d hd a w=globalPhi d hd y (C.symm x):=
    (globalChart d hd).phi_chi (a,globalPhi d hd y (C.symm x)) (hRound a ha _ (hPhi y hy _ hx'))
  rw[hWφ,(globalChart d hd).chi_phi (y,C.symm x) (hDom y hy _ hx'),C.apply_symm_apply]
  have hxφ:globalPhi d hd y x=globalPhi d hd a z:=
    (globalChart d hd).phi_chi (y,globalPhi d hd a z) (hRound y hy _ (hPhi a ha _ hz))
  rw[hxφ,(globalChart d hd).chi_phi (a,z) (hDom a ha z hz)]

theorem actual_transported_centralizer_inverse_joint
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {a:ℕ→ℂ}(ha:∀j,a j∈multibrotSet d)(haLim:Tendsto a atTop (𝓝 y))
    {C:ℂ≃ₜℂ}(hCore:C '' filledJuliaSet d y=filledJuliaSet d y)
    {B:ℕ→ℂ≃ₜℂ}
    (hFormula:∀j,∀z∉filledJuliaSet d (a j),
      B j z=globalChi d hd (a j)
        (globalPhi d hd y (C (globalChi d hd y (globalPhi d hd (a j) z))))):
    ∀z∉filledJuliaSet d y,Joint (fun j=>⇑((B j).symm)) C.symm z:=by
  have hCoreInv:C.symm '' filledJuliaSet d y=filledJuliaSet d y:=by
    rw[←hCore,image_image]
    simp[hCore]
  exact actual_transported_centralizer_exterior_joint hd hy ha haLim hCoreInv
    (fun j=>actual_transported_inverse_exterior hd hy (ha j) hCore (hFormula j))

end GeneralMultibrot.ActualPrimitiveMovingCentralizerInverseExterior

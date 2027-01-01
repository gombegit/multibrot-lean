/- Actual transferred principal straightening with a different connected
model. The full high exterior comparison uses only the conformal cross
identification where it exists. It is not falsely extended through
incompatible filled sets. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveMatingProjectorExteriorOnlyComparison
public import GeneralMultibrot.ActualPrimitiveExternalSeedAnnulusGlue
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ComplexConjugate
open NoWanderingDomains hiding dz dzbar
open GeneralMultibrot
open GeneralMultibrot.RigidityGlobalTransfer GeneralMultibrot.RigidityBeltrami GeneralMultibrot.ActualPrimitiveExteriorMating
open GeneralMultibrot.ActualPrimitiveExternalAnnulusConjugacy
open GeneralMultibrot.ActualPrimitiveExternalSeedAnnulusGlue
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveFixedFirstExitLinear
namespace GeneralMultibrot.ActualPrimitiveMovedLabelExteriorMap
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem actual_moved_label_exterior_map
    {d:ℕ}(hd:2≤d){y y':ℂ}(hy:y∈multibrotSet d)(hy':y'∈multibrotSet d)
    {H R D Φ J:ℂ≃ₜℂ}{βH βR βD βΦ:BeltramiCoeff}
    (hHi:IsQCAnalytic H.symm βH)(hR:IsQCAnalytic R βR)
    (hD:IsQCAnalytic D βD)(hΦ:IsQCAnalytic Φ βΦ)(hΦd:ContDiff ℝ 1 (⇑Φ:ℂ→ℂ))
    (hID:DifferentiableOn ℂ (R∘cross d hd y y'∘H.symm)
      (H.symm⁻¹'(filledJuliaSet d y)ᶜ))
    {u:ℂ}(hu:u≠0)(hJ:∀z,J z=u*(D (R z)-D (R 0)))
    {b c h s:ℝ}(hcb:c/(d:ℝ)≤s)(hs:0<s)(hhb:h<b)
    {K:Set ℂ}(hK:K={z:ℂ|matedGreen d y H z∈Icc b c})
    {ν:C((R∘cross d hd y y'∘H.symm) '' K,ℂ)}
    (hOff:∀z,s<matedGreen d y H z→matedGreen d y H z∉Icc b c→
      dzbar Φ z/dz Φ z=0)
    (hν:∀z:K,ν ⟨(R∘cross d hd y y'∘H.symm) z,mem_image_of_mem _ z.2⟩=
      (deriv (R∘cross d hd y y'∘H.symm) z/conj (deriv (R∘cross d hd y y'∘H.symm) z))*
        (dzbar Φ z/dz Φ z))
    (hOut:∀w,matedGreen d y' R w≥h→βD.μ w=seedExt ν w)
    (hSupport:∀w,βD.μ w≠0→matedGreen d y' R w∈Icc 0 (c/(d:ℝ))∪Icc b c):
    ∃L:ℂ→ℂ,(∀z,s<greenPotential d y' z→L (J z)=Φ (H (cross d hd y' y z)))∧
      DifferentiableOn ℂ L (J '' {z:ℂ|s<greenPotential d y' z})∧
      InjOn L (J '' {z:ℂ|s<greenPotential d y' z}):=by
  let I:=R∘cross d hd y y'∘H.symm
  let Iinv:=H∘cross d hd y' y∘R.symm
  let S:={z:ℂ|s<greenPotential d y' z}
  let V:={z:ℂ|s<matedGreen d y' R z}
  let A:=H.symm⁻¹'(filledJuliaSet d y)ᶜ
  let B:=R '' (filledJuliaSet d y')ᶜ
  obtain ⟨hAo,hBo,hIm,hJm,hJI,hIJ,hIinj,hId,hDer,hGerm⟩:=
    actual_fixed_mate_inverse hd hy hy' hHi hR hID
  have hVB:V⊆B:=by
    intro z hz
    refine ⟨R.symm z,?_,R.apply_symm_apply z⟩
    intro he
    have hZero:greenPotential d y' (R.symm z)=0:=greenPotential_zero_of_mem_filled hd he
    exact (not_lt_of_ge hs.le) (hZero ▸ hz)
  have hHeight:∀w∈V,matedGreen d y H (Iinv w)=matedGreen d y' R w:=by
    intro w hw
    have hz:R.symm w∉filledJuliaSet d y':=by
      obtain ⟨z,hz,rfl⟩:=hVB hw
      simpa
    change greenPotential d y (H.symm (H (cross d hd y' y (R.symm w))))=_
    rw[H.symm_apply_apply]
    exact (cross_green_inverse hd hy' hy (R.symm w) hz).2.1
  have hV:IsOpen V:=isOpen_lt continuous_const (matedGreen_continuous hd y' R)
  have hSame:∀w∈V,βD.μ w=(deriv I (Iinv w)/conj (deriv I (Iinv w)))*
      (dzbar Φ (Iinv w)/dz Φ (Iinv w)):=by
    intro w hw
    have hgt:c/(d:ℝ)<matedGreen d y' R w:=hcb.trans_lt hw
    let s':=(c/(d:ℝ)+matedGreen d y' R w)/2
    have hlo:c/(d:ℝ)<s':=by dsimp[s'];linarith
    have hhi:s'<matedGreen d y' R w:=by dsimp[s'];linarith
    let V':={v:ℂ|v∈V∧s'<matedGreen d y' R v}
    exact actual_external_band_ratio hd hlo hhb hK
      (V:=V') (fun v hv=>hJm (hVB hv.1)) hJI (fun v hv=>hIJ v (hVB hv.1))
      (fun v hv=>hHeight v hv.1) (fun v hv=>hv.2)
      (fun v hv=>hOff (Iinv v) (by rw[hHeight v hv.1];exact hv.1)) hν hOut hSupport w ⟨hw,hhi⟩
  have hHol:DifferentiableOn ℂ (Φ∘Iinv∘D.symm) (D '' V):=
    actual_transferred_annulus_quotient hV hΦ hΦd hD (hId.mono hVB)
      (fun w hw=>hDer w (hVB hw)) (fun w hw=>hGerm w (hVB hw)) hSame
  let N:ℂ≃ₜℂ:=(Homeomorph.addRight (-D (R 0))).trans (Homeomorph.mulLeft₀ u hu)
  have hN(z:ℂ):N z=u*(z-D (R 0)):=by simp[N,sub_eq_add_neg]
  have hNi(z:ℂ):N.symm z=D (R 0)+u⁻¹*z:=by
    apply N.injective
    rw[N.apply_symm_apply,hN]
    have he:D (R 0)+u⁻¹*z-D (R 0)=u⁻¹*z:=by ring
    rw[he,←mul_assoc,mul_inv_cancel₀ hu,one_mul]
  have hJEq:J=(R.trans D).trans N:=Homeomorph.ext fun z=>(hJ z).trans (hN (D (R z))).symm
  let L:ℂ→ℂ:=Φ∘Iinv∘D.symm∘N.symm
  have hL:∀z,L (J z)=Φ (H (cross d hd y' y z)):=by
    intro z
    change Φ (H (cross d hd y' y (R.symm (D.symm (N.symm (J z))))))=_
    rw[hJEq];simp
  have hMap:MapsTo N.symm (J '' S) (D '' V):=by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨R z,?_,?_⟩
    · simpa[S,V,matedGreen] using hz
    · rw[hJEq];exact (N.symm_apply_apply (D (R z))).symm
  have hNdiff:Differentiable ℂ N.symm:=by rw[show (⇑N.symm:ℂ→ℂ)=_ from funext hNi];fun_prop
  refine ⟨L,fun z _=>hL z,hHol.comp hNdiff.differentiableOn hMap,?_⟩
  rintro _ ⟨z,hz,rfl⟩ _ ⟨z',hz',rfl⟩ he
  rw[hL,hL] at he
  have hzExt:z∉filledJuliaSet d y':=by intro he;exact (not_lt_of_ge hs.le) ((greenPotential_zero_of_mem_filled hd he) ▸ hz)
  have hzExt':z'∉filledJuliaSet d y':=by intro he;exact (not_lt_of_ge hs.le) ((greenPotential_zero_of_mem_filled hd he) ▸ hz')
  have hcross:=H.injective (Φ.injective he)
  exact congrArg J (by rw[←(cross_green_inverse hd hy' hy z hzExt).2.2,
    ←(cross_green_inverse hd hy' hy z' hzExt').2.2,hcross])
end GeneralMultibrot.ActualPrimitiveMovedLabelExteriorMap

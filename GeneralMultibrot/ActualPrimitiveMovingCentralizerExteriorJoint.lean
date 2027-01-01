/- Exterior-only base change of truly varying models. From the
transported centralizer's literal positive-height formula, its
joint convergence on the limiting exterior follows directly
from the genuine global Böttcher charts. Composition with a raw
candidate hybrid yields the new corrected reference on the
exterior, independently of any changing filled interior. -/
module
public import GeneralMultibrot.ActualPrimitiveCentralizerMovingModelTransport
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
namespace GeneralMultibrot.ActualPrimitiveMovingCentralizerExteriorJoint
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem actual_transported_centralizer_exterior_joint
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {a:ℕ→ℂ}(ha:∀j,a j∈multibrotSet d)(haLim:Tendsto a atTop (𝓝 y))
    {C:ℂ≃ₜℂ}(hCore:C '' filledJuliaSet d y=filledJuliaSet d y)
    {B:ℕ→ℂ≃ₜℂ}
    (hFormula:∀j,∀z∉filledJuliaSet d (a j),
      B j z=globalChi d hd (a j)
        (globalPhi d hd y (C (globalChi d hd y (globalPhi d hd (a j) z))))):
    ∀z∉filledJuliaSet d y,Joint (fun j=>⇑(B j)) C z:=by
  intro z hz
  let φ₀:=globalPhi d hd y
  let χ₀:=globalChi d hd y
  have hDom:(y,z)∈dynamicalDomain d:=by
    change greenPotential d y 0<greenPotential d y z
    rw[greenPotential_zero_of_mem hd hy]
    exact greenPotential_pos_of_not_mem_filled hd hz
  have hPair:Tendsto (fun q:ℕ × ℂ=>(a q.1,q.2))
      (atTop ×ˢ 𝓝 z) (𝓝 (y,z)):=(haLim.comp tendsto_fst).prodMk_nhds tendsto_snd
  have hOpen:IsOpen (dynamicalDomain d):=by
    unfold dynamicalDomain
    exact isOpen_lt ((continuous_greenPotential d hd).comp (continuous_fst.prodMk continuous_const))
      (continuous_greenPotential d hd)
  have hOpenR:IsOpen (dynamicalRound d):=by
    unfold dynamicalRound
    exact isOpen_lt ((continuous_greenPotential d hd).comp (continuous_fst.prodMk continuous_const)).rexp continuous_snd.norm
  have hPhi:Tendsto (fun q:ℕ × ℂ=>globalPhi d hd (a q.1) q.2)
      (atTop ×ˢ 𝓝 z) (𝓝 (φ₀ z)):=
    ((globalChart d hd).phi_cont.continuousAt (hOpen.mem_nhds hDom)).tendsto.comp hPair
  have hRound:(y,φ₀ z)∈dynamicalRound d:=by
    change Real.exp (greenPotential d y 0)<‖φ₀ z‖
    have he : ‖φ₀ z‖=Real.exp (greenPotential d y z) := (globalChart d hd).phi_norm (y,z) hDom
    rw[greenPotential_zero_of_mem hd hy,he]
    exact Real.exp_lt_exp.mpr (greenPotential_pos_of_not_mem_filled hd hz)
  have hχ:Tendsto (fun q:ℕ × ℂ=>χ₀ (globalPhi d hd (a q.1) q.2))
      (atTop ×ˢ 𝓝 z) (𝓝 z):=by
    have he:=((globalChart d hd).chi_cont.continuousAt (hOpenR.mem_nhds hRound)).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds hPhi)
    rwa[(globalChart d hd).chi_phi (y,z) hDom] at he
  have hCχ:Tendsto (fun q:ℕ × ℂ=>C (χ₀ (globalPhi d hd (a q.1) q.2)))
      (atTop ×ˢ 𝓝 z) (𝓝 (C z)):=C.continuous.continuousAt.tendsto.comp hχ
  have hCz:C z∉filledJuliaSet d y:=by
    have he:C '' (filledJuliaSet d y)ᶜ=(filledJuliaSet d y)ᶜ:=by rw[C.image_compl,hCore]
    change C z∈(filledJuliaSet d y)ᶜ
    rw[←he]
    exact mem_image_of_mem C hz
  have hCDom:(y,C z)∈dynamicalDomain d:=by
    change greenPotential d y 0<greenPotential d y (C z)
    rw[greenPotential_zero_of_mem hd hy]
    exact greenPotential_pos_of_not_mem_filled hd hCz
  have hCRound:(y,φ₀ (C z))∈dynamicalRound d:=by
    change Real.exp (greenPotential d y 0)<‖φ₀ (C z)‖
    have he : ‖φ₀ (C z)‖=Real.exp (greenPotential d y (C z)) := (globalChart d hd).phi_norm (y,C z) hCDom
    rw[greenPotential_zero_of_mem hd hy,he]
    exact Real.exp_lt_exp.mpr (greenPotential_pos_of_not_mem_filled hd hCz)
  have hOuterPhi:Tendsto (fun q:ℕ × ℂ=>φ₀ (C (χ₀ (globalPhi d hd (a q.1) q.2))))
      (atTop ×ˢ 𝓝 z) (𝓝 (φ₀ (C z))):=
    ((globalChart d hd).phi_cont.continuousAt (hOpen.mem_nhds hCDom)).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds hCχ)
  have hFinal:=((globalChart d hd).chi_cont.continuousAt (hOpenR.mem_nhds hCRound)).tendsto.comp
    ((haLim.comp tendsto_fst).prodMk_nhds hOuterPhi)
  rw[(globalChart d hd).chi_phi (y,C z) hCDom] at hFinal
  unfold Joint
  apply hFinal.congr'
  filter_upwards[hPair.eventually_mem (hOpen.mem_nhds hDom)] with q hq
  have hOutside:q.2∉filledJuliaSet d (a q.1):=by
    change greenPotential d (a q.1) 0<greenPotential d (a q.1) q.2 at hq
    rw[greenPotential_zero_of_mem hd (ha q.1)] at hq
    intro he;rw[greenPotential_zero_of_mem_filled hd he] at hq;linarith
  exact (hFormula _ _ hOutside).symm

theorem actual_recenter_candidate_exterior_joint
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {a:ℕ→ℂ}(ha:∀j,a j∈multibrotSet d)(haLim:Tendsto a atTop (𝓝 y))
    {C H₁ H₂:ℂ≃ₜℂ}(hCore:C '' filledJuliaSet d y=filledJuliaSet d y)
    (hCH:∀z,H₁ (C z)=H₂ z)
    {B J:ℕ→ℂ≃ₜℂ}
    (hFormula:∀j,∀z∉filledJuliaSet d (a j),
      B j z=globalChi d hd (a j)
        (globalPhi d hd y (C (globalChi d hd y (globalPhi d hd (a j) z)))))
    (hJ:∀z∉filledJuliaSet d y,Joint (fun j=>⇑(J j)) H₁ z):
    ∀z∉filledJuliaSet d y,Joint (fun j=>⇑((B j).trans (J j))) H₂ z:=by
  intro z hz
  have hB:=actual_transported_centralizer_exterior_joint hd hy ha haLim hCore hFormula z hz
  have hCz:C z∉filledJuliaSet d y:=by
    have he:C '' (filledJuliaSet d y)ᶜ=(filledJuliaSet d y)ᶜ:=by rw[C.image_compl,hCore]
    change C z∈(filledJuliaSet d y)ᶜ
    rw[←he]
    exact mem_image_of_mem C hz
  have hh:=(hJ (C z) hCz).at tendsto_fst hB
  unfold Joint
  change Tendsto (fun q:ℕ × ℂ=>J q.1 (B q.1 q.2)) (atTop×ˢ𝓝 z) (𝓝 (H₂ z))
  rwa[hCH] at hh

end GeneralMultibrot.ActualPrimitiveMovingCentralizerExteriorJoint

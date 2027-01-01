/- Smooth real inverse-function transport for a true marked
continuous lift. It also returns the literal derivative identity;
no regularity of a physical compact lower boundary is required. -/
module
public import GeneralMultibrot.ActualPrimitiveQRInverseLinear
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric
open GeneralMultibrot.ActualPrimitivePseudoQR GeneralMultibrot.ActualPrimitiveQRInverseLinear
namespace GeneralMultibrot.ActualPrimitiveSmoothLocalLift
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

theorem actual_smooth_real_lift {U V:Set ℂ}{A G T:ℂ→ℂ}
    (hU:IsOpen U)(hV:IsOpen V)(hAc:ContDiffOn ℝ 1 A V)
    (hA:∀v∈V,∃E:ℂ≃L[ℝ]ℂ,HasFDerivAt A (E:ℂ→L[ℝ]ℂ) v)
    (hG:ContDiffOn ℝ 1 G U)(hTc:ContinuousOn T U)(hTm:MapsTo T U V)
    (hEq:∀z∈U,A (T z)=G z):
    ContDiffOn ℝ 1 T U:=by
  intro z hz
  obtain ⟨E,hE⟩:=hA (T z) (hTm hz)
  have hAd:=hAc.contDiffAt (hV.mem_nhds (hTm hz))
  let B:=hAd.localInverse hE (by norm_num)
  have hBc:ContDiffAt ℝ 1 B (A (T z)):=hAd.to_localInverse hE (by norm_num)
  have hBg:ContDiffAt ℝ 1 (B∘G) z:=by
    rw[hEq z hz] at hBc
    exact hBc.comp z (hG.contDiffAt (hU.mem_nhds hz))
  have hInv:∀ᶠ w in 𝓝 (T z),B (A w)=w:=
    (hAd.hasStrictFDerivAt hE (by norm_num)).eventually_left_inverse
  have hE':B∘G=ᶠ[𝓝 z]T:=by
    filter_upwards [(hTc.continuousAt (hU.mem_nhds hz)).eventually hInv,hU.mem_nhds hz] with w hw hwU
    change B (G w)=T w
    rw[←hEq w hwU];exact hw
  exact (hBg.congr_of_eventuallyEq hE'.symm).contDiffWithinAt

/-- The arbitrary continuous selected lift is the actual smooth
local inverse branch: its derivative is the true chain inverse. -/
theorem actual_smooth_lift_derivative {U V:Set ℂ}{A G T:ℂ→ℂ}
    (hU:IsOpen U)(hTc:ContDiffOn ℝ 1 T U)(hGc:ContDiffOn ℝ 1 G U)
    (hEq:∀z∈U,A (T z)=G z){z:ℂ}(hz:z∈U){E:ℂ≃L[ℝ]ℂ}
    (hE:HasFDerivAt A (E:ℂ→L[ℝ]ℂ) (T z)):
    fderiv ℝ T z=(E.symm:ℂ→L[ℝ]ℂ).comp (fderiv ℝ G z):=by
  have hD:=((hTc.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  have hG:=((hGc.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  have hEv:A∘T=ᶠ[𝓝 z]G:=Filter.eventually_of_mem (hU.mem_nhds hz) hEq
  have hD':=(hE.comp z hD).congr_of_eventuallyEq hEv.symm
  have hh:=hD'.unique hG
  ext w
  have he:=congrArg (fun L:ℂ→L[ℝ]ℂ=>L w) hh
  change E (fderiv ℝ T z w)=fderiv ℝ G z w at he
  change fderiv ℝ T z w=E.symm (fderiv ℝ G z w)
  rw[←he,E.symm_apply_apply]

theorem actual_smooth_lift_QR {U V:Set ℂ}{A G T:ℂ→ℂ}{κ κ':ℝ}
    (hκ:0<κ)(hU:IsOpen U)(hV:IsOpen V)(hAc:ContDiffOn ℝ 1 A V)
    (hA:∀v∈V,∃E:ℂ≃L[ℝ]ℂ,HasFDerivAt A (E:ℂ→L[ℝ]ℂ) v∧QR κ (E:ℂ→L[ℝ]ℂ))
    (hGc:ContDiffOn ℝ 1 G U)(hG:∀z∈U,QR κ' (fderiv ℝ G z))
    (hTc:ContinuousOn T U)(hTm:MapsTo T U V)(hEq:∀z∈U,A (T z)=G z):
    ContDiffOn ℝ 1 T U∧∀z∈U,QR (κ*κ') (fderiv ℝ T z):=by
  have hT:=actual_smooth_real_lift hU hV hAc (fun v hv=>by obtain ⟨E,hE,_⟩:=hA v hv;exact ⟨E,hE⟩) hGc hTc hTm hEq
  refine ⟨hT,?_⟩
  intro z hz
  obtain ⟨E,hE,hQR⟩:=hA (T z) (hTm hz)
  rw[actual_smooth_lift_derivative (V:=V) hU hT hGc hEq hz hE]
  exact (actual_inverse_QR hκ E hQR).comp (hG z hz)
end GeneralMultibrot.ActualPrimitiveSmoothLocalLift

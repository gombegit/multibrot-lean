/- Exact corrected finite real-horizon distortion on the FREE physical
rectangle parameter, with literal real leaf derivative. No assumption
that the corrected projection is holomorphic. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoQRFiniteHorizon
@[expose] public section
noncomputable section
open Set Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitivePseudoQR
namespace GeneralMultibrot.ActualPrimitiveQRRectangleComposition
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem actual_real_QR_comp_holo {g q:ℂ→ℂ}{z:ℂ}{κ:ℝ}
    (hg:DifferentiableAt ℝ g (q z))(hq:DifferentiableAt ℂ q z)
    (hQR:QR κ (fderiv ℝ g (q z))):
    QR κ (fderiv ℝ (g∘q) z):=by
  have hq':QR 1 (fderiv ℝ q z):=by
    refine QR_holo (a:=deriv q z) (fun v=>?_ )
    rw[hq.hasDerivAt.hasFDerivAt.restrictScalars ℝ |>.fderiv]
    simp[mul_comm]
  rw[fderiv_comp z hg (hq.restrictScalars ℝ)]
  simpa only[mul_one] using hQR.comp hq'

theorem actual_pseudo_rect_projection_QR {d p:ℕ}(hp:0<p){c:ℂ}
    (D:AdmissibleSource d p c){φ:ℂ≃ₜℂ}{q:ℂ→ℂ}{C:Set ℂ}
    (hC:IsClosed C)(hCE:C⊆D.E)(hq:ContDiff ℝ 1 q)
    (hφ:∀z,φ z=z+q z)(hOff:∀z∉C,φ z=z)
    {e:ℝ}(he:0≤e)(he2:e<1/2)(hSmall:∀z,‖fderiv ℝ q z‖≤e)
    (L n:ℕ)(hn:n≤L*p){U:Set ℂ}(hU:IsOpen U){R:ℂ→ℂ}
    (hR:DifferentiableOn ℂ R U):
    let F:=criticalIter d c∘φ
    DifferentiableOn ℝ (F^[n]∘R) U ∧
      ∀z∈U,QR (((1+e)^2/(1-2*e))^L) (fderiv ℝ (F^[n]∘R) z):=by
  let F:=criticalIter d c∘φ
  have hG:Differentiable ℝ F:=(actual_pseudo_qr_up_to hp D hC hCE hq hφ hOff he he2 hSmall L n hn 0).1
  constructor
  · exact ((hG.iterate n).differentiableOn).comp (hR.restrictScalars ℝ) (mapsTo_univ _ _)
  · intro z hz
    exact actual_real_QR_comp_holo (hG.iterate n _) ((hR z hz).differentiableAt (hU.mem_nhds hz))
      (actual_pseudo_qr_up_to hp D hC hCE hq hφ hOff he he2 hSmall L n hn (R z)).2

theorem actual_real_QR_rect_vertical_derivative {g q:ℂ→ℂ}{x t:ℝ}
    (hg:DifferentiableAt ℝ g (q ((x:ℂ)+(t:ℂ)*I)))
    (hq:DifferentiableAt ℂ q ((x:ℂ)+(t:ℂ)*I)):
    HasDerivAt ((g∘q)∘(fun u:ℝ=>(x:ℂ)+(u:ℂ)*I))
      (fderiv ℝ (g∘q) ((x:ℂ)+(t:ℂ)*I) I) t:=by
  have hD:DifferentiableAt ℝ (g∘q) ((x:ℂ)+(t:ℂ)*I):=
    hg.comp _ (hq.restrictScalars ℝ)
  have hLine:HasDerivAt (fun u:ℝ=>(x:ℂ)+(u:ℂ)*I) I t:=by
    simpa using (((Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const I).const_add (x:ℂ))
  exact hD.hasFDerivAt.comp_hasDerivAt t hLine
end GeneralMultibrot.ActualPrimitiveQRRectangleComposition

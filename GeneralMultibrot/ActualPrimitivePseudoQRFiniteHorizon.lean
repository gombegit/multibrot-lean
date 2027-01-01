/- Exact actual finite corrected-map QR horizon bound, isolated from
global QC/Wirtinger auxiliary imports. The genuine support-visit
count is supplied by the separately checked near-class dynamics. -/
module
public import GeneralMultibrot.ActualPrimitiveQRLinearCore
public import GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
namespace GeneralMultibrot.ActualPrimitivePseudoQR
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3600000
theorem actual_pseudo_qr_up_to {d p:ℕ}(hp:0<p){c:ℂ}(D:AdmissibleSource d p c)
    {φ:ℂ≃ₜℂ}{q:ℂ→ℂ}{C:Set ℂ}(hC:IsClosed C)(hCE:C⊆D.E)
    (hq:ContDiff ℝ 1 q)(hφ:∀z,φ z=z+q z)(hOff:∀z∉C,φ z=z)
    {e:ℝ}(he:0≤e)(he2:e<1/2)(hSmall:∀z,‖fderiv ℝ q z‖≤e)
    (L n:ℕ)(hn:n≤L*p)(z:ℂ):
    let F:=criticalIter d c∘φ
    Differentiable ℝ F∧QR (((1+e)^2/(1-2*e))^L) (fderiv ℝ (F^[n]) z):=by
  classical
  let F:=criticalIter d c∘φ
  let κ:ℝ:=(1+e)^2/(1-2*e)
  have hκ:1≤κ:=by dsimp[κ];rw[le_div_iff₀ (by linarith)];nlinarith
  have hφEq:(φ:ℂ→ℂ)=id+q:=funext hφ
  have hφd:Differentiable ℝ φ:=by rw[hφEq];exact differentiable_id.add (hq.differentiable (by norm_num))
  have hqp:∀w,QR κ (fderiv ℝ φ w):=by
    intro w;apply QR_near he2
    have hD:=((hasFDerivAt_id (𝕜:=ℝ) w).add ((hq.differentiable (by norm_num) w).hasFDerivAt)).fderiv
    rw[hφEq,hD,add_sub_cancel_left];exact hSmall w
  have hφOff:∀w∉C,fderiv ℝ φ w=ContinuousLinearMap.id ℝ ℂ:=by
    intro w hw
    have heq:(φ:ℂ→ℂ)=ᶠ[𝓝 w]id:=Filter.eventually_of_mem (hC.isOpen_compl.mem_nhds hw) (fun z hz=>hOff z hz)
    rw[heq.fderiv_eq,fderiv_id]
  have hQR:=actual_qr_visit_product (d:=d) (c:=c) hφd hqp hφOff z n
  have hm:=actual_pseudo_support_visit_bound hp D hCE hOff z L n hn
  have hf:Differentiable ℂ (criticalIter d c):=by unfold criticalIter;fun_prop
  exact ⟨(hf.restrictScalars ℝ).comp hφd,hQR.mono (pow_pos (by linarith) _) (pow_le_pow_right₀ hκ hm)⟩

end GeneralMultibrot.ActualPrimitivePseudoQR

/- The actual affine exterior comparison determines literal
normalized return equality. First extend its affine values across
the true connected exterior; then extend dynamic equality from
the actual open annular overlap into the common analytic slice.
Unique normalized critical point and finite phase separation
remove translation and rotation. -/
module
public import GeneralMultibrot.ActualPrimitiveAffineNormalizedRotation
public import GeneralMultibrot.TauCeti.Analysis.Analytic.IsolatedZeros
public import GeneralMultibrot.PowerCovering

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveAffineNormalizedRotation
open GeneralMultibrot.PowerCovering
namespace GeneralMultibrot.ActualPrimitiveExteriorAffineProductIdentity
set_option maxHeartbeats 2100000

theorem actual_root_rotation_isolated {d:ℕ}(hd:2≤d):
    ∃ε:ℝ,0<ε∧∀«λ»:ℂ,«λ»^(d-1)=1→‖«λ»-1‖<ε→«λ»=1:=by
  let T:={z:ℂ|z^(d-1)=1}
  have hT:T.Finite:=powerFiber_finite (d-1) (by omega) 1 one_ne_zero
  have hClosed:IsClosed (T\{1}):=hT.sdiff.isClosed
  have h1:(1:ℂ)∈(T\{1})ᶜ:=by simp[T]
  obtain ⟨ε,hε,hB⟩:=Metric.mem_nhds_iff.1 (hClosed.isOpen_compl.mem_nhds h1)
  refine ⟨ε,hε,fun «λ» hLambdaArg hNorm=>?_⟩
  by_contra hn
  exact hB (mem_ball.2 (by rwa[dist_eq_norm])) ⟨hLambdaArg,hn⟩

theorem actual_affine_on_entire_connected_exterior
    {O K:Set ℂ}(hO:IsOpen O)(hOc:IsPreconnected O)
    {J:ℂ→ℂ}(hJ:DifferentiableOn ℂ J O)
    {«λ» c:ℂ}(hAff:EqOn J (fun z=>«λ»*z+c) Kᶜ)
    {z₀:ℂ}(hz₀:z₀∈O)(hn:Kᶜ∈𝓝 z₀):
    EqOn J (fun z=>«λ»*z+c) O:=by
  let F(z:ℂ):ℂ:=J z-(«λ»*z+c)
  have hF:AnalyticOnNhd ℂ F O :=
    (hJ.analyticOnNhd hO).sub
      ((analyticOnNhd_const.mul analyticOnNhd_id).add analyticOnNhd_const)
  have hPatch:F=ᶠ[𝓝 z₀]0:= Filter.eventually_of_mem hn fun z hz=>sub_eq_zero.2 (hAff hz)
  have he:=hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero hOc hz₀ hPatch
  exact fun z hz=>sub_eq_zero.1 (he hz)

theorem actual_affine_exterior_product_on_common_slice {d:ℕ}(hd:2≤d)
    {W V O:Set ℂ}(hW:IsOpen W)(hWc:IsPreconnected W)(hV:IsOpen V)
    (h0:(0:ℂ)∈W)
    {f g J:ℂ→ℂ}{«λ» c:ℂ}(hLambdaArg:«λ»≠0)
    (hf:DifferentiableOn ℂ f W)(hg:DifferentiableOn ℂ g V)
    (hfN:Nrm d f)(hgN:Nrm d g)
    (hfCrit:deriv f 0=0)
    (hgCrit:∀z∈V,deriv g z=0→z=0)
    (hMap:MapsTo (fun z=>«λ»*z+c) W V)
    (hAff:EqOn J (fun z=>«λ»*z+c) O)
    {z₀:ℂ}(hz₀:z₀∈W)
    (hPatch:∀ᶠ z in 𝓝 z₀,z∈O∧f z∈O∧g (J z)=J (f z))
    {ε:ℝ}(hIso:∀u:ℂ,u^(d-1)=1→‖u-1‖<ε→u=1)
    (hNear:‖«λ»-1‖<ε):
    EqOn f g W:=by
  let B(z:ℂ):ℂ:=g («λ»*z+c)-(«λ»*f z+c)
  have hL:Differentiable ℂ (fun z:ℂ=>«λ»*z+c):=by fun_prop
  have hBa:AnalyticOnNhd ℂ B W:=
    ((hg.comp hL.differentiableOn hMap).sub ((hf.const_mul «λ»).add_const c)).analyticOnNhd hW
  have hBZ:B=ᶠ[𝓝 z₀]0:=hPatch.mono fun z hz=>by
    change g («λ»*z+c)-(«λ»*f z+c)=0
    exact sub_eq_zero.mpr ((congrArg g (hAff hz.1).symm).trans (hz.2.2.trans (hAff hz.2.1)))
  have hAll:=hBa.eqOn_zero_of_preconnected_of_eventuallyEq_zero hWc hz₀ hBZ
  have hEq:∀ᶠ z in 𝓝 (0:ℂ),g («λ»*z+c)=«λ»*f z+c:=
    Filter.eventually_of_mem (hW.mem_nhds h0) fun z hz=>sub_eq_zero.1 (hAll hz)
  have hcV:c∈V:=by simpa using hMap h0
  have hLin:HasDerivAt (fun z:ℂ=>«λ»*z+c) «λ» 0:=by
    simpa using ((hasDerivAt_id (0:ℂ)).const_mul «λ»).add_const c
  have hGd:HasDerivAt (fun z:ℂ=>g («λ»*z+c)) (deriv g c*«λ») 0:=by
    have hdg:HasDerivAt g (deriv g c) («λ»*0+c):=by
      simpa using (hg.differentiableAt (hV.mem_nhds hcV)).hasDerivAt
    exact hdg.comp 0 hLin
  have hFd:HasDerivAt (fun z:ℂ=>«λ»*f z+c) 0 0:=by
    have hh:=((hf.differentiableAt (hW.mem_nhds h0)).hasDerivAt.const_mul «λ»).add_const c
    rwa[hfCrit,mul_zero] at hh
  have hDz:deriv g c=0:=(mul_eq_zero.1 (hGd.unique (hFd.congr_of_eventuallyEq hEq))).resolve_right hLambdaArg
  have hc:c=0:=hgCrit c hcV hDz
  have hEq':(fun z=>g («λ»*z))=ᶠ[𝓝 (0:ℂ)](fun z=>«λ»*f z):=by simpa only [Filter.EventuallyEq, hc, add_zero] using hEq
  have hRot:=actual_normalized_affine_rotation (by omega:0<d) hfN hgN hLambdaArg hEq'
  have hLambdaArg1:«λ»=1:=hIso «λ» hRot hNear
  intro z hz
  have he:=hAll hz
  exact (sub_eq_zero.1 (by simpa[B,hc,hLambdaArg1] using he)).symm

end GeneralMultibrot.ActualPrimitiveExteriorAffineProductIdentity

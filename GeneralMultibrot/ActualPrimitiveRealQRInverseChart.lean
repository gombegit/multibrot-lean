/- The real local inverse of an actual finite-horizon corrected map has
the SAME QR constant, not its square.  This supplies the transverse
gradient in a genuine measured upper cover without any global MRMT. -/
module
public import GeneralMultibrot.ActualPrimitiveSmoothLocalLift
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric
open scoped ENNReal Classical
open GeneralMultibrot.ActualPrimitivePseudoQR GeneralMultibrot.ActualPrimitiveQRInverseLinear
namespace GeneralMultibrot.ActualPrimitiveRealQRInverseChart
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

/-- A literal function of the actual real derivative.  Its measurability
on the swept physical surface will follow from actual countable
inverse-coordinate patches, not a measurability assumption on choice. -/
def inverseGradient (f:ℂ→ℂ)(z:ℂ):ℝ≥0∞:=
  if h:∃A:ℂ≃L[ℝ]ℂ,HasFDerivAt f (A:ℂ→L[ℝ]ℂ) z then
    ENNReal.ofReal ‖((Classical.choose h).symm:ℂ→L[ℝ]ℂ)‖
  else 0

theorem inverse_gradient_eq {f:ℂ→ℂ}{z:ℂ}{A:ℂ≃L[ℝ]ℂ}(hA:HasFDerivAt f (A:ℂ→L[ℝ]ℂ) z):
    inverseGradient f z=ENNReal.ofReal ‖(A.symm:ℂ→L[ℝ]ℂ)‖:=by
  let h:∃B:ℂ≃L[ℝ]ℂ,HasFDerivAt f (B:ℂ→L[ℝ]ℂ) z:=⟨A,hA⟩
  rw[inverseGradient,dif_pos h]
  have he:(Classical.choose h)=A:=by
    ext v
    exact congrArg (fun L:ℂ→L[ℝ]ℂ=>L v) ((Classical.choose_spec h).unique hA)
  rw[he]

/-- Actual open real inverse branch with exact gradient, smoothness,
injectivity and QR differential throughout its genuine open chart. -/
theorem actual_real_QR_inverse_chart {f:ℂ→ℂ}{V:Set ℂ}{κ:ℝ}
    (hκ:0<κ)(hV:IsOpen V)(hC:ContDiffOn ℝ 1 f V)
    (hD:∀z∈V,∃A:ℂ≃L[ℝ]ℂ,HasFDerivAt f (A:ℂ→L[ℝ]ℂ) z∧QR κ (A:ℂ→L[ℝ]ℂ))
    {x:ℂ}(hx:x∈V):
    ∃v:ℂ→ℂ,∃T:Set ℂ,IsOpen T∧f x∈T∧v (f x)=x∧MapsTo v T V∧
      ContinuousOn v T∧InjOn v T∧(∀y∈T,f (v y)=y)∧
      (∀ᶠ z in 𝓝 x,v (f z)=z)∧
      (∀y∈T,∃A:ℂ≃L[ℝ]ℂ,HasFDerivAt v (A:ℂ→L[ℝ]ℂ) y∧QR κ (A:ℂ→L[ℝ]ℂ)∧
        inverseGradient f (v y)=ENNReal.ofReal ‖(A:ℂ→L[ℝ]ℂ)‖):=by
  obtain ⟨A,hA,hQ⟩:=hD x hx
  let hs:HasStrictFDerivAt f (A:ℂ→L[ℝ]ℂ) x:=(hC.contDiffAt (hV.mem_nhds hx)).hasStrictFDerivAt hA (by norm_num)
  let e:=hs.toOpenPartialHomeomorph f
  let v:ℂ→ℂ:=e.symm
  let T:=e.target∩v ⁻¹' V
  have hX:x∈e.source:=hs.mem_toOpenPartialHomeomorph_source
  have hY:f x∈e.target:=hs.image_mem_toOpenPartialHomeomorph_target
  have h0:v (f x)=x:=e.left_inv hX
  have hT:IsOpen T:=e.continuousOn_symm.isOpen_inter_preimage e.open_target hV
  have hYT:f x∈T:=⟨hY,by change v (f x)∈V;rw[h0];exact hx⟩
  have hRight:∀y∈T,f (v y)=y:=fun y hy=>e.right_inv hy.1
  have hCont:ContinuousOn v T:=e.continuousOn_symm.mono inter_subset_left
  have hInj:InjOn v T:=fun a ha b hb he=>(hRight a ha).symm.trans ((congrArg f he).trans (hRight b hb))
  refine ⟨v,T,hT,hYT,h0,fun _ hy=>hy.2,hCont,hInj,hRight,?_,?_⟩
  · exact Filter.eventually_of_mem (e.open_source.mem_nhds hX) (fun _ hz=>e.left_inv hz)
  · intro y hy
    obtain ⟨B,hB,hBQ⟩:=hD (v y) hy.2
    have hBs:HasStrictFDerivAt f (B:ℂ→L[ℝ]ℂ) (v y):=
      (hC.contDiffAt (hV.mem_nhds hy.2)).hasStrictFDerivAt hB (by norm_num)
    have hEv:∀ᶠ z in 𝓝 (v y),v (f z)=z:=
      Filter.eventually_of_mem (e.open_source.mem_nhds (e.map_target hy.1)) (fun _ hz=>e.left_inv hz)
    have hVd:=hBs.to_local_left_inverse hEv
    rw[hRight y hy] at hVd
    exact ⟨B.symm,hVd.hasFDerivAt,actual_inverse_QR hκ B hBQ,inverse_gradient_eq hB⟩
end GeneralMultibrot.ActualPrimitiveRealQRInverseChart

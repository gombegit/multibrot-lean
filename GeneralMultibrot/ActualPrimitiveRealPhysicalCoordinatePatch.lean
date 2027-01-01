/- Actual inverse coordinate of a selected corrected physical sheet.
The source embedding is analytic, but the finite-horizon F is only
real C¹ QR; its true local inverses determine the gradient. -/
module
public import GeneralMultibrot.ActualPrimitiveRealQRInverseChart
public import GeneralMultibrot.ActualPrimitiveSmoothPseudoDerivatives
public import GeneralMultibrot.ActualPrimitiveQRRectangleComposition
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.LocalDegree
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal Classical
open GeneralMultibrot.ActualPrimitivePseudoQR GeneralMultibrot.ActualPrimitiveRealQRInverseChart
open GeneralMultibrot.ActualPrimitiveSmoothPseudoDerivatives GeneralMultibrot.ActualPrimitiveQRRectangleComposition
namespace GeneralMultibrot.ActualPrimitiveRealPhysicalCoordinatePatch
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
variable {S:Type}[TopologicalSpace S]{G:S→ℂ}{κ:ℝ}
structure Single (E:Set S)(u:S→ℂ)(gu:S→ℝ≥0∞)(x:S) where
  source:Set S
  target:Set ℂ
  one:ℂ→ℂ
  source_open:IsOpen source
  mem_source:x∈source
  inj:InjOn G source
  target_open:IsOpen target
  maps:MapsTo G source target
  diff:DifferentiableOn ℝ one target
  one_inj:InjOn one target
  qr:∀z∈target,QR κ (fderiv ℝ one z)
  actual:∀y∈source∩E,u y=one (G y)
  grad:∀y∈source∩E,gu y=ENNReal.ofReal ‖fderiv ℝ one (G y)‖

def gradient (q H:ℂ→ℂ)(E:Set S)(u:S→ℂ):S→ℝ≥0∞:=
  E.indicator (fun z=>inverseGradient (H∘q) (u z))

variable {F:S→ℂ}(hF:Continuous F)(hG:Continuous G)
variable {q H:ℂ→ℂ}{B V:Set ℂ}
variable (hB:IsOpen B)(hq:DifferentiableOn ℂ q B)(hqI:InjOn q B)
variable (hV:IsOpen V)(hH:ContDiffOn ℝ 1 H V)
variable (hReg:∀z∈V,∃A:ℂ≃L[ℝ]ℂ,HasFDerivAt H (A:ℂ→L[ℝ]ℂ) z∧QR κ (A:ℂ→L[ℝ]ℂ))
variable (hκ:0<κ)(hComp:∀z,G z=H (F z))
variable {E:Set S}{u:S→ℂ}
variable (hu:∀z∈E,u z∈B∧q (u z)=F z)(hFV:∀z∈E,F z∈V)

include hF hG hB hq hqI hV hH hReg hκ hComp hu hFV in
theorem actual_real_single_coordinate {x:S}(hx:x∈E)
    (hLocal:∀z:S,∃N:Set S,IsOpen N∧z∈N∧InjOn G N):
    Nonempty (Single (G:=G) (κ:=κ) E u (gradient q H E u) x):=by
  have hxB:u x∈B:=(hu x hx).1
  have hxq:q (u x)=F x:=(hu x hx).2
  have hqC:ContDiffOn ℝ 1 q B:=by
    intro z hz
    exact (((hq.analyticOnNhd hB z hz).contDiffAt : ContDiffAt ℂ 1 q z).restrict_scalars ℝ).contDiffWithinAt
  have hqD:∀z∈B,∃A:ℂ≃L[ℝ]ℂ,HasFDerivAt q (A:ℂ→L[ℝ]ℂ) z∧QR 1 (A:ℂ→L[ℝ]ℂ):=
    fun z hz=>actual_holomorphic_real_QR_equiv (hq.differentiableAt (hB.mem_nhds hz))
      (TauCeti.deriv_ne_zero_of_injOn hq hB hqI hz)
  obtain ⟨r,U,hU,hUx,hr0,hrB,hrC,hrI,hrR,_,_⟩:=
    actual_real_QR_inverse_chart (by norm_num:0<(1:ℝ)) hB hqC hqD hxB
  let B' := B∩q⁻¹' V
  have hB'o:IsOpen B':=hq.continuousOn.isOpen_inter_preimage hB hV
  have hxB':u x∈B':=⟨hxB,by change q (u x)∈V;rw[hxq];exact hFV x hx⟩
  let f:=H∘q
  have hfC:ContDiffOn ℝ 1 f B':=hH.comp (hqC.mono inter_subset_left) (fun _ hz=>hz.2)
  have hfD:∀z∈B',∃A:ℂ≃L[ℝ]ℂ,HasFDerivAt f (A:ℂ→L[ℝ]ℂ) z∧QR κ (A:ℂ→L[ℝ]ℂ):=by
    intro z hz
    obtain ⟨A,hA,hAQ⟩:=hReg (q z) hz.2
    obtain ⟨L,hL,hLQ⟩:=hqD z hz.1
    exact ⟨L.trans A,hA.comp z hL,by change QR κ ((A:ℂ→L[ℝ]ℂ).comp (L:ℂ→L[ℝ]ℂ));simpa only[mul_one] using hAQ.comp hLQ⟩
  obtain ⟨v,T,hT,hTx,hv0,hVB,hVC,hVI,hVR,hVL,hVD⟩:=
    actual_real_QR_inverse_chart hκ hB'o hfC hfD hxB'
  have hfe:f (u x)=G x:=by change H (q (u x))=G x;rw[hxq,hComp]
  have hFmem:F x∈U:=hxq ▸ hUx
  have hrFx:r (F x)=u x:=hxq ▸ hr0
  have hrEv:∀ᶠ z in 𝓝 (F x),z∈U∧r z∈B∧q (r z)=z∧v (f (r z))=r z:=by
    have hrT:Tendsto r (𝓝 (F x)) (𝓝 (u x)):=by rw[←hrFx];exact (hrC.continuousAt (hU.mem_nhds hFmem)).tendsto
    filter_upwards[hU.mem_nhds hFmem,hrT.eventually hVL] with z hz hv
    exact ⟨hz,hrB hz,hrR z hz,hv⟩
  obtain ⟨U',hUr,hUo,hUx'⟩:=_root_.mem_nhds_iff.mp hrEv
  obtain ⟨N,hNo,hNx,hNi⟩:=hLocal x
  let W:=N∩F⁻¹' U'∩G⁻¹' T
  have hWo:IsOpen W:=(hNo.inter (hUo.preimage hF)).inter (hT.preimage hG)
  have hWx:x∈W:=⟨⟨hNx,hUx'⟩,by change G x∈T;rw[←hfe];exact hTx⟩
  have hEq:∀y∈W∩E,u y=v (G y):=by
    intro y hy
    have hr:=hUr hy.1.1.2
    have hqv:=hu y hy.2
    have he:u y=r (F y):=hqI hqv.1 hr.2.1 (hqv.2.trans hr.2.2.1.symm)
    have hfy:f (r (F y))=G y:=by change H (q (r (F y)))=G y;rw[hr.2.2.1,hComp]
    exact he.trans (hr.2.2.2.symm.trans (congrArg v hfy))
  refine ⟨{ source := W
            target := T
            one := v
            source_open := hWo
            mem_source := hWx
            inj := hNi.mono (fun _ hz=>hz.1.1)
            target_open := hT
            maps := fun _ hz=>hz.2
            diff := fun z hz=>by obtain ⟨A,hA,_,_⟩:=hVD z hz;exact hA.differentiableAt.differentiableWithinAt
            one_inj := hVI
            qr := fun z hz=>by obtain ⟨A,hA,hAQ,_⟩:=hVD z hz;rw[hA.fderiv];exact hAQ
            actual := hEq
            grad := ?_ }⟩
  intro y hy
  obtain ⟨A,hA,_,hGrad⟩:=hVD (G y) hy.1.2
  rw[gradient,indicator_of_mem hy.2,hEq y hy,hA.fderiv]
  exact hGrad
end GeneralMultibrot.ActualPrimitiveRealPhysicalCoordinatePatch

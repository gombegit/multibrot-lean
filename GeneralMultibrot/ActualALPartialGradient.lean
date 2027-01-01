/- Recovery reconstruction of the actual partial holomorphic inverse
coordinate: the physical return is holomorphic only on its true
regular domain W, and each partial lift is holomorphic only on the
open set B lying over W. Adapted from the checked full gradient
coordinate proof, not a global analytic continuation assumption. -/
module
public import GeneralMultibrot.PrimitiveActualGradientChain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal Classical
open GeneralMultibrot.PrimitiveCoverCoarea
open GeneralMultibrot.UnboundedPLYLin (exists_local_inverse)
open GeneralMultibrot.PrimitivePhysicalCoordinatePatch
namespace GeneralMultibrot.ActualALPartialGradient
set_option maxHeartbeats 1800000
variable {S:Type}[TopologicalSpace S]{G:S→ℂ}
variable {F:S→ℂ}(hF:Continuous F)(hG:Continuous G)
variable {q H:ℂ→ℂ}{B:Set ℂ}(hB:IsOpen B)(hq:DifferentiableOn ℂ q B)(hqI:InjOn q B)
variable {W:Set ℂ}(hWo:IsOpen W)(hH:DifferentiableOn ℂ H W)
variable (hQW:MapsTo q B W)(hComp:∀z,G z=H (F z))
variable {E:Set S}{u:S→ℂ}
variable (hu:∀z∈E,u z∈B∧q (u z)=F z)
variable (hReg:∀z∈E,deriv H (F z)≠0)

include hF hG hB hq hqI hWo hH hQW hComp hu hReg in
theorem actual_partial_single_coordinate {x:S}(hx:x∈E)
    (hLocal:∀z:S,∃N:Set S,IsOpen N∧z∈N∧InjOn G N):
    Nonempty (Single (G:=G) E u (gradient q H E u) x):=by
  have hxB: u x∈B:=(hu x hx).1
  have hxq:q (u x)=F x:=(hu x hx).2
  have hqa:=hq.analyticOnNhd hB (u x) hxB
  have hqn:deriv q (u x)≠0:=TauCeti.deriv_ne_zero_of_injOn hq hB hqI hxB
  obtain ⟨r,hrA,hr0,_,_,hrR⟩:=exists_local_inverse hqa hxq hqa.differentiableAt.hasDerivAt hqn
  let f:=H∘q
  have hfA:AnalyticAt ℂ f (u x):=
    (hH.analyticOnNhd hWo (q (u x)) (hQW hxB)).comp hqa
  have hfe:f (u x)=G x:=by change H (q (u x))=G x;rw [hxq,hComp]
  have hfn:deriv f (u x)≠0:=by
    have hh:deriv f (u x)=deriv H (q (u x))*deriv q (u x):=
      (hH.differentiableAt (hWo.mem_nhds (hQW hxB))).hasDerivAt.comp (u x) hqa.differentiableAt.hasDerivAt |>.deriv
    rw [hh,hxq]
    exact mul_ne_zero (hReg x hx) hqn
  obtain ⟨v,hvA,hv0,_,hvL,hvR⟩:=exists_local_inverse hfA hfe hfA.differentiableAt.hasDerivAt hfn
  have hvEv:∀ᶠ w in 𝓝 (G x),AnalyticAt ℂ v w∧v w∈B∧f (v w)=w:=by
    have hUb:v (G x)∈B:=by rw [hv0];exact hxB
    have hU:∀ᶠ w in 𝓝 (G x),v w∈B:=
      hvA.continuousAt.eventually_mem (hB.mem_nhds hUb)
    filter_upwards [hvA.eventually_analyticAt,hU,hvR] with w h1 h2 h3
    exact ⟨h1,h2,h3⟩
  obtain ⟨T,hTv,hTo,hTx⟩:=_root_.mem_nhds_iff.mp hvEv
  have hTana:∀w∈T,AnalyticAt ℂ v w:=fun w hw=>(hTv hw).1
  have hTB:∀w∈T,v w∈B:=fun w hw=>(hTv hw).2.1
  have hTinv:∀w∈T,f (v w)=w:=fun w hw=>(hTv hw).2.2
  have hrEv:∀ᶠ z in 𝓝 (F x),r z∈B∧q (r z)=z∧v (f (r z))=r z:=by
    have hrB0:r (F x)∈B:=by rw [hr0];exact hxB
    have hrB:∀ᶠ z in 𝓝 (F x),r z∈B:=
      hrA.continuousAt.eventually_mem (hB.mem_nhds hrB0)
    have hrC:Tendsto r (𝓝 (F x)) (𝓝 (u x)):=by rw [←hr0];exact hrA.continuousAt.tendsto
    have hrV:∀ᶠ z in 𝓝 (F x),v (f (r z))=r z:=hrC.eventually hvL
    filter_upwards [hrB,hrR,hrV] with z h1 h2 h3
    exact ⟨h1,h2,h3⟩
  obtain ⟨U,hUr,hUo,hUx⟩:=_root_.mem_nhds_iff.mp hrEv
  obtain ⟨N,hNo,hNx,hNi⟩:=hLocal x
  let V:=N∩F⁻¹' U∩G⁻¹' T
  have hVo:IsOpen V:=(hNo.inter (hUo.preimage hF)).inter (hTo.preimage hG)
  have hxV:x∈V:=⟨⟨hNx,hUx⟩,hTx⟩
  have hVc:∀y∈V∩E,u y=v (G y):=by
    intro y hy
    have hr:=hUr hy.1.1.2
    have huq:=hu y hy.2
    have he:u y=r (F y):=hqI huq.1 hr.1 (huq.2.trans hr.2.1.symm)
    have hv:f (r (F y))=G y:=by change H (q (r (F y)))=G y;rw [hr.2.1,hComp]
    calc
      u y=r (F y):=he
      _=v (f (r (F y))):=hr.2.2.symm
      _=v (G y):=congrArg v hv
  have hTdiff:DifferentiableOn ℂ v T:=fun w hw=>(hTana w hw).differentiableAt.differentiableWithinAt
  refine ⟨{
    source := V
    target := T
    one := v
    source_open := hVo
    mem_source := hxV
    inj := hNi.mono (fun _ hz=>hz.1.1)
    target_open := hTo
    maps := fun _ hz=>hz.2
    hol := hTdiff
    one_inj := ?_
    actual := hVc
    grad := ?_ }⟩
  · intro y hy z hz hv
    exact (hTinv y hy).symm.trans ((congrArg f hv).trans (hTinv z hz))
  · intro y hy
    have hyT:G y∈T:=hy.1.2
    have hV:=hVc y hy
    have he: f∘v=ᶠ[𝓝 (G y)] id:=by
      filter_upwards [hTo.mem_nhds hyT] with w hw
      exact hTinv w hw
    have hd:HasDerivAt f (deriv f (v (G y))) (v (G y)):=((hH.differentiableAt (hWo.mem_nhds (hQW (hTB _ hyT)))).comp _
      (hq.differentiableAt (hB.mem_nhds (hTB _ hyT)))).hasDerivAt
    have hvd:HasDerivAt v (deriv v (G y)) (G y):=(hTana _ hyT).differentiableAt.hasDerivAt
    have hD:deriv f (v (G y))*deriv v (G y)=1:= by
      have hDer:HasDerivAt (f∘v) (deriv f (v (G y))*deriv v (G y)) (G y):=hd.comp _ hvd
      rw [←hDer.deriv,he.deriv_eq]
      simp
    have hn:deriv f (v (G y))≠0:=by intro hz;rw [hz,zero_mul] at hD;exact zero_ne_one hD
    have hvd':deriv v (G y)=(deriv f (v (G y)))⁻¹:=((mul_eq_one_iff_inv_eq₀ hn).1 hD).symm
    rw [gradient,indicator_of_mem hy.2,hV]
    have hNorm:‖fderiv ℝ v (G y)‖=‖deriv v (G y)‖:=by
      rw [(hvd.hasFDerivAt.restrictScalars ℝ).fderiv,ContinuousLinearMap.norm_restrictScalars,←hvd.hasFDerivAt.fderiv,←norm_deriv_eq_norm_fderiv]
    exact congrArg ENNReal.ofReal (by rw [hNorm,hvd',norm_inv])

end GeneralMultibrot.ActualALPartialGradient

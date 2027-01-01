/- Consolidated unbuilt exact source drafts. Namespaces unchanged; SHA archived. -/
module
public import GeneralMultibrot.ActualPrimitiveUpperEndAndLiftChain
@[expose] public section
section
/- Exact unbuilt source PrimitiveTwoEndpointLiftContinuity.lean SHA256 0fa9c9f99f92324655cb58de0788c97ef57938f5b38fbefef393e71292d5bc38; original archived. -/
noncomputable section
open Set Filter Topology Metric Function
namespace GeneralMultibrot.PrimitiveTwoEndpointLiftContinuity
set_option maxHeartbeats 3600000
set_option Elab.async false
local notation "I₀"=>unitInterval
variable (Ω:Set (ℝ×ℝ))

def affine (q:(ℝ×ℝ)×ℝ)(u:I₀):ℝ×ℝ:=(q.1.1,q.1.2+(u:ℝ)*(q.2-q.1.2))
theorem affine_continuous : Continuous (fun q:((ℝ×ℝ)×ℝ)×I₀=>affine q.1 q.2):=by unfold affine;fun_prop

def verticalDomain:Set ((ℝ×ℝ)×ℝ):={q|∀u:I₀,affine q u∈Ω}

/-- For two variable heights, the actual vertical segment is wholly
in the open physical domain precisely on an open parameter region.
The proof is closed projection past the compact interval. -/
theorem vertical_domain_open (hΩ:IsOpen Ω):IsOpen (verticalDomain Ω):=by
  let B:Set (((ℝ×ℝ)×ℝ)×I₀):={q|affine q.1 q.2∉Ω}
  have hB:IsClosed B:=hΩ.isClosed_compl.preimage (affine_continuous)
  have he:(verticalDomain Ω)ᶜ=Prod.fst '' B:=by
    ext q
    change (¬∀u:I₀,affine q u∈Ω)↔_
    constructor
    · intro h
      push_neg at h
      obtain ⟨u,hu⟩:=h
      exact ⟨(q,u),hu,rfl⟩
    · rintro ⟨⟨_,u⟩,hu,rfl⟩ h
      exact hu (h u)
  rw [←isClosed_compl_iff,he]
  exact isClosedMap_fst_of_compactSpace _ hB

variable {X S:Type*}[TopologicalSpace X][TopologicalSpace S]{P:S→X}
variable (hP:IsCoveringMap P)(f:C(Ω,X))

def physicalPoint (q:verticalDomain Ω)(u:I₀):Ω:=⟨affine q.val u,q.property u⟩
theorem physical_point_continuous:Continuous (fun q:verticalDomain Ω×I₀=>physicalPoint Ω q.1 q.2):=
  ((affine_continuous).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _

def physicalPath (q:verticalDomain Ω):C(I₀,X):=
  ⟨fun u=>f (physicalPoint Ω q u),f.continuous.comp ((physical_point_continuous Ω).comp (continuous_const.prodMk continuous_id))⟩

variable {E:Set (verticalDomain Ω)}(init:E→S)
variable (hInit:∀q:E, P (init q)=physicalPath Ω f q.val 0)

/-- Literal physical endpoint of the actual lifted vertical path
from the specified genuine fiber element of that leaf. -/
def liftEval(q:E):S:=(hP.liftPath (physicalPath Ω f q.val) (init q) (hInit q).symm) 1

include hInit in
theorem lift_eval_projection (q:E):P (liftEval Ω hP f init hInit q)=physicalPath Ω f q.val 1:=
  congrFun (hP.liftPath_lifts (physicalPath Ω f q.val) (init q) (hInit q).symm) 1

/-- On ANY relative parameter stratum, a continuous genuine initial
fiber section gives a jointly continuous physical lifted evaluation at the other varying endpoint.
The stratum need not be locally connected. We lift a small actual
convex ball in the open vertical-reachable plane times the compact
time interval, and reflect the chosen initial sheet by local
injectivity near the reference point. -/
theorem actual_vertical_lift_eval_continuous (hΩ:IsOpen Ω)(hCont:Continuous init):
    Continuous (liftEval Ω hP f init hInit):=by
  apply continuous_iff_continuousAt.2
  intro q₀
  let z₀:(ℝ×ℝ)×ℝ:=q₀.val.val
  have hz₀:z₀∈verticalDomain Ω:=q₀.val.property
  obtain ⟨δ,hδ,hδsub⟩:=Metric.mem_nhds_iff.1 ((vertical_domain_open Ω hΩ).mem_nhds hz₀)
  let B:=ball z₀ δ
  let b₀:B:=⟨z₀,mem_ball_self hδ⟩
  let J:B→verticalDomain Ω:=fun z=>⟨z.val,hδsub z.property⟩
  have hJ:Continuous J:=continuous_subtype_val.subtype_mk _
  let ψ:C(B×I₀,X):=⟨fun q=>f (physicalPoint Ω (J q.1) q.2),
    f.continuous.comp ((physical_point_continuous Ω).comp ((hJ.comp continuous_fst).prodMk continuous_snd))⟩
  letI:LocallyPathConnectedSpace B:=(convex_ball z₀ δ).locallyPathConnectedSpace
  letI:ContractibleSpace B:=(convex_ball z₀ δ).contractibleSpace ⟨z₀,mem_ball_self hδ⟩
  letI:LocallyPathConnectedSpace I₀:=(convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  letI:ContractibleSpace I₀:=(convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by norm_num,by norm_num⟩
  have hP0:P (init q₀)=ψ (b₀,0):=hInit q₀
  obtain ⟨L,⟨hL0,hL⟩,_⟩:=hP.existsUnique_continuousMap_lifts ψ (b₀,0) (init q₀) hP0
  let W:Set E:={q|q.val.val∈B}
  have hWo:IsOpen W:=(isOpen_ball).preimage (continuous_subtype_val.comp continuous_subtype_val)
  let p₀:W:=⟨q₀,mem_ball_self hδ⟩
  let v:W→B:=fun q=>⟨q.val.val.val,q.property⟩
  have hv:Continuous v:=(continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  let l:W→S:=fun q=>L (v q,0)
  let s:W→S:=fun q=>init q.val
  have hl:Continuous l:=L.continuous.comp (hv.prodMk continuous_const)
  have hs:Continuous s:=hCont.comp continuous_subtype_val
  have hl0:l p₀=init q₀:=hL0
  have hs0:s p₀=init q₀:=rfl
  have hEqProj(q:W):P (l q)=P (s q):=by
    rw [hInit q.val]
    exact congrFun hL (v q,0)
  obtain ⟨N,hNo,hN,hinj⟩:=hP.isLocalHomeomorph.isLocallyInjective (init q₀)
  have hEv:∀ᶠ q in 𝓝 p₀,l q=s q:=by
    have hlN:∀ᶠ q in 𝓝 p₀,l q∈N:=hl.continuousAt.tendsto.eventually (hNo.mem_nhds (hl0.symm ▸ hN))
    have hsN:∀ᶠ q in 𝓝 p₀,s q∈N:=hs.continuousAt.tendsto.eventually (hNo.mem_nhds (hs0.symm ▸ hN))
    filter_upwards [hlN,hsN] with q h1 h2
    exact hinj h1 h2 (hEqProj q)
  have hEval(q:W)(he:l q=s q):liftEval Ω hP f init hInit q.val=L (v q,1):=by
    let γ:C(I₀,X):=physicalPath Ω f q.val.val
    let Lq:C(I₀,S):=⟨fun t=>L (v q,t),L.continuous.comp (continuous_const.prodMk continuous_id)⟩
    have hProj:(fun t:I₀=>P (Lq t))=(γ:I₀→X):=by funext t;exact congrFun hL (v q,t)
    have hInit0:Lq 0=init q.val:=he
    have heq:=hP.eq_of_comp_eq (Lq.continuous) (hP.liftPath γ (init q.val) (hInit q.val).symm).continuous
      (hProj.trans (hP.liftPath_lifts γ (init q.val) (hInit q.val).symm).symm) 0
      (hInit0.trans (hP.liftPath_zero γ (init q.val) (hInit q.val).symm).symm)
    exact (congrFun heq 1).symm
  have hLcont:Continuous (fun q:W=>L (v q,1)):=L.continuous.comp (hv.prodMk continuous_const)
  have hAt:ContinuousAt (fun q:W=>liftEval Ω hP f init hInit q.val) p₀:=
    hLcont.continuousAt.congr (hEv.mono fun q h=>(hEval q h).symm)
  have hWithin:ContinuousWithinAt (liftEval Ω hP f init hInit) W q₀:=
    (continuousWithinAt_iff_continuousAt_domRestrict (liftEval Ω hP f init hInit) (show q₀∈W from p₀.property)).2 hAt
  exact hWithin.continuousAt (hWo.mem_nhds p₀.property)
end GeneralMultibrot.PrimitiveTwoEndpointLiftContinuity

end

section
/- Exact unbuilt source PrimitiveActualLiftOpenTest.lean SHA256 e6784422bc21a3d6b04cc0d9307a4d231dae66ac085141233256f9a6c38de363; original archived. -/
noncomputable section
open Set Filter Topology Metric Function
open scoped unitInterval Classical
open GeneralMultibrot.PrimitiveTwoEndpointLiftContinuity
namespace GeneralMultibrot.PrimitiveActualLiftOpenTest
set_option maxHeartbeats 2100000
variable {X S:Type*}[TopologicalSpace X][TopologicalSpace S]{P:S→X}
variable (hP:IsCoveringMap P)
variable (Ω:Set (ℝ×ℝ))(hΩ:IsOpen Ω)(f:C(Ω,X))
variable (A B:Set S)(hA:IsOpen A)(hB:IsOpen B)

def LiftTest : Set ((ℝ×ℝ)×ℝ):=
  {z| ∃hz:z∈verticalDomain Ω,∃g:C(unitInterval,S),
    (∀t:unitInterval,P (g t)=physicalPath Ω f ⟨z,hz⟩ t)∧g 0∈A∧g 1∈B}

include hP hΩ hA hB in
theorem actual_lift_test_open:IsOpen (LiftTest (P:=P) Ω f A B):=by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨hz,g,hG,hG0,hG1⟩:=hz
  let D:=verticalDomain Ω
  let z₀:D:=⟨z,hz⟩
  have hD:IsOpen D:=vertical_domain_open Ω hΩ
  let start:D→X:=fun u=>physicalPath Ω f u 0
  have hStart:Continuous start:=f.continuous.comp ((physical_point_continuous Ω).comp (continuous_id.prodMk continuous_const))
  let x:=start z₀
  obtain ⟨hDisc,O,hxO,hO,hPO,J,hJ⟩:=hP x
  have hx:P (g 0)=x:=hG 0
  let y₀:P ⁻¹' O:=⟨g 0,by change P (g 0)∈O;rw [hx];exact hxO⟩
  let i:↥(P ⁻¹' {x}):=(J y₀).2
  let sec:O→S:=fun u=>(J.symm (u,i)).val
  have hc:Continuous sec:=continuous_subtype_val.comp (J.symm.continuous.comp (continuous_id.prodMk continuous_const))
  have hp(u:O):P (sec u)=u.val:=by
    have hv:=hJ (J.symm (u,i))
    rw [J.apply_symm_apply] at hv
    exact hv.symm
  have hy:(J y₀).1=⟨x,hxO⟩:=Subtype.ext ((hJ y₀).trans hx)
  have hsec0:sec ⟨x,hxO⟩=g 0:=by
    change (J.symm (⟨x,hxO⟩,i)).val=g 0
    rw [show (⟨x,hxO⟩,i)=J y₀ from Prod.ext hy.symm rfl,J.symm_apply_apply]
  let E:Set D:=start ⁻¹' O
  have hE:IsOpen E:=hO.preimage hStart
  let u₀:E:=⟨z₀,hxO⟩
  let init:E→S:=fun u=>sec ⟨start u.val,u.property⟩
  have hInit:∀u:E,P (init u)=physicalPath Ω f u.val 0:=fun u=>hp _
  have hCont:Continuous init:=hc.comp ((hStart.comp continuous_subtype_val).subtype_mk _)
  have hEval:Continuous (liftEval Ω hP f init hInit):=actual_vertical_lift_eval_continuous Ω hP f init hInit hΩ hCont
  have hInit0:init u₀=g 0:=hsec0
  have hLift0:liftEval Ω hP f init hInit u₀=g 1:=by
    let path:=physicalPath Ω f z₀
    let q:=hP.liftPath path (init u₀) (hInit u₀).symm
    have hpq:(fun t:unitInterval=>P (q t))=(path:unitInterval→X):=hP.liftPath_lifts path (init u₀) (hInit u₀).symm
    have hpg:(fun t:unitInterval=>P (g t))=(path:unitInterval→X):=funext hG
    have hq0:q 0=g 0:=(hP.liftPath_zero path (init u₀) (hInit u₀).symm).trans hInit0
    have he:=hP.eq_of_comp_eq q.continuous g.continuous (hpq.trans hpg.symm) 0 hq0
    exact congrFun he 1
  let W:Set E:=init ⁻¹' A∩(liftEval Ω hP f init hInit) ⁻¹' B
  have hW:IsOpen W:=(hA.preimage hCont).inter (hB.preimage hEval)
  have huW:u₀∈W:=by
    constructor
    · change init u₀∈A; rwa [hInit0]
    · change liftEval Ω hP f init hInit u₀∈B; rwa [hLift0]
  let R:Set ((ℝ×ℝ)×ℝ):=Subtype.val '' (Subtype.val '' W:Set D)
  have hR:IsOpen R:=hD.isOpenMap_subtype_val _ (hE.isOpenMap_subtype_val _ hW)
  have hzR:z∈R:=⟨z₀,⟨u₀,huW,rfl⟩,rfl⟩
  refine mem_of_superset (hR.mem_nhds hzR) ?_
  rintro y ⟨_,⟨u,hu,rfl⟩,rfl⟩
  let q:=hP.liftPath (physicalPath Ω f u.val) (init u) (hInit u).symm
  have hqP(t:unitInterval):P (q t)=physicalPath Ω f u.val t:=
    congrFun (hP.liftPath_lifts (physicalPath Ω f u.val) (init u) (hInit u).symm) t
  refine ⟨u.val.property,q,hqP,?_,hu.2⟩
  change q 0∈A
  rw [hP.liftPath_zero]
  exact hu.1
end GeneralMultibrot.PrimitiveActualLiftOpenTest

end

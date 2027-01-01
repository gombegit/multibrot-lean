/- Exact true relative continuous vertical lift, isolated in a
nonconflicting namespace for corrected physical finite frames. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoFrameDeck
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function
open scoped unitInterval
namespace GeneralMultibrot.ActualPrimitivePseudoVerticalCoverLiftContinuity
set_option maxHeartbeats 3600000
set_option Elab.async false
local notation "I₀"=>unitInterval
variable (Ω:Set (ℝ×ℝ))(r:ℝ)

def affine (q:ℝ×ℝ)(u:I₀):ℝ×ℝ:=(q.1,r+(u:ℝ)*(q.2-r))
theorem affine_continuous : Continuous (fun q:(ℝ×ℝ)×I₀=>affine r q.1 q.2):=by unfold affine;fun_prop

def verticalDomain:Set (ℝ×ℝ):={q|∀u:I₀,affine r q u∈Ω}

/-- For fixed sample height, the actual vertical segment is wholly
in the open physical domain precisely on an open parameter region.
The proof is closed projection past the compact interval. -/
theorem vertical_domain_open (hΩ:IsOpen Ω):IsOpen (verticalDomain Ω r):=by
  let B:Set ((ℝ×ℝ)×I₀):={q|affine r q.1 q.2∉Ω}
  have hB:IsClosed B:=hΩ.isClosed_compl.preimage (affine_continuous r)
  have he:(verticalDomain Ω r)ᶜ=Prod.fst '' B:=by
    ext q
    change (¬∀u:I₀,affine r q u∈Ω)↔_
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

def physicalPoint (q:verticalDomain Ω r)(u:I₀):Ω:=⟨affine r q.val u,q.property u⟩
theorem physical_point_continuous:Continuous (fun q:verticalDomain Ω r×I₀=>physicalPoint Ω r q.1 q.2):=
  ((affine_continuous r).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _

def physicalPath (q:verticalDomain Ω r):C(I₀,X):=
  ⟨fun u=>f (physicalPoint Ω r q u),f.continuous.comp ((physical_point_continuous Ω r).comp (continuous_const.prodMk continuous_id))⟩

variable {E:Set (verticalDomain Ω r)}(init:E→S)
variable (hInit:∀q:E, P (init q)=physicalPath Ω r f q.val 0)

/-- Literal physical endpoint of the actual lifted vertical path
from the specified genuine fiber element of that leaf. -/
def liftEval(q:E):S:=(hP.liftPath (physicalPath Ω r f q.val) (init q) (hInit q).symm) 1

include hInit in
theorem lift_eval_projection (q:E):P (liftEval Ω r hP f init hInit q)=physicalPath Ω r f q.val 1:=
  congrFun (hP.liftPath_lifts (physicalPath Ω r f q.val) (init q) (hInit q).symm) 1

/-- On ANY relative parameter stratum, a continuous genuine initial
fiber section gives a jointly continuous physical lifted evaluation.
The stratum need not be locally connected. We lift a small actual
convex ball in the open vertical-reachable plane times the compact
time interval, and reflect the chosen initial sheet by local
injectivity near the reference point. -/
theorem actual_vertical_lift_eval_continuous (hΩ:IsOpen Ω)(hCont:Continuous init):
    Continuous (liftEval Ω r hP f init hInit):=by
  apply continuous_iff_continuousAt.2
  intro q₀
  let z₀:ℝ×ℝ:=q₀.val.val
  have hz₀:z₀∈verticalDomain Ω r:=q₀.val.property
  obtain ⟨δ,hδ,hδsub⟩:=Metric.mem_nhds_iff.1 ((vertical_domain_open Ω r hΩ).mem_nhds hz₀)
  let B:=ball z₀ δ
  let b₀:B:=⟨z₀,mem_ball_self hδ⟩
  let J:B→verticalDomain Ω r:=fun z=>⟨z.val,hδsub z.property⟩
  have hJ:Continuous J:=continuous_subtype_val.subtype_mk _
  let ψ:C(B×I₀,X):=⟨fun q=>f (physicalPoint Ω r (J q.1) q.2),
    f.continuous.comp ((physical_point_continuous Ω r).comp ((hJ.comp continuous_fst).prodMk continuous_snd))⟩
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
  have hEval(q:W)(he:l q=s q):liftEval Ω r hP f init hInit q.val=L (v q,1):=by
    let γ:C(I₀,X):=physicalPath Ω r f q.val.val
    let Lq:C(I₀,S):=⟨fun t=>L (v q,t),L.continuous.comp (continuous_const.prodMk continuous_id)⟩
    have hProj:(fun t:I₀=>P (Lq t))=(γ:I₀→X):=by funext t;exact congrFun hL (v q,t)
    have hInit0:Lq 0=init q.val:=he
    have heq:=hP.eq_of_comp_eq (Lq.continuous) (hP.liftPath γ (init q.val) (hInit q.val).symm).continuous
      (hProj.trans (hP.liftPath_lifts γ (init q.val) (hInit q.val).symm).symm) 0
      (hInit0.trans (hP.liftPath_zero γ (init q.val) (hInit q.val).symm).symm)
    exact (congrFun heq 1).symm
  have hLcont:Continuous (fun q:W=>L (v q,1)):=L.continuous.comp (hv.prodMk continuous_const)
  have hAt:ContinuousAt (fun q:W=>liftEval Ω r hP f init hInit q.val) p₀:=
    hLcont.continuousAt.congr (hEv.mono fun q h=>(hEval q h).symm)
  have hWithin:ContinuousWithinAt (liftEval Ω r hP f init hInit) W q₀:=
    (continuousWithinAt_iff_continuousAt_domRestrict (liftEval Ω r hP f init hInit) (show q₀∈W from p₀.property)).2 hAt
  exact hWithin.continuousAt (hWo.mem_nhds p₀.property)
end GeneralMultibrot.ActualPrimitivePseudoVerticalCoverLiftContinuity

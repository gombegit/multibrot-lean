/-
Standard source-side calibration from the actual local petal return
germ and the target whole-tree free transition. Arbitrary backward
transition selections of the same source side agree with the
canonical forward mark; a single integer deck is constant across
the entire actual side.
-/
module
public import GeneralMultibrot.ActualDLStandardSideRegistry
public import GeneralMultibrot.ActualDLCommonFreeSide
public import GeneralMultibrot.ActualDLGlobalReturnCalibration

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1200000

theorem actual_standard_return_calibration_from_local_germ
    {U K T V Q E:Set ℂ}(hU:IsOpen U)(hT:IsCompact T)(hTU:T⊆U)(hKT:K⊆T)
    (A:RingCoordinates U K)(B:RingCoordinates U T)(C:RingCoordinates V Q)(D:RingCoordinates V E)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RC:ReflectedOrdinaryEnd C.theta C.P C.h)
    {Js Jt:ℂ→ℂ}(Jsd:DifferentiableOn ℂ Js (S B.h))(Jsm:MapsTo Js (S B.h) (S A.h))
    (Jsi:InjOn Js (S B.h))(Jti:InjOn Jt (S D.h))
    (Jse:∀z∈S B.h,A.P (Js z)=B.P z)(Jte:∀z∈S D.h,C.P (Jt z)=D.P z)
    (JsIm:Js '' S B.h=S A.h∩(A.P ⁻¹'T)ᶜ)
    (JtIm:Jt '' S D.h=S C.h∩(C.P ⁻¹'E)ᶜ)
    {F L f:ℂ→ℂ}(Fm:MapsTo F (S B.h) (S D.h))
    (Fe:∀z∈S B.h,D.P (F z)=f (B.P z))
    {a b u v:ℝ}(hab:a<b){I₁:Set ℝ}
    {bt mu ν:ℝ→ℝ}(btc:ContinuousOn bt I₁)(muc:ContinuousOn mu (Ioo a b))(νc:Continuous ν)
    (mum:MapsTo mu (Ioo a b) I₁)
    (btL:∀x∈I₁,Tendsto (invFunOn Jt (S D.h)) (𝓝[S C.h] (x:ℂ)) (𝓝 (bt x:ℂ)))
    (νL:∀x:ℝ,Tendsto F (𝓝[S B.h] (x:ℂ)) (𝓝 (ν x:ℂ)))
    (muL:∀x∈Ioo a b,Tendsto L (𝓝[S A.h] (x:ℂ)) (𝓝[S C.h] (mu x:ℂ)))
    (hLocal:∀x∈Ioo a b,∀ᶠ z in 𝓝[S A.h] (x:ℂ),C.P (L z)=f (A.P z))
    (hFreeS:∀x∈Ioo a b,RA.axisPhase x∉closure (A.theta '' (T\K)))
    (hFreeT:∀x∈I₁,RC.axisPhase x∉closure (C.theta '' (E\Q)))
    {l:ℤ}(hOnto:(bt∘mu) '' Ioo a b=Ioo (u+l) (v+l)):
    ∀bs:ℝ→ℝ,(∀x∈Ioo a b,Tendsto Js (𝓝[S B.h] (bs x:ℂ)) (𝓝 (x:ℂ)))→
      ∃j:ℤ,∀z∈Ioo u v,∃x∈Ioo a b,ν (bs x)=z+(j:ℝ):=by
  obtain ⟨bs₀,bsC,_,bsL⟩:=actual_nested_free_side_transition hU hT hTU hKT A B RA
    Jsd Jsi Jse JsIm hab hFreeS
  obtain ⟨j,hj⟩:=actual_global_return_slot_calibration A B C D RA RC Jsi Jti Jse Jte JsIm JtIm
    Fm Fe isPreconnected_Ioo (nonempty_Ioo.mpr hab) bsC btc muc νc mum
    (fun x hx=>(bsL x hx).1) btL νL muL hLocal hFreeS hFreeT
  intro bs hb
  have hEq:∀x∈Ioo a b,bs x=bs₀ x:=fun x hx=>
    (actual_free_side_backward_mark_unique A.chart.af.h_pos B.chart.af.h_pos Jsm Jsi
      (bsL x hx).1 (hb x hx)).symm
  refine ⟨l+j,fun z hz=>?_⟩
  have hz':z+(l:ℝ)∈Ioo (u+l) (v+l):=⟨by linarith [hz.1],by linarith [hz.2]⟩
  obtain ⟨x,hx,he⟩:=show z+(l:ℝ)∈(bt∘mu) '' Ioo a b from hOnto.symm ▸ hz'
  refine ⟨x,hx,?_⟩
  rw [hEq x hx,hj x hx,show bt (mu x)=z+(l:ℝ) from he]
  push_cast
  ring

end GeneralMultibrot.ActualDLRealAttachment

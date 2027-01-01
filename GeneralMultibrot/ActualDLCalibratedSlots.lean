/-
Operational construction of genuine calibrated slots: reflected
free-side transitions are selected by analytic inclusion, and the
return deck is recovered from the SAME physical local return.
The two distinct residue conclusion is derived, not a field
added to the local marked geometry.
-/
module
public import GeneralMultibrot.ActualDLWavePhysicalGain
public import GeneralMultibrot.ActualDLGlobalReturnCalibration

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1700000

/-- Free source-slot data and local return germ determine the actual
global return deck label for the full physical target side. -/
theorem actual_calibrated_free_slot_from_local_return
    {U K T V Q Q₀:Set ℂ}(hU:IsOpen U)(hT:IsCompact T)(hTU:T⊆U)(hKT:K⊆T)
    (A:RingCoordinates U K)(B:RingCoordinates U T)
    (C:RingCoordinates V Q)(C₀:RingCoordinates V Q₀)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RC₀:ReflectedOrdinaryEnd C₀.theta C₀.P C₀.h)
    {ι:ℂ→ℂ}(E:EndTransport A.P C.P ι A.h C.h)
    {Js Jt:ℂ→ℂ}(Jsd:DifferentiableOn ℂ Js (S B.h))
    (Jsi:InjOn Js (S B.h))(Jti:InjOn Jt (S C.h))
    (Jse:∀z∈S B.h,A.P (Js z)=B.P z)(Jte:∀z∈S C.h,C₀.P (Jt z)=C.P z)
    (JsIm:Js '' S B.h=S A.h∩(A.P ⁻¹'T)ᶜ)
    (JtIm:Jt '' S C.h=S C₀.h∩(C₀.P ⁻¹'Q)ᶜ)
    {F L f:ℂ→ℂ}(Fm:MapsTo F (S B.h) (S C.h))
    (Fe:∀z∈S B.h,C.P (F z)=f (B.P z))
    {ν:ℝ→ℝ}(νc:Continuous ν)(νL:∀x:ℝ,Tendsto F (𝓝[S B.h] (x:ℂ)) (𝓝 (ν x:ℂ)))
    {a c u v:ℝ}(hac:a<c)(hu:u≤E.k a)(hv:E.k c≤v)
    (hFreeS:∀x∈Ioo a c,RA.axisPhase x∉closure (A.theta '' (T\K)))
    {I₁:Set ℝ}{bt μ:ℝ→ℝ}
    (btc:ContinuousOn bt I₁)(μc:ContinuousOn μ (Ioo a c))(μm:MapsTo μ (Ioo a c) I₁)
    (btL:∀x∈I₁,Tendsto (invFunOn Jt (S C.h)) (𝓝[S C₀.h] (x:ℂ)) (𝓝 (bt x:ℂ)))
    (μL:∀x∈Ioo a c,Tendsto L (𝓝[S A.h] (x:ℂ)) (𝓝[S C₀.h] (μ x:ℂ)))
    (hLocal:∀x∈Ioo a c,∀ᶠ z in 𝓝[S A.h] (x:ℂ),C₀.P (L z)=f (A.P z))
    (hFreeT:∀x∈I₁,RC₀.axisPhase x∉closure (C₀.theta '' (Q\Q₀)))
    {l:ℤ}(hOnto:(bt∘μ) '' Ioo a c=Ioo (u+l) (v+l)):
    ∃j:ℤ,∃S₀:CalibratedFreeSlot A B C RA Js E ν u v j,S₀.a=a∧S₀.c=c:=by
  obtain ⟨bs,bsc,bsm,hbs⟩:=actual_nested_free_side_transition hU hT hTU hKT A B RA
    Jsd Jsi Jse JsIm hac hFreeS
  obtain ⟨j,hj⟩:=actual_global_return_slot_calibration A B C₀ C RA RC₀ Jsi Jti Jse Jte
    JsIm JtIm Fm Fe isPreconnected_Ioo (nonempty_Ioo.mpr hac) bsc btc μc νc μm
    (fun x hx=>(hbs x hx).1) btL νL μL hLocal hFreeS hFreeT
  refine ⟨l+j,⟨a,c,hac,bs,bsm,fun x hx=>(hbs x hx).2,hFreeS,hu,hv,?_⟩,rfl,rfl⟩
  intro z hz
  have hz':z+(l:ℝ)∈Ioo (u+l) (v+l):=⟨by linarith [hz.1],by linarith [hz.2]⟩
  obtain ⟨w,hw,he⟩:=show z+(l:ℝ)∈(bt∘μ) '' Ioo a c from hOnto.symm ▸ hz'
  refine ⟨w,hw,?_⟩
  rw [hj w hw,show bt (μ w)=z+(l:ℝ) from he]
  push_cast
  ring

/-- Ordered actual same-side source slots inside one ordinary turn
have different physical global deck residues. This eliminates a
separate topological winding premise from the wave metric. -/
theorem actual_calibrated_same_side_residues
    {U K T V Q:Set ℂ}(A:RingCoordinates U K)(B:RingCoordinates U T)(C:RingCoordinates V Q)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)
    {ι:ℂ→ℂ}(E:EndTransport A.P C.P ι A.h C.h)
    {J:ℂ→ℂ}(Jp:∀z∈S B.h,J (z+1)=J z+1)
    {ν:ℝ→ℝ}{D:ℕ}(νm:StrictMono ν)(νp:∀x,ν (x+1)=ν x+(D:ℝ))
    {u v:ℝ}(huv:u<v)(hvu:v<u+1){j k:ℤ}
    (S₁:CalibratedFreeSlot A B C RA J E ν u v j)
    (S₂:CalibratedFreeSlot A B C RA J E ν u v k)
    (hord:S₁.c≤S₂.a):
    ∀n:ℤ,j-k≠n*(D:ℤ):=by
  let z:ℝ:=(u+v)/2
  have hz:z∈Ioo u v:=⟨by dsimp [z];linarith,by dsimp [z];linarith⟩
  obtain ⟨x₁,hx₁,hj⟩:=S₁.cal z hz
  obtain ⟨x₂,hx₂,hk⟩:=S₂.cal z hz
  have hx:x₁<x₂:=(hx₁.2.trans_le hord).trans hx₂.1
  have hx':x₂<x₁+1:=by
    apply E.km.lt_iff_lt.mp
    rw [E.kp]
    have h1:=S₁.left.trans_lt (E.km hx₁.1)
    have h2: E.k x₂≤v:=(E.km.monotone hx₂.2.le).trans S₂.right
    linarith
  exact actual_global_same_side_decks_distinct (h:=A.h) B.chart.af.h_pos Jp νm
    (by simpa using νp) hx hx' (S₁.back x₁ hx₁) (S₂.back x₂ hx₂) hj hk

end GeneralMultibrot.ActualDLRealAttachment

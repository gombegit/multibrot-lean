/-
Convert an exact local-petal return slot into the actual GLOBAL
old-tree wave slot, using coherent nested free-side transitions.
The whole source interval is transported, not independent
physical vertices. The old global mark lies in the chosen target
side via the one common-cap alignment.
-/
module
public import GeneralMultibrot.ActualDLCalibratedSlots
public import GeneralMultibrot.ActualDLNestedFreeSideComposition
public import GeneralMultibrot.ActualDLSameCapFreeSideMark

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1500000

lemma actual_closed_mark_interval_endpoints {k:ℝ→ℝ}(kc:Continuous k)
    {a c u v:ℝ}(hac:a<c)(hm:MapsTo k (Ioo a c) (Icc u v)):
    u≤k a∧k c≤v:=by
  have hC:IsClosed (k⁻¹'Icc u v):=isClosed_Icc.preimage kc
  have hs:Ioo a c⊆k⁻¹'Icc u v:=hm
  have hh:closure (Ioo a c)⊆k⁻¹'Icc u v:=hC.closure_subset_iff.mpr hs
  rw [closure_Ioo hac.ne] at hh
  exact ⟨(hh ⟨le_rfl,hac.le⟩).1,(hh ⟨hac.le,le_rfl⟩).2⟩

/-- Exact old-tree physical slot derived from the already pinned
whole local-petal free side, same full return chart, and genuine
marked interval image. This exposes precisely the remaining
physical tree inputs to Theorem B. -/
theorem actual_calibrated_slot_via_petal
    {U K T W V Q E:Set ℂ}
    (A:RingCoordinates U K)(B:RingCoordinates U T)(C:RingCoordinates U W)
    (D₀:RingCoordinates V Q)(D:RingCoordinates V E)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RB:ReflectedOrdinaryEnd B.theta B.P B.h)
    (RD₀:ReflectedOrdinaryEnd D₀.theta D₀.P D₀.h)
    {ι:ℂ→ℂ}(Eold:EndTransport B.P D.P ι B.h D.h)
    {Js Jstep Jt:ℂ→ℂ}(Jsi:InjOn Js (S C.h))(Jti:InjOn Jt (S D.h))
    (Jse:∀z∈S C.h,A.P (Js z)=C.P z)(Jte:∀z∈S D.h,D₀.P (Jt z)=D.P z)
    (JsIm:Js '' S C.h=S A.h∩(A.P ⁻¹'W)ᶜ)
    (JtIm:Jt '' S D.h=S D₀.h∩(D₀.P ⁻¹'E)ᶜ)
    {F L f:ℂ→ℂ}(Fm:MapsTo F (S C.h) (S D.h))
    (Fe:∀z∈S C.h,D.P (F z)=f (C.P z))
    {ν:ℝ→ℝ}(νc:Continuous ν)(νL:∀x:ℝ,Tendsto F (𝓝[S C.h] (x:ℂ)) (𝓝 (ν x:ℂ)))
    {a c u v a' c':ℝ}(hac:a<c)(hOld:a'<c')
    {bOld bStep bFull:ℝ→ℝ}
    (hOldImg:bOld '' Ioo a c=Ioo a' c')
    (hStepMono:StrictMonoOn bStep (Ioo a' c'))
    (hStepBack:∀y∈Ioo a' c',Tendsto Jstep (𝓝[S C.h] (bStep y:ℂ)) (𝓝 (y:ℂ)))
    (hStepFree:∀y∈Ioo a' c',RB.axisPhase y∉closure (B.theta '' (W\T)))
    (hCompose:∀x∈Ioo a c,bStep (bOld x)=bFull x)
    (hInside:∀x∈Ioo a c,Eold.k (bOld x)∈Icc u v)
    (bFullc:ContinuousOn bFull (Ioo a c))
    (bFullL:∀x∈Ioo a c,Tendsto (invFunOn Js (S C.h)) (𝓝[S A.h] (x:ℂ)) (𝓝 (bFull x:ℂ)))
    (hFreeS:∀x∈Ioo a c,RA.axisPhase x∉closure (A.theta '' (W\K)))
    {I₁:Set ℝ}{bt μ:ℝ→ℝ}
    (btc:ContinuousOn bt I₁)(μc:ContinuousOn μ (Ioo a c))(μm:MapsTo μ (Ioo a c) I₁)
    (btL:∀x∈I₁,Tendsto (invFunOn Jt (S D.h)) (𝓝[S D₀.h] (x:ℂ)) (𝓝 (bt x:ℂ)))
    (μL:∀x∈Ioo a c,Tendsto L (𝓝[S A.h] (x:ℂ)) (𝓝[S D₀.h] (μ x:ℂ)))
    (hLocal:∀x∈Ioo a c,∀ᶠ z in 𝓝[S A.h] (x:ℂ),D₀.P (L z)=f (A.P z))
    (hFreeT:∀x∈I₁,RD₀.axisPhase x∉closure (D₀.theta '' (E\Q)))
    {l:ℤ}(hOnto:(bt∘μ) '' Ioo a c=Ioo (u+l) (v+l)):
    ∃j:ℤ,∃S₀:CalibratedFreeSlot B C D RB Jstep Eold ν u v j,S₀.a=a'∧S₀.c=c':=by
  have hInside':MapsTo Eold.k (Ioo a' c') (Icc u v):=by
    intro y hy
    obtain ⟨x,hx,rfl⟩:=show y∈bOld '' Ioo a c from hOldImg.symm ▸ hy
    exact hInside x hx
  obtain ⟨hLeft,hRight⟩:=actual_closed_mark_interval_endpoints Eold.kc hOld hInside'
  obtain ⟨j,hj⟩:=actual_global_return_slot_calibration A C D₀ D RA RD₀ Jsi Jti Jse Jte
    JsIm JtIm Fm Fe isPreconnected_Ioo (nonempty_Ioo.mpr hac) bFullc btc μc νc μm
    bFullL btL νL μL hLocal hFreeS hFreeT
  refine ⟨l+j,⟨a',c',hOld,bStep,hStepMono,hStepBack,hStepFree,hLeft,hRight,?_⟩,rfl,rfl⟩
  intro z hz
  have hz':z+(l:ℝ)∈Ioo (u+l) (v+l):=⟨by linarith [hz.1],by linarith [hz.2]⟩
  obtain ⟨x,hx,hEq⟩:=show z+(l:ℝ)∈(bt∘μ) '' Ioo a c from hOnto.symm ▸ hz'
  refine ⟨bOld x,hOldImg ▸ mem_image_of_mem bOld hx,?_⟩
  rw [hCompose x hx,hj x hx,show bt (μ x)=z+(l:ℝ) from hEq]
  push_cast
  ring

end GeneralMultibrot.ActualDLRealAttachment

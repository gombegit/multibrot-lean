/-
A local subslot of one fixed genuine old petal side, pulled through
the literal two nested tree inclusions and the literal global
return.  The rest of the old side is left unchanged.  Both real
slot endpoints are the exact interval image of the SAME old-side
transition, so two disjoint local subslots stay ordered.
-/
module
public import GeneralMultibrot.ActualDLPetalCalibratedSlot
public import GeneralMultibrot.ActualDLTargetSideList

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1900000

/-- One actual low local return subslot with its exact old-tree
image.  The chosen bOld is the same over all subslots. -/
theorem actual_calibrated_petal_subslot
    {U K T W V Q E:Set ℂ}
    (hU:IsOpen U)(hW:IsCompact W)(hWU:W⊆U)(hKT:K⊆T)(hTW:T⊆W)
    (A:RingCoordinates U K)(B:RingCoordinates U T)(C:RingCoordinates U W)
    (D₀:RingCoordinates V Q)(D:RingCoordinates V E)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RB:ReflectedOrdinaryEnd B.theta B.P B.h)
    (RD₀:ReflectedOrdinaryEnd D₀.theta D₀.P D₀.h)
    {ι:ℂ→ℂ}(Eold:EndTransport B.P D.P ι B.h D.h)
    {J₁ J₂ Jt:ℂ→ℂ}
    (J₁d:DifferentiableOn ℂ J₁ (S B.h))(J₂d:DifferentiableOn ℂ J₂ (S C.h))
    (J₁m:MapsTo J₁ (S B.h) (S A.h))(J₂m:MapsTo J₂ (S C.h) (S B.h))
    (J₁i:InjOn J₁ (S B.h))(J₂i:InjOn J₂ (S C.h))(Jti:InjOn Jt (S D.h))
    (J₁e:∀z∈S B.h,A.P (J₁ z)=B.P z)(J₂e:∀z∈S C.h,B.P (J₂ z)=C.P z)
    (J₁p:∀z∈S B.h,J₁ (z+1)=J₁ z+1)(J₂p:∀z∈S C.h,J₂ (z+1)=J₂ z+1)
    (J₁Im:J₁ '' S B.h=S A.h∩(A.P ⁻¹'T)ᶜ)(J₂Im:J₂ '' S C.h=S B.h∩(B.P ⁻¹'W)ᶜ)
    (Jte:∀z∈S D.h,D₀.P (Jt z)=D.P z)(JtIm:Jt '' S D.h=S D₀.h∩(D₀.P ⁻¹'E)ᶜ)
    {F L f:ℂ→ℂ}(Fm:MapsTo F (S C.h) (S D.h))
    (Fe:∀z∈S C.h,D.P (F z)=f (C.P z))
    {ν:ℝ→ℝ}(νc:Continuous ν)(νL:∀x:ℝ,Tendsto F (𝓝[S C.h] (x:ℂ)) (𝓝 (ν x:ℂ)))
    {a₀ c₀ a c u v:ℝ}(ha:a₀≤a)(hc:c≤c₀)(hac:a<c)(hSpan:c₀≤a₀+1)
    {bOld:ℝ→ℝ}
    (bOldc:ContinuousOn bOld (Ioo a₀ c₀))(bOldm:StrictMonoOn bOld (Ioo a₀ c₀))
    (bOldBack:∀x∈Ioo a₀ c₀,Tendsto J₁ (𝓝[S B.h] (bOld x:ℂ)) (𝓝 (x:ℂ)))
    (hInside:∀x∈Ioo a₀ c₀,Eold.k (bOld x)∈Icc u v)
    (hFreeS:∀x∈Ioo a c,RA.axisPhase x∉closure (A.theta '' (W\K)))
    {I₁:Set ℝ}{bt μ:ℝ→ℝ}
    (btc:ContinuousOn bt I₁)(μc:ContinuousOn μ (Ioo a c))(μm:MapsTo μ (Ioo a c) I₁)
    (btL:∀x∈I₁,Tendsto (invFunOn Jt (S D.h)) (𝓝[S D₀.h] (x:ℂ)) (𝓝 (bt x:ℂ)))
    (μL:∀x∈Ioo a c,Tendsto L (𝓝[S A.h] (x:ℂ)) (𝓝[S D₀.h] (μ x:ℂ)))
    (hLocal:∀x∈Ioo a c,∀ᶠ z in 𝓝[S A.h] (x:ℂ),D₀.P (L z)=f (A.P z))
    (hFreeT:∀x∈I₁,RD₀.axisPhase x∉closure (D₀.theta '' (E\Q)))
    {l:ℤ}(hOnto:(bt∘μ) '' Ioo a c=Ioo (u+l) (v+l)):
    ∃j:ℤ,∃S₀:CalibratedFreeSlot B C D RB J₂ Eold ν u v j,
      bOld '' Ioo a c=Ioo S₀.a S₀.c:=by
  have hsub:Ioo a c⊆Ioo a₀ c₀:=fun _ hx=>⟨ha.trans_lt hx.1,hx.2.trans_le hc⟩
  have hspan:c≤a+1:=by linarith
  have hOldspan:=actual_free_side_deck_span (h:=A.h) B.chart.af.h_pos J₁p hSpan bOldc bOldm bOldBack
  obtain ⟨a',c',hOld,_,hOldImg⟩:=actual_free_side_full_interval hac (bOldc.mono hsub)
    (bOldm.mono hsub) (fun x hx y hy=>hOldspan _ (hsub hx) _ (hsub hy))
  have hStepFree:∀y∈Ioo a' c',RB.axisPhase y∉closure (B.theta '' (W\T)):=by
    intro y hy
    obtain ⟨x,hx,rfl⟩:=show y∈bOld '' Ioo a c from hOldImg.symm ▸ hy
    exact actual_nested_free_mark_transfer hKT A B RA RB J₁m J₁e (bOldBack _ (hsub hx)) (hFreeS _ hx)
  obtain ⟨bs,bsc,bsm,hbs⟩:=actual_nested_free_side_transition hU hW hWU hTW B C RB
    J₂d J₂i J₂e J₂Im hOld hStepFree
  obtain ⟨Jsd,Jsm,Jsi,Jse,Jsp,JsIm⟩:=actual_nested_inclusion_composition hTW A B C
    J₁d J₂d J₁m J₂m J₁i J₂i J₁e J₂e J₁p J₂p J₁Im J₂Im
  obtain ⟨bf,bfc,bfm,hbf⟩:=actual_nested_free_side_transition hU hW hWU (hKT.trans hTW)
    A C RA Jsd Jsi Jse JsIm hac hFreeS
  have hCompose:∀x∈Ioo a c,bs (bOld x)=bf x:=by
    intro x hx
    have hy:bOld x∈Ioo a' c':=hOldImg ▸ mem_image_of_mem bOld hx
    exact actual_nested_free_mark_compose C.chart.af.h_pos J₁m J₂m Jsi
      (bOldBack _ (hsub hx)) (hbs _ hy).2 (hbf _ hx).1
  obtain ⟨j,S₀,he₁,he₂⟩:=actual_calibrated_slot_via_petal A B C D₀ D RA RB RD₀ Eold
    Jsi Jti Jse Jte JsIm JtIm Fm Fe νc νL hac hOld hOldImg bsm
    (fun y hy=>(hbs _ hy).2) hStepFree hCompose (fun x hx=>hInside _ (hsub hx))
    bfc (fun x hx=>(hbf _ hx).1) hFreeS btc μc μm btL μL hLocal hFreeT hOnto
  exact ⟨j,S₀,by rw [he₁,he₂];exact hOldImg⟩

/-- Two genuine ordered subintervals in one increasing actual
free-side transition retain their order at the entire image
interval endpoints. -/
theorem actual_subslot_image_order {a c a₁ c₁ a₂ c₂ u₁ v₁ u₂ v₂:ℝ}
    {b:ℝ→ℝ}(bm:StrictMonoOn b (Ioo a c))
    (h₁:a≤a₁)(h₂:c₁≤a₂)(h₃:c₂≤c)(h₁c:a₁<c₁)(h₂c:a₂<c₂)
    (hIm₁:b '' Ioo a₁ c₁=Ioo u₁ v₁)(hIm₂:b '' Ioo a₂ c₂=Ioo u₂ v₂)
    (hv₁:u₁<v₁)(hv₂:u₂<v₂):v₁≤u₂:=by
  by_contra! hn
  let t₁:ℝ:=(max u₁ u₂+v₁)/2
  have hm:max u₁ u₂<v₁:=max_lt hv₁ hn
  have ht₁:t₁∈Ioo u₁ v₁:=⟨by dsimp [t₁];linarith [le_max_left u₁ u₂],
    by dsimp [t₁];linarith⟩
  have ht₁u:t₁>u₂:=by dsimp [t₁];linarith [le_max_right u₁ u₂]
  let t₂:ℝ:=(u₂+min v₂ t₁)/2
  have hm':u₂<min v₂ t₁:=lt_min hv₂ ht₁u
  have ht₂:t₂∈Ioo u₂ v₂:=⟨by dsimp [t₂];linarith,
    by dsimp [t₂];linarith [min_le_left v₂ t₁]⟩
  have hT:t₂<t₁:=by dsimp [t₂];linarith [min_le_right v₂ t₁]
  obtain ⟨x₁,hx₁,he₁⟩:=show t₁∈b '' Ioo a₁ c₁ from hIm₁.symm ▸ ht₁
  obtain ⟨x₂,hx₂,he₂⟩:=show t₂∈b '' Ioo a₂ c₂ from hIm₂.symm ▸ ht₂
  have hlt: b x₁<b x₂:=bm ⟨h₁.trans_lt hx₁.1,hx₁.2.trans_le (h₂.trans (h₂c.le.trans h₃))⟩
    ⟨(h₁.trans (h₁c.le.trans h₂)).trans_lt hx₂.1,hx₂.2.trans_le h₃⟩
    ((hx₁.2.trans_le h₂).trans hx₂.1)
  rw [he₁,he₂] at hlt
  exact (not_lt_of_gt hT) hlt

end GeneralMultibrot.ActualDLRealAttachment

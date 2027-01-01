/- The chosen, simultaneously embedded raw representative is not an
arbitrary proper class: its literal original attached path is the one
constructed before mapping and compactifying. Build the chosen entry
of RawData with that very path in the bounded source cap. -/
module
public import GeneralMultibrot.ActualPrimitiveCanonicalAttachmentData
public import GeneralMultibrot.ActualPrimitiveMappedRawBlock
@[expose] public section
noncomputable section
open Set Function Topology Metric
open GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery (coreUnion middleAt)
open GeneralMultibrot.ActualPrimitiveMappedRawSeedRecovery (MappedSeed)
open GeneralMultibrot.ActualPrimitiveMappedRawBlock (actual_norm_end_of_approach)
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery (clos)
open GeneralMultibrot.ActualPrimitiveBoundedClassRecovery
open GeneralMultibrot.ActualPrimitiveTrimClassReflection (fullIncl)
open GeneralMultibrot.ActualPrimitiveRawMarkedClassIff
namespace GeneralMultibrot.ActualPrimitiveChosenAttachmentData
set_option maxHeartbeats 4500000
variable {ι κ:Type*}{W G:ι→Set ℂ}{i j:ι}
variable (γ:C(I₀,ℂ))(E:κ→ℂ≃ₜℂ)(B:κ→ℝ)
variable (M:↥((coreUnion G)ᶜ)≃ₜext E)(k:ℂ→ℂ)(idx:ι≃κ)
variable (S:MappedSeed W G (i:=i) (j:=j) γ E B M k idx)
variable (O:ℂ≃ₜℂ)(R:ℝ)(hR:R<1)
variable {X:Set ℂ}(hX:X⊆Y O (K:=coreUnion G))
variable (v:J→X)(hv:∀t:J,(v t:ℂ)=γ (clos t))
variable (hg:∀t:I₀,‖O.symm (γ t)‖<R)
variable (hWi:∀z∈closure (W i),‖O.symm z‖<R)
variable (hWj:∀z∈closure (W j),‖O.symm z‖<R)
include hg hWi hWj in
theorem actual_chosen_attachment_range(t:J):‖O.symm (S.attached.path t:ℂ)‖<R:=by
  by_cases hL:(t:ℝ)≤1/3
  · exact hWi _ (S.attached.start_in t hL).1
  by_cases hHi:2/3≤(t:ℝ)
  · exact hWj _ (S.attached.finish_in t hHi).1
  let u:I₀:=⟨3*(t:ℝ)-1,by linarith,by linarith⟩
  have he:middleAt u=t:=Subtype.ext (by change (1+(3*(t:ℝ)-1))/3=t;ring)
  rw [←he,S.attached.raw_eq]
  exact hg u
include hR hv hg hWi hWj in
theorem actual_chosen_attachment_data:
    ∃D:Attachment O R E B M hX (idx i) (idx j) v,
      markPath O E M D.path=S.path:=by
  let rangeB:=actual_chosen_attachment_range γ E B M k idx S O R hg hWi hWj
  let p:=inY O R hR S.attached.path rangeB
  have hp:Continuous p:=(continuous_subtype_val.comp S.attached.continuous).subtype_mk _
  have hmark:markPath O E M p=S.path:=by
    funext t
    change M (S.attached.path t)=S.path t
    exact (S.exact_path t).symm
  have hraw:∀t:J,markPath O E M p (middleAt (clos t))=markRaw O E M hX (v t):=by
    intro t
    rw [hmark,S.exact_path]
    apply congrArg M
    apply Subtype.ext
    exact (S.attached.raw_eq (clos t)).trans (hv t).symm
  have hL:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qL E (markPath O E M p) (idx i) t‖<1+ε:=by
    rw [hmark]
    exact actual_norm_end_of_approach E (idx i) S.path S.start_low
  have hHi:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qR E (markPath O E M p) (idx j) t‖<1+ε:=by
    rw [hmark]
    intro ε hε
    let V:=E (idx j) ''ball (0:ℂ) (1+ε)
    have hV:IsOpen V:=(E (idx j)).isOpenMap _ isOpen_ball
    have hDV:disk E (idx j)⊆V:=image_mono (closedBall_subset_ball (by linarith))
    obtain ⟨δ,hδ,hLow⟩:=S.finish_low V hV hDV
    refine ⟨δ,hδ,fun t ht=>?_⟩
    obtain ⟨z,hz,he⟩:=hLow (revJ t) (by change 1-δ<1-(t:ℝ);linarith)
    unfold qR
    rw [←he,(E (idx j)).symm_apply_apply]
    exact mem_ball_zero_iff.1 hz
  refine ⟨⟨p,hp,rangeB,hraw,?_,?_,hL,hHi⟩,hmark⟩
  · intro t ht
    rw [hmark];exact S.start_buf t ht
  · intro t ht
    rw [hmark];exact S.finish_buf t ht
end GeneralMultibrot.ActualPrimitiveChosenAttachmentData
#print axioms GeneralMultibrot.ActualPrimitiveChosenAttachmentData.actual_chosen_attachment_data

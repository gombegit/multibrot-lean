/- True cap embedding transports the entire physical attachment
region, including all connected components and their sole contact.
This is topology under the actual global cap homeomorphism; it
does not identify different global covering sheets. -/
module
public import GeneralMultibrot.ActualDLPhysicalAttachmentLabels
public import Mathlib.Topology.Homeomorph.Lemmas
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Bornology
open GeneralMultibrot.ActualDLRealAttachment
namespace GeneralMultibrot.ActualDLHomeomorphicAttachment
set_option maxHeartbeats 1000000

/-- All fields of a physical attachment transport exactly. -/
theorem actual_homeomorphic_attachment {T K U:Set ℂ}(A:PhysicalAttachment T K U)
    (H:ℂ≃ₜℂ):
    ∃B:PhysicalAttachment (H ''T) (H ''K) (H ''U),B.B=H ''A.B∧B.p=H A.p:=by
  have hCl:closure (H ''A.B)=H ''closure A.B:=(H.image_closure A.B).symm
  have hB:IsBounded (H ''A.B):=(A.boundedB.isCompact_closure.image H.continuous).isBounded.subset
    (image_mono subset_closure)
  have hDiff:H ''(T\K)=(H ''T)\(H ''K):=Set.image_sdiff H.injective _ _
  refine ⟨⟨H ''A.B,H A.p,H.isOpenMap _ A.openB,H.isSimplyConnected_image.mpr A.simplyB,
    hB,image_mono A.m,mem_image_of_mem _ A.contact,?_,?_,?_,?_⟩,rfl,rfl⟩
  · rw[hCl];exact mem_image_of_mem _ A.approach
  · intro z hz hK
    obtain ⟨w,hw,rfl⟩:=hCl ▸ hz
    obtain ⟨v,hv,he⟩:=hK
    rw[A.unique _ hw (H.injective he ▸ hv)]
  · exact A.preconnectedApproach.image H.continuous.continuousAt H.continuous.continuousOn
      H.symm.continuous.continuousAt (H.symm_apply_apply _) (fun z _=>H.symm_apply_apply z)
  · intro z hz
    obtain ⟨w,hw,rfl⟩:=hz.1
    have hwTK:w∈T\K:=by
      have hh:H w∈H ''(T\K):=hDiff ▸ hz.2
      obtain ⟨v,hv,he⟩:=hh;exact H.injective he ▸ hv
    obtain ⟨hS,hP⟩:=A.components w ⟨hw,hwTK⟩
    rw[←hDiff,←H.image_connectedComponentIn hwTK,←H.image_closure]
    exact ⟨image_mono hS,mem_image_of_mem _ hP⟩

end GeneralMultibrot.ActualDLHomeomorphicAttachment

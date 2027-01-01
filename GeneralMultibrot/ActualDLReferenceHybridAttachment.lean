/- The normalized model's actual outside sector transported
through the whole genuine hybrid homeomorphism is an actual
clipped attachment of the old obstacle. Only the true selected
compact obstacle inside the old filled phase is used for the
single-contact boundary. No global external angle conjugacy. -/
module
public import GeneralMultibrot.ActualDLReferenceTopologicalAttachment
public import GeneralMultibrot.ActualDLReferenceInsideTransport
public import GeneralMultibrot.ActualDLZeroMarkerAttachment

@[expose] public section
open Set Filter Topology Metric Function Complex Bornology unitInterval
open GeneralMultibrot
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualSectorSimplyConnected GeneralMultibrot.ActualSectorJordanApproach
open GeneralMultibrot.CutTopology
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1800000

/-- Genuine selected old filled phase and normalized actual ray
sector supply the exact physical attachment component, including
all reference path points that may lie exterior to the old phase. -/
theorem actual_H4_hybrid_model_attachment {d:ℕ}{hd:2≤d}{a:ℂ}(ha:a∈multibrotSet d)
    (R:RaySector hd a)(H:ℂ≃ₜℂ){J T K D:Set ℂ}(hHJ:H '' J=filledJuliaSet d a)
    (hT:IsCompact T)(hTc:IsPreconnected T)(hTJ:T⊆J)(hK:IsCompact K)(hKT:K⊆T)
    (hD:IsOpen D)(hDb:IsBounded D)(hDf:IsPreconnected Dᶜ)(hTD:T⊆D)
    (hx:H.symm R.x∈K)(hDis:Disjoint (H '' K) R.reg)
    {z:ℂ}(hz:z∈T\K)(hzReg:H z∈R.reg):
    ∃B:PhysicalAttachment T K (D\K),
      B.B=connectedComponentIn ((H.symm '' R.reg)∩D) z∧B.p=H.symm R.x∧z∈B.B:=by
  let U:=H.symm '' R.reg
  have hAL:Tendsto (fun t=>physicalStrip hd a (t,R.A)) (𝓝[>] 0) (𝓝 R.x):=by simp only [physicalStrip_eq_angle_ray];exact R.Al
  have hBL:Tendsto (fun t=>physicalStrip hd a (t,R.B)) (𝓝[>] 0) (𝓝 R.x):=by simp only [physicalStrip_eq_angle_ray];exact R.Bl
  have hLine:=actual_closed_pair_line hd ha hAL hBL
  have hRo:IsOpen R.reg:=hLine.1.isOpen_compl.connectedComponentIn
  have hRcon:IsConnected (cut hd a R.x R.A R.B):=by
    have hAc:IsPreconnected (actualClosedRay hd a R.A R.x):=isPreconnected_Ici.image _ (completedRay_continuous hd ha hAL).continuousOn
    have hBc:IsPreconnected (actualClosedRay hd a R.B R.x):=isPreconnected_Ici.image _ (completedRay_continuous hd ha hBL).continuousOn
    have hxA:R.x∈actualClosedRay hd a R.A R.x:=⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
    have hxB:R.x∈actualClosedRay hd a R.B R.x:=⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
    exact ⟨⟨R.x,Or.inl hxA⟩,hAc.union R.x hxA hxB hBc⟩
  have hRf:IsPreconnected R.regᶜ:=compl_comp_preconn hLine.1 hRcon _
  have hRUnb:¬IsBounded R.regᶜ:=fun hb=>
    actual_completed_ray_unbounded hd ha hAL (hb.subset (fun z hz hzR=>connectedComponentIn_subset _ _ hzR (Or.inl hz)))
  have hUo:IsOpen U:=H.symm.isOpenMap _ hRo
  have hUf:IsPreconnected Uᶜ:=by dsimp [U];rw [←H.symm.image_compl];exact hRf.image H.symm H.symm.continuous.continuousOn
  have hUunb:¬IsBounded Uᶜ:=by
    intro hBound
    have hC:IsCompact Uᶜ:=Metric.isCompact_of_isClosed_isBounded hUo.isClosed_compl hBound
    have he:H '' Uᶜ=R.regᶜ:=by dsimp [U];rw [←H.symm.image_compl,←image_comp];simp
    exact hRUnb (he ▸ (hC.image H.continuous).isBounded)
  have hUdis:Disjoint K U:=by
    refine disjoint_left.2 ?_
    rintro w hw ⟨v,hv,rfl⟩
    exact disjoint_left.1 hDis (mem_image_of_mem H hw) (by simpa using hv)
  have hHcl:closure U=H.symm '' closure R.reg:=(H.symm.image_closure _).symm
  have hHfr:frontier U=H.symm '' frontier R.reg:=(H.symm.image_frontier _).symm
  have hModel(w:ℂ)(hw:w∈T):H w∈filledJuliaSet d a:=hHJ ▸ mem_image_of_mem H (hTJ hw)
  have hUcl:closure U∩K={H.symm R.x}:=by
    apply subset_antisymm
    · rintro w ⟨hw,hwK⟩
      obtain ⟨v,hv,rfl⟩:=hHcl ▸ hw
      have hVK:v∈filledJuliaSet d a:=by simpa using hModel _ (hKT hwK)
      have hv':v∈closure R.reg∩filledJuliaSet d a:=⟨hv,hVK⟩
      rw [R.closed_filled ha] at hv'
      rcases hv' with hh|hh
      · exact False.elim (disjoint_left.1 hDis (show v∈H '' K from ⟨H.symm v,hwK,H.apply_symm_apply _⟩) hh.1)
      · exact congrArg H.symm (mem_singleton_iff.1 hh)
    · rintro _ rfl
      refine ⟨hHcl.symm ▸ mem_image_of_mem H.symm ?_,hx⟩
      have hmem:R.x∈closure R.reg∩filledJuliaSet d a:=by rw [R.closed_filled ha];exact Or.inr (mem_singleton R.x)
      exact hmem.1
  have hFront:frontier U∩T⊆{H.symm R.x}:=by
    rintro w ⟨hw,hwT⟩
    obtain ⟨v,hv,rfl⟩:=hHfr ▸ hw
    have hvK:v∈filledJuliaSet d a:=by simpa using hModel _ hwT
    have hv':v∈closure R.reg∩filledJuliaSet d a:=⟨frontier_subset_closure hv,hvK⟩
    rw [R.closed_filled ha] at hv'
    rcases hv' with hh|hh
    · exact False.elim (by rw [frontier,hRo.interior_eq] at hv;exact hv.2 hh.1)
    · exact congrArg H.symm (mem_singleton_iff.1 hh)
  have hUapp:TauCeti.IsPreconnectedApproachAt U (H.symm R.x):=
    (actual_sector_isPreconnectedApproachAt hd ha R.AB R.B1 hAL hBL).image H.symm.continuous.continuousAt
      H.symm.continuous.continuousOn H.continuous.continuousAt (H.apply_symm_apply _) (fun w _=>H.apply_symm_apply w)
  have hzU:z∈U:=⟨H z,hzReg,H.symm_apply_apply _⟩
  exact actual_clipped_topological_attachment hT hTc hK hKT hD hDb hDf hTD hUo hUf hUunb hx hUdis hUcl hFront hUapp hz hzU

end GeneralMultibrot.ActualDLRealAttachment

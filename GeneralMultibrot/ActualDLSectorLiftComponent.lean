/-
Private general-degree Multibrot DL5. Each actual bounded simply
connected clipped physical attachment sector has its genuinely
anchored inverse lift under the one-hole universal AF cover.
The lift image is exactly one full component over that sector.
-/
module
public import GeneralMultibrot.ActualDLConnectedSectorMark
public import GeneralMultibrot.CanonicalAllMarkedWidthMonotonicity

@[expose] public section
open Set Filter Topology Function unitInterval
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1800000

/-- The full physical sector lift is anchored at the actual point,
not at a freely chosen deck translate. Its entire image is exactly
the connected component of the actual lifted open sector. -/
theorem actual_sector_component_lift {Y B:Set ℂ}{P:ℂ→ℂ}{h:ℝ}{N:Filter ℂ}
    (A:AF Y N P h)(hY:IsOpen Y)(hBo:IsOpen B)(hBs:IsSimplyConnected B)(hBY:B⊆Y)
    {z:ℂ}(hz:z∈S h)(hzB:P z∈B):
    ∃ L:ℂ→ℂ,ContinuousOn L B∧MapsTo L B (S h)∧
      (∀w∈B,P (L w)=w)∧L (P z)=z∧
      L '' B=connectedComponentIn (S h∩P⁻¹'B) z:=by
  haveI:SimplyConnectedSpace B:=hBs
  haveI:LocallyPathConnectedSpace B:=hBo.locallyPathConnectedSpace
  let b:B:=⟨P z,hzB⟩
  let z₀:S h:=⟨z,hz⟩
  let g:C(B,Y):=⟨fun w=>⟨w,hBY w.2⟩,continuous_subtype_val.subtype_mk _⟩
  obtain ⟨F,⟨hF₀,hF⟩,_⟩:=(A.actual_cover hY).existsUnique_continuousMap_lifts
    g b z₀ (Subtype.ext rfl)
  classical
  let L:ℂ→ℂ:=fun w=>if hw:w∈B then (F ⟨w,hw⟩:ℂ) else z
  have hLval:∀w (hw:w∈B),L w=F ⟨w,hw⟩:=fun _ hw=>dif_pos hw
  have hLc:ContinuousOn L B:=by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp F.continuous).congr (fun w=>(hLval w w.2).symm)
  have hLm:MapsTo L B (S h):=fun w hw=>by rw [hLval w hw];exact (F _).2
  have hLP:∀w∈B,P (L w)=w:=by
    intro w hw
    rw [hLval w hw]
    exact congrArg Subtype.val (congrFun hF ⟨w,hw⟩)
  have hL₀:L (P z)=z:=by rw [hLval _ hzB,hF₀]
  refine ⟨L,hLc,hLm,hLP,hL₀,?_⟩
  let D:=S h∩P⁻¹' B
  have hDo:IsOpen D:=A.diff.continuousOn.isOpen_inter_preimage (isOpen_S _) hBo
  have hLsub:L '' B⊆D:=by
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨hLm hw,by change P (L w)∈B;rw [hLP _ hw];exact hw⟩
  have hZ:z∈L '' B:=⟨P z,hzB,hL₀⟩
  have hConn:IsPreconnected (L '' B):=hBs.isPathConnected.isConnected.isPreconnected.image _ hLc
  refine subset_antisymm (hConn.subset_connectedComponentIn hZ hLsub) ?_
  let C:=connectedComponentIn D z
  have hzD:z∈D:=hLsub hZ
  have hzC:z∈C:=mem_connectedComponentIn hzD
  have hCo:IsOpen C:=hDo.connectedComponentIn
  have hCc:IsConnected C:=isConnected_connectedComponentIn_iff.mpr hzD
  intro w hw
  obtain ⟨γ,hγ⟩:=((hCo.isConnected_iff_isPathConnected).mp hCc).joinedIn z hzC w hw
  have hγD:∀t:I,γ t∈D:=fun t=>connectedComponentIn_subset _ _ (hγ t)
  have hPγ:Continuous (P∘γ):=A.diff.continuousOn.comp_continuous γ.continuous (fun t=>(hγD t).1)
  have hLγ:Continuous (L∘P∘γ):=hLc.comp_continuous hPγ (fun t=>(hγD t).2)
  have hγL:∀t∈(univ:Set I),L (P (γ t))=γ t:=A.uniq isPreconnected_univ
    hLγ.continuousOn γ.continuous.continuousOn (fun t _=>hLm (hγD t).2)
    (fun t _=>hLP _ (hγD t).2) (mem_univ (0:I)) (by rw [γ.source,hL₀])
  have hwB:P w∈B:=by
    have he:P (γ 1)∈B:=(hγD 1).2
    rwa [γ.target] at he
  exact ⟨P w,hwB,by simpa only [γ.target] using hγL 1 (mem_univ _)⟩

end GeneralMultibrot.ActualDLRealAttachment

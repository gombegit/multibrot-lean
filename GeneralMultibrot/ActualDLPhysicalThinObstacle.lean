/-
Pull the genuine normalized thin obstacle and its two neighboring
full fat petals back through one actual earlier physical phase.
The smaller thin island is the complete global polynomial inverse
component at the absolute time p*s, and its two separating
physical attachment marks remain distinct under the whole chart.
-/
module
public import GeneralMultibrot.ActualDLPhysicalFullModelComponent
public import GeneralMultibrot.ActualDLContactChartTransport
public import GeneralMultibrot.ActualDLIteratedAttachment
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.ActualDLPhysicalFullModelComponent GeneralMultibrot.ActualDLContactChartTransport
open GeneralMultibrot.ActualDLIteratedAttachment GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualDLPreimageAttachment GeneralMultibrot.ActualDLFatThinEndpointGeometry
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualDLPhysicalThinObstacle
set_option maxHeartbeats 1900000

/-- Exact global physical thin inverse island with distinct
separating attachments and full preceding/following fat petals.
The old phase and model thin component are the actual complete
ones, rather than arbitrary wake sectors. -/
theorem actual_physical_thin_obstacle {d p s n m:ℕ}(hd:2≤d){c a y:ℂ}
    (hc:c∈multibrotSet d)(ha:a∈multibrotSet d)
    {K Q E R₀ Rminus Rplus:Set ℂ}(hK:IsCompact K)(hKG:K⊆filledJuliaSet d c)
    (hQK:Q⊆K)(hQC:IsCompact Q)(hQp:IsConnected Q)(hQf:IsPreconnected Qᶜ)(hQn:Q.Nontrivial)
    (hQA:AttachedMarked hd c y Q)(hReg:∀j:ℕ,(criticalIter d c)^[j] c≠y)
    (hN:0<n)(hPer:ExactPeriodicPoint d c y m)(hMu:cycleMultiplier d c y m≠0)
    {A:ℝ}(hA:A∈landingAngles d hd c y)(hAP:(phaseAngle A)^(d^n)=phaseAngle A)
    {J:ℂ→ℂ}(hJc:ContinuousOn J K)(hJi:InjOn J K)(hImg:J ''K=filledJuliaSet d a)
    (hInv:MapsTo ((criticalIter d c)^[p]) K K)
    (hConj:∀z∈K,J ((criticalIter d c)^[p] z)=criticalIter d a (J z))
    (hOld:∀z∈K,K=connectedComponentIn (((criticalIter d c)^[p*s])⁻¹'K) z)
    (hER:E⊆R₀)(hRn:E.Nontrivial)(hRG:E⊆filledJuliaSet d a)
    (hRcomp:∀w∈E,E=connectedComponentIn (((criticalIter d a)^[s])⁻¹'(J ''Q)) w)
    (hR0G:R₀⊆filledJuliaSet d a)(hRminusG:Rminus⊆filledJuliaSet d a)(hRplusG:Rplus⊆filledJuliaSet d a)
    (hZ0c:IsCompact (K∩J⁻¹'R₀))(hZ0p:IsConnected (K∩J⁻¹'R₀))
    (hZminus:IsConnected (K∩J⁻¹'Rminus))(hZplus:IsConnected (K∩J⁻¹'Rplus))
    {u v:ℂ}(hRminus:Rminus∩R₀={u})(hRplus:Rplus∩R₀={v})
    (S' T':RaySector hd a)(hNe:S'.x≠T'.x)(hS':S'.x∈E)(hT':T'.x∈E)
    (hMinus:Rminus⊆S'.reg)(hPlus:Rplus⊆T'.reg)
    (hDS':Disjoint E S'.reg)(hDT':Disjoint E T'.reg)
    (hCS':closure S'.reg∩E={S'.x})(hCT':closure T'.reg∩E={T'.x}):
    let W:=K∩J⁻¹'E
    let Z₀:=K∩J⁻¹'R₀
    let Zminus:=K∩J⁻¹'Rminus
    let Zplus:=K∩J⁻¹'Rplus
    W⊆Z₀∧J ''W=E∧IsCompact W∧IsConnected W∧IsPreconnected Wᶜ∧W.Nontrivial∧
    AttachedMarked hd c y W∧(∀z∈W,W=connectedComponentIn (((criticalIter d c)^[p*s])⁻¹'Q) z)∧
    ∃S T:RaySector hd c,S.x≠T.x∧S.x∈W∧T.x∈W∧Zminus⊆S.reg∧Zplus⊆T.reg∧
      Disjoint W S.reg∧Disjoint W T.reg∧closure S.reg∩W={S.x}∧closure T.reg∩W={T.x}∧
      Disjoint Zminus W∧Disjoint Zplus W:=by
  let f:=criticalIter d c
  let W:=K∩J⁻¹'E
  let Z₀:=K∩J⁻¹'R₀
  let Zminus:=K∩J⁻¹'Rminus
  let Zplus:=K∩J⁻¹'Rplus
  obtain ⟨hWK,hWImg,hWc,hWp,hWf,hWn,hWComp⟩:=actual_full_model_component_pullback hd hK hQK hQC hQf
    hJc hJi hImg hInv hConj hOld hRG hRn hRcomp
  change W⊆K at hWK
  change J ''W=E at hWImg
  change IsCompact W at hWc
  change IsConnected W at hWp
  change IsPreconnected Wᶜ at hWf
  change W.Nontrivial at hWn
  change ∀z∈W,W=connectedComponentIn ((f^[p*s])⁻¹'Q) z at hWComp
  have hWZ:W⊆Z₀:=fun z hz=>⟨hz.1,hER hz.2⟩
  obtain ⟨z,hz⟩:=hWn.nonempty
  have hzQ:f^[p*s] z∈Q:=(show z∈(f^[p*s])⁻¹'Q from connectedComponentIn_subset _ _ (hWComp z hz ▸ hz))
  have hMark:=actual_iterate_component_marked_attachment hd hN hc hReg hPer hMu hA hAP hQC hQp hQf hQn (hQK.trans hKG) hQA (p*s) z hzQ
  have hWA:AttachedMarked hd c y W:=by rw[hWComp z hz];exact hMark.2.2.2.2.2
  have hU:u∈Rminus∩R₀:=hRminus.symm ▸ mem_singleton _
  have hV:v∈Rplus∩R₀:=hRplus.symm ▸ mem_singleton _
  obtain ⟨x,hxK,hx⟩:=hImg.symm ▸ hR0G hU.2
  obtain ⟨y₀,hyK,hy⟩:=hImg.symm ▸ hR0G hV.2
  have hxZ:x∈Z₀:=⟨hxK,show J x∈R₀ from hx.symm ▸ hU.2⟩
  have hyZ:y₀∈Z₀:=⟨hyK,show J y₀∈R₀ from hy.symm ▸ hV.2⟩
  have hxW:x∉W:=by
    intro h;exact disjoint_left.1 hDS' (hx ▸ h.2) (hMinus hU.1)
  have hyW:y₀∉W:=by
    intro h;exact disjoint_left.1 hDT' (hy ▸ h.2) (hPlus hV.1)
  obtain ⟨S,hS,_,hxS,hDS,hCS⟩:=hWA x ⟨hKG hxK,hxW⟩
  obtain ⟨T,hT,_,hyT,hDT,hCT⟩:=hWA y₀ ⟨hKG hyK,hyW⟩
  have hZImg:J ''Z₀⊆filledJuliaSet d a:=by rintro _ ⟨v,hv,rfl⟩;exact hR0G hv.2
  have hZKG:Z₀⊆filledJuliaSet d c:=fun v hv=>hKG hv.1
  have hJZ:ContinuousOn J Z₀:=hJc.mono inter_subset_left
  have hJiZ:InjOn J Z₀:=hJi.mono inter_subset_left
  have hNe':S.x≠T.x:=actual_distinct_contacts_pullback hc ha hZ0c hZ0p.isPreconnected hZKG
    hWc hWn.nonempty hWZ subset_rfl hJZ hJiZ hZImg hWImg S T S' T' hS hT hS' hT' hDS hDT hDS' hDT'
    hCS hCT hCS' hCT' ⟨hxZ,hxW⟩ ⟨hyZ,hyW⟩ hxS hyT (hx.symm ▸ hMinus hU.1)
    (hy.symm ▸ hPlus hV.1) hNe
  have hZminusI:Zminus∩Z₀={x}:=by
    ext z;constructor
    · intro hz
      have he:J z=u:=mem_singleton_iff.1 (hRminus ▸ (show J z∈Rminus∩R₀ from ⟨hz.1.2,hz.2.2⟩))
      exact mem_singleton_iff.2 (hJi hz.1.1 hxK (he.trans hx.symm))
    · intro hz;have he:z=x:=mem_singleton_iff.1 hz;subst z
      exact ⟨⟨hxK,show J x∈Rminus from hx.symm ▸ hU.1⟩,hxZ⟩
  have hZplusI:Zplus∩Z₀={y₀}:=by
    ext z;constructor
    · intro hz
      have he:J z=v:=mem_singleton_iff.1 (hRplus ▸ (show J z∈Rplus∩R₀ from ⟨hz.1.2,hz.2.2⟩))
      exact mem_singleton_iff.2 (hJi hz.1.1 hyK (he.trans hy.symm))
    · intro hz;have he:z=y₀:=mem_singleton_iff.1 hz;subst z
      exact ⟨⟨hyK,show J y₀∈Rplus from hy.symm ▸ hV.1⟩,hyZ⟩
  obtain ⟨hSp,hTp,hSD,hTD⟩:=actual_thin_neighbor_petals_in_attachments hc hWZ hZminus.isPreconnected hZplus.isPreconnected
    (inter_subset_left.trans hKG) (inter_subset_left.trans hKG) hZminusI hZplusI S T hS hT hNe' hxS hyT hDS hDT
  exact ⟨hWZ,hWImg,hWc,hWp,hWf,hWn,hWA,hWComp,S,T,hNe',hS,hT,hSp,hTp,hDS,hDT,hCS,hCT,hSD,hTD⟩

end GeneralMultibrot.ActualDLPhysicalThinObstacle

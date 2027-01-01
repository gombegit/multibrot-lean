/- True full compact physical inverse petals carry the actual
marked attachment relation of their genuine target petal. This
supplies every fat attachment premise in the source DL chain. -/
module
public import GeneralMultibrot.ActualDLPhysicalFatWindowContacts
public import GeneralMultibrot.ActualDLIteratedAttachment
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLPhysicalFatWindowContacts
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualDLIteratedAttachment
open GeneralMultibrot.ActualDLPreimageAttachment GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualCoLandingPeriod
namespace GeneralMultibrot.ActualDLFatChainAttachment
set_option maxHeartbeats 1400000

/-- If each true original chain petal is the entire actual relative
inverse component of an actual marked target petal, it has exactly
the genuine attached-sector structure; no chosen finite order
or tree-geometry hypothesis is needed. -/
theorem actual_original_fat_chain_attached {d p q n m:ℕ}{hd:2≤d}{c a y:ℂ}
    (C:Context d p q hd c a)(hN:0<n)
    (hReg:∀j:ℕ,(criticalIter d c)^[j] c≠y)(hPer:ExactPeriodicPoint d c y m)(hMu:cycleMultiplier d c y m≠0)
    {A:ℝ}(hA:A∈landingAngles d hd c y)(hAP:(phaseAngle A)^(d^n)=phaseAngle A)
    {Q:Set ℂ}(hQC:IsCompact Q)(hQP:IsConnected Q)(hQF:IsPreconnected Qᶜ)(hQn:Q.Nontrivial)
    (hQG:Q⊆filledJuliaSet d c)(hQA:AttachedMarked hd c y Q)
    (R:ℕ→Set ℂ)(hRN:∀t,(R t).Nonempty)(hRG:∀t,R t⊆filledJuliaSet d a)
    (hFull:∀t,∀z∈C.K∩C.H⁻¹'R t,C.K∩C.H⁻¹'R t=connectedComponentIn (((criticalIter d c)^[p*t])⁻¹'Q) z):
    ∀t,AttachedMarked hd c y (C.H.symm ''R t)∧Attached hd c (C.H.symm ''R t):=by
  intro t
  obtain ⟨w,hw⟩:=hRN t
  let z:=C.H.symm w
  have hz:C.H.symm ''R t=connectedComponentIn (((criticalIter d c)^[p*t])⁻¹'Q) z:=by
    rw[actual_context_model_subset C (hRG t)]
    exact hFull t z ((actual_context_model_subset C (hRG t)) ▸ mem_image_of_mem _ hw)
  have hzP:z∈connectedComponentIn (((criticalIter d c)^[p*t])⁻¹'Q) z:=hz ▸ mem_image_of_mem _ hw
  have hzQ:(criticalIter d c)^[p*t] z∈Q:=(show z∈((criticalIter d c)^[p*t])⁻¹'Q from connectedComponentIn_subset _ _ hzP)
  have hA' := (actual_iterate_component_marked_attachment hd hN C.hc hReg hPer hMu hA hAP hQC hQP hQF hQn hQG hQA (p*t) z hzQ).2.2.2.2.2
  have hA₀:AttachedMarked hd c y (C.H.symm ''R t):=hz.symm ▸ hA'
  exact ⟨hA₀,fun v hv=>by obtain ⟨S,hS,_,hV,hDis,hCl⟩:=hA₀ v hv;exact ⟨S,hS,hV,hDis,hCl⟩⟩

/-- On the selected original old phase the local noncritical
chart and globally normalized chart are literally equal, so the
proved whole physical inverse component theorem applies without
any new selected-branch assumption. -/
theorem actual_context_local_global_material {d p q:ℕ}{hd:2≤d}{c a:ℂ}(C:Context d p q hd c a)(R:Set ℂ):
    C.K∩C.H⁻¹'R=C.K∩(C.J∘((criticalIter d c)^[p-C.i.val-1]))⁻¹'R:=by
  ext z;constructor
  · rintro ⟨hz,hR⟩;refine ⟨hz,?_⟩;change (C.J∘((criticalIter d c)^[p-C.i.val-1])) z∈R;rw[←C.eq (C.Ksub hz)];exact hR
  · rintro ⟨hz,hR⟩;refine ⟨hz,?_⟩;change C.H z∈R;rw[C.eq (C.Ksub hz)];exact hR

end GeneralMultibrot.ActualDLFatChainAttachment

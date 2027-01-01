/-
Actual thin obstacle in the middle of a c-free fat chain. The two
neighboring whole fat petals are separated by distinct genuine
physical attachment vertices, inherited from the two distinct
beta-preimages in the normalized child model.
-/
module
public import GeneralMultibrot.ActualDLThinChainPullback
public import GeneralMultibrot.ActualDLContactChartTransport
public import GeneralMultibrot.ActualDLIteratedAttachment
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.ActualDLThinChainPullback GeneralMultibrot.ActualDLContactChartTransport
open GeneralMultibrot.ActualDLIteratedAttachment GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualDLPreimageAttachment GeneralMultibrot.ActualDLFatThinEndpointGeometry
open GeneralMultibrot.ActualDLFatRetention GeneralMultibrot.ActualDLStageGeometry
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualDLThinNeighborTransport
set_option maxHeartbeats 1900000

/-- The neighboring actual fat chain contacts map exactly to the old
fixed marked point and its distinct one-step predecessor. -/
theorem actual_chain_mark_images {d:ℕ}{c:ℂ}{R:ℕ→Set ℂ}{w:ℕ→ℂ}
    (hF:∀t,criticalIter d c ''R (t+1)=R t)(hTouch:∀t,R t∩R (t+1)={w t}):
    ∀t:ℕ,(criticalIter d c)^[t] (w t)=w 0:=by
  let f:=criticalIter d c
  intro t
  have hw:w t∈R t∩R (t+1):=(hTouch t).symm ▸ (show w t∈({w t}:Set ℂ) from mem_singleton _)
  have hI:f^[t] ''R t=R 0:=by
    rw[actual_chain_image_before (R:=R) hF t t le_rfl,Nat.sub_self]
  have hI':f^[t] ''R (t+1)=R (0+1):=by
    rw[actual_chain_image_before (R:=R) hF t (t+1) (by omega),show t+1-t=0+1 by omega]
  exact mem_singleton_iff.1 (hTouch 0 ▸ (show f^[t] (w t)∈R 0∩R (0+1) from
    ⟨hI ▸ mem_image_of_mem _ hw.1,hI' ▸ mem_image_of_mem _ hw.2⟩))

/-- At each positive thin-chain index t, the real global full inverse
component W has the exact marked attaching sectors containing the
two full neighboring fat petals. The normalized comparator J∘f^t
is injective on the whole selected fat petal and keeps both contact
limits. -/
theorem actual_thin_neighbor_transport {d e k t p N:ℕ}{hd:2≤d}{he:2≤e}{c a y x β:ℂ}
    (hc:c∈multibrotSet d)(ha:a∈multibrotSet e)
    {R:ℕ→Set ℂ}{w:ℕ→ℂ}
    (hC:∀s,IsCompact (R s)∧IsConnected (R s))(hN:∀s,(R s).Nontrivial)
    (hG:∀s,R s⊆filledJuliaSet d c)
    (hF:∀s,criticalIter d c ''R (s+1)=R s)(hNo:∀s,c∉R s)(hFull:IsPreconnected (R 0)ᶜ)
    (hTouch:∀s,R s∩R (s+1)={w s})(hw0:w 0=x)(hx:criticalIter d c x=β)
    (ht:0<t)
    {E Q E':Set ℂ}(hE0:E⊆R 0)(hEc:IsCompact E)(hEp:IsConnected E)(hEf:IsPreconnected Eᶜ)(hEn:E.Nontrivial)
    (hEcomp:∀z∈E,E=connectedComponentIn (((criticalIter d c)^[k])⁻¹'Q) z)
    (hQC:IsCompact Q)(hQp:IsConnected Q)(hQf:IsPreconnected Qᶜ)(hQn:Q.Nontrivial)(hQG:Q⊆filledJuliaSet d c)
    (hQA:AttachedMarked hd c y Q)
    (hReg:∀r:ℕ,(criticalIter d c)^[r] c≠y)(hN0:0<N)(hPer:ExactPeriodicPoint d c y p)
    (hMu:cycleMultiplier d c y p≠0){A:ℝ}(hA:A∈landingAngles d hd c y)(hAP:(phaseAngle A)^(d^N)=phaseAngle A)
    (J:ℂ≃ₜℂ)(hJR:J ''R 0⊆filledJuliaSet e a)(hJE:J ''E=E')
    (S' T':RaySector he a)(hS':S'.x∈E')(hT':T'.x∈E')(hNe:S'.x≠T'.x)
    (hD'S:Disjoint E' S'.reg)(hD'T:Disjoint E' T'.reg)
    (hCl'S:closure S'.reg∩E'={S'.x})(hCl'T:closure T'.reg∩E'={T'.x})
    (hβJ:J β∈S'.reg)(hxJ:J x∈T'.reg):
    let f:=criticalIter d c
    let W:=R t∩(f^[t])⁻¹'E
    IsCompact W∧IsConnected W∧IsPreconnected Wᶜ∧W.Nontrivial∧AttachedMarked hd c y W∧
    (∀z∈W,W=connectedComponentIn ((f^[t+k])⁻¹'Q) z)∧
    ∃S T:RaySector hd c,S.x≠T.x∧S.x∈W∧T.x∈W∧
      R (t-1)⊆S.reg∧R (t+1)⊆T.reg∧Disjoint W S.reg∧Disjoint W T.reg∧
      closure S.reg∩W={S.x}∧closure T.reg∩W={T.x}∧
      Disjoint (R (t-1)) W∧Disjoint (R (t+1)) W:=by
  let f:=criticalIter d c
  let W:=R t∩(f^[t])⁻¹'E
  let T₀:ℂ→ℂ:=J∘f^[t]
  obtain ⟨hGeo,hComp,hBij⟩:=actual_cfree_thin_chain_full_components hd hC hN hF hNo hFull hE0 hEc hEp hEf hEn hEcomp
  obtain ⟨hFW,hWc,hWp,hWf,hWn⟩:=hGeo t
  change f^[t] ''W=E at hFW
  change IsCompact W at hWc
  change IsConnected W at hWp
  change IsPreconnected Wᶜ at hWf
  change W.Nontrivial at hWn
  have hWComp:∀z∈W,W=connectedComponentIn ((f^[t+k])⁻¹'Q) z:=hComp t
  have hWR:W⊆R t:=inter_subset_left
  have hWG:W⊆filledJuliaSet d c:=hWR.trans (hG t)
  obtain ⟨z,hz⟩:=hWn.nonempty
  have hzQ:f^[t+k] z∈Q:=(show z∈(f^[t+k])⁻¹'Q from connectedComponentIn_subset _ _ (hWComp z hz ▸ hz))
  have hMark:=actual_iterate_component_marked_attachment hd hN0 hc hReg hPer hMu hA hAP hQC hQp hQf hQn hQG hQA (t+k) z hzQ
  have hWA:AttachedMarked hd c y W:=by
    rw[hWComp z hz];exact hMark.2.2.2.2.2
  have hWImg:T₀ ''W=E':=by change (J∘f^[t]) ''W=E';rw[image_comp,hFW,hJE]
  have hPImg:T₀ ''R t⊆filledJuliaSet e a:=by
    change (J∘f^[t]) ''R t⊆filledJuliaSet e a
    rw[image_comp,(hBij t).image_eq];exact hJR
  have hwLast:w t∈R t∩R (t+1):=(hTouch t).symm ▸ mem_singleton _
  have hPrev:R (t-1)∩R t={w (t-1)}:=by
    have h:=hTouch (t-1)
    rwa[show t-1+1=t by omega] at h
  have hwPrev:w (t-1)∈R (t-1)∩R t:=hPrev.symm ▸ mem_singleton _
  have hWim:=actual_chain_mark_images (d:=d) (c:=c) (R:=R) (w:=w) hF hTouch
  have hTLast:T₀ (w t)=J x:=by change J (f^[t] (w t))=J x;rw[hWim,hw0]
  have hTPrev:T₀ (w (t-1))=J β:=by
    change J (f^[t] (w (t-1)))=J β
    have heq:f^[t] (w (t-1))=f (f^[t-1] (w (t-1))):=by
      calc
        f^[t] (w (t-1))=f^[(t-1).succ] (w (t-1)):=by rw[show (t-1).succ=t by omega]
        _=_:=iterate_succ_apply' f (t-1) (w (t-1))
    rw[heq,hWim,hw0];exact congrArg J hx
  have hPrevNo:w (t-1)∉W:=by
    intro h;have he:T₀ (w (t-1))∈E':=hWImg ▸ mem_image_of_mem _ h
    rw[hTPrev] at he;exact disjoint_left.1 hD'S he hβJ
  have hLastNo:w t∉W:=by
    intro h;have he:T₀ (w t)∈E':=hWImg ▸ mem_image_of_mem _ h
    rw[hTLast] at he;exact disjoint_left.1 hD'T he hxJ
  obtain ⟨S,hS,_,hwS,hDS,hClS⟩:=hWA (w (t-1)) ⟨hG t hwPrev.2,hPrevNo⟩
  obtain ⟨T,hT,_,hwT,hDT,hClT⟩:=hWA (w t) ⟨hG t hwLast.1,hLastNo⟩
  have hTc:ContinuousOn T₀ (R t):=(J.continuous.comp (return_continuous d c t)).continuousOn
  have hTi:InjOn T₀ (R t):=fun u hu v hv h=>(hBij t).injOn hu hv (J.injective h)
  have hST:S.x≠T.x:=actual_distinct_contacts_pullback hc ha (hC t).1 (hC t).2.isPreconnected (hG t)
    hWc hWn.nonempty hWR subset_rfl hTc hTi hPImg hWImg S T S' T' hS hT hS' hT' hDS hDT hD'S hD'T
    hClS hClT hCl'S hCl'T ⟨hwPrev.2,hPrevNo⟩ ⟨hwLast.1,hLastNo⟩ hwS hwT
    (hTPrev.symm ▸ hβJ) (hTLast.symm ▸ hxJ) hNe
  have hRt:R (t+1)∩R t={w t}:=by rw[inter_comm,hTouch]
  obtain ⟨hSp,hTp,hSD,hTD⟩:=actual_thin_neighbor_petals_in_attachments hc hWR (hC (t-1)).2.isPreconnected
    (hC (t+1)).2.isPreconnected (hG (t-1)) (hG (t+1)) hPrev hRt S T hS hT hST hwS hwT hDS hDT
  exact ⟨hWc,hWp,hWf,hWn,hWA,hWComp,S,T,hST,hS,hT,hSp,hTp,hDS,hDT,hClS,hClT,hSD,hTD⟩

end GeneralMultibrot.ActualDLThinNeighborTransport

/-
Normalize an actual compact inverse island and pull it back as the
ENTIRE global physical inverse component. This applies at any
arbitrarily later reduced time and does not mistake a clipped
hybrid image for a whole polynomial preimage component.
-/
module
public import GeneralMultibrot.ActualDLHybridInverseComponents
public import GeneralMultibrot.ActualPreimageFullness
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.ActualDLHybridInverseComponents GeneralMultibrot.ActualPreimageFullness
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualFineIslandComponentChain
namespace GeneralMultibrot.ActualDLPhysicalFullModelComponent
set_option maxHeartbeats 1400000

theorem actual_compact_chart_homeomorph {K L:Set ℂ}{J:ℂ→ℂ}(hK:IsCompact K)
    (hJ:ContinuousOn J K)(hInj:InjOn J K)(hImg:J ''K=L):
    ∃e:K≃ₜL,∀z:K,(e z:ℂ)=J z:=by
  let g:K→L:=fun z=>⟨J z,hImg ▸ mem_image_of_mem J z.2⟩
  have hgc:Continuous g:=(continuousOn_iff_continuous_domRestrict.mp hJ).subtype_mk _
  have hgi:Injective g:=fun u v he=>Subtype.ext (hInj u.2 v.2 (congrArg Subtype.val he))
  have hgs:Surjective g:=by
    intro w;obtain ⟨u,hu,he⟩:w.val∈J ''K:=hImg.symm ▸ w.2
    exact ⟨⟨u,hu⟩,Subtype.ext he⟩
  haveI:CompactSpace K:=isCompact_iff_compactSpace.mp hK
  let e:K≃ₜL:=(Equiv.ofBijective g ⟨hgi,hgs⟩).toHomeomorphOfContinuousClosed hgc hgc.isClosedMap
  exact ⟨e,fun _=>rfl⟩

/-- Pull back a true normalized inverse component into the fixed
old phase and recover its full actual global connected component
for the prescribed absolute time. -/
theorem actual_full_model_component_pullback {d p s:ℕ}(hd:2≤d){c a:ℂ}
    {K Q R:Set ℂ}(hK:IsCompact K)(hQK:Q⊆K)(hQC:IsCompact Q)(hQf:IsPreconnected Qᶜ)
    {J:ℂ→ℂ}(hJc:ContinuousOn J K)(hJi:InjOn J K)(hImg:J ''K=filledJuliaSet d a)
    (hInv:MapsTo ((criticalIter d c)^[p]) K K)
    (hConj:∀z∈K,J ((criticalIter d c)^[p] z)=criticalIter d a (J z))
    (hOld:∀z∈K,K=connectedComponentIn (((criticalIter d c)^[p*s])⁻¹'K) z)
    (hRG:R⊆filledJuliaSet d a)(hRn:R.Nontrivial)
    (hRcomp:∀w∈R,R=connectedComponentIn (((criticalIter d a)^[s])⁻¹'(J ''Q)) w):
    let P:=K∩J⁻¹'R
    P⊆K∧J ''P=R∧IsCompact P∧IsConnected P∧IsPreconnected Pᶜ∧P.Nontrivial∧
      ∀z∈P,P=connectedComponentIn (((criticalIter d c)^[p*s])⁻¹'Q) z:=by
  let f:=criticalIter d c
  let F:=f^[p]
  let g:=criticalIter d a
  let P:=K∩J⁻¹'R
  obtain ⟨e,he⟩:=actual_compact_chart_homeomorph hK hJc hJi hImg
  have hPK:P⊆K:=inter_subset_left
  have hPR:J ''P=R:=by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨z,hz,rfl⟩;exact hz.2
    · intro w hw
      obtain ⟨z,hz,hEq⟩:=hImg.symm ▸ hRG hw
      exact ⟨z,⟨hz,show J z∈R from hEq.symm ▸ hw⟩,hEq⟩
  have hIter:∀k:ℕ,∀z∈K,J (F^[k] z)=g^[k] (J z):=by
    intro k;induction k with
    | zero=>intro z hz;rfl
    | succ k ih=>intro z hz;rw[iterate_succ_apply',iterate_succ_apply',hConj _ ((hInv.iterate k) hz),ih _ hz]
  have hConjS(z:ℂ)(hz:z∈K):J (f^[p*s] z)=g^[s] (J z):=by rw[iterate_mul];exact hIter _ _ hz
  have hPComp:∀z∈P,P=connectedComponentIn ((f^[p*s])⁻¹'Q) z:=by
    intro z hz
    have hRz:R=connectedComponentIn ((g^[s])⁻¹'(J ''Q)) (J z):=hRcomp _ hz.2
    have hJz:g^[s] (J z)∈J ''Q:=
      (show J z∈(g^[s])⁻¹'(J ''Q) from connectedComponentIn_subset _ _ (hRz ▸ hz.2))
    rw[←hConjS z hz.1] at hJz
    obtain ⟨v,hv,hEq⟩:=hJz
    have hFzK:f^[p*s] z∈K:=by rw[iterate_mul];exact (hInv.iterate s) hz.1
    have hzQ:f^[p*s] z∈Q:=hJi (hQK hv) hFzK hEq ▸ hv
    obtain ⟨hSK,hJR,hMem⟩:=actual_hybrid_model_inverse_component hQK e he hJc hJi hImg hInv hConj hz.1 hzQ (hOld _ hz.1) hd
    ext x;constructor
    · intro hx;exact (hMem x hx.1).2 (hRz ▸ hx.2)
    · intro hx;exact ⟨hSK hx,hRz.symm ▸ (hMem x (hSK hx)).1 hx⟩
  obtain ⟨u,hu,v,hv,hne⟩:=hRn
  obtain ⟨z,hz,hzu⟩:=hPR.symm ▸ hu
  obtain ⟨w,hw,hwv⟩:=hPR.symm ▸ hv
  have hPN:P.Nontrivial:=⟨z,hz,w,hw,fun h=>hne (hzu.symm.trans ((congrArg J h).trans hwv))⟩
  have hPre:f^[p*s] z∈Q:=(show z∈(f^[p*s])⁻¹'Q from connectedComponentIn_subset _ _ (hPComp z hz ▸ hz))
  have hGeo:=actual_inverse_component_compact_full hd c hQC hQf hPre
  refine ⟨hPK,hPR,?_,?_,?_,hPN,hPComp⟩
  · change IsCompact P;rw[hPComp z hz];exact hGeo.1
  · change IsConnected P;rw[hPComp z hz];exact hGeo.2.1
  · change IsPreconnected Pᶜ;rw[hPComp z hz];exact hGeo.2.2

/-- All later reduced inverse times for a literal model chain are
exact physical full components. Contact and disjointness pull back
under the same single chart, preserving all marked physical points. -/
theorem actual_full_model_chain_pullback {d p:ℕ}(hd:2≤d){c a:ℂ}{K:Set ℂ}
    (hK:IsCompact K){J:ℂ→ℂ}(hJc:ContinuousOn J K)(hJi:InjOn J K)
    (hImg:J ''K=filledJuliaSet d a)(hInv:MapsTo ((criticalIter d c)^[p]) K K)
    (hConj:∀z∈K,J ((criticalIter d c)^[p] z)=criticalIter d a (J z))
    (hOld:∀s:ℕ,∀z∈K,K=connectedComponentIn (((criticalIter d c)^[p*s])⁻¹'K) z)
    (R Q:ℕ→Set ℂ)(hQK:∀s,Q s⊆K)(hQC:∀s,IsCompact (Q s))(hQf:∀s,IsPreconnected (Q s)ᶜ)
    (hRG:∀t,R t⊆filledJuliaSet d a)(hRn:∀t,(R t).Nontrivial)
    (hRcomp:∀t s,t≤s→∀z∈R t,R t=connectedComponentIn (((criticalIter d a)^[s])⁻¹'(J ''Q (s-t))) z):
    let P:ℕ→Set ℂ:=fun t=>K∩J⁻¹'R t
    (∀t,J ''P t=R t∧IsCompact (P t)∧IsConnected (P t)∧IsPreconnected (P t)ᶜ∧(P t).Nontrivial)∧
    ∀t s,t≤s→∀z∈P t,P t=connectedComponentIn (((criticalIter d c)^[p*s])⁻¹'Q (s-t)) z:=by
  let P:ℕ→Set ℂ:=fun t=>K∩J⁻¹'R t
  have hAll(t s:ℕ)(h:t≤s):P t⊆K∧J ''P t=R t∧IsCompact (P t)∧IsConnected (P t)∧IsPreconnected (P t)ᶜ∧(P t).Nontrivial∧
      ∀z∈P t,P t=connectedComponentIn (((criticalIter d c)^[p*s])⁻¹'Q (s-t)) z:=
    actual_full_model_component_pullback hd hK (hQK _) (hQC _) (hQf _) hJc hJi hImg hInv hConj (hOld s)
      (hRG t) (hRn t) (hRcomp t s h)
  exact ⟨fun t=>⟨(hAll t t le_rfl).2.1,(hAll t t le_rfl).2.2.1,(hAll t t le_rfl).2.2.2.1,
    (hAll t t le_rfl).2.2.2.2.1,(hAll t t le_rfl).2.2.2.2.2.1⟩,fun t s hs=>(hAll t s hs).2.2.2.2.2.2⟩

end GeneralMultibrot.ActualDLPhysicalFullModelComponent

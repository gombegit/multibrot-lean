/-
A thin normalized backward bush in the critical petal pulls back
through the actual unramified backward fat chain as a full
physical inverse component, including the exact longer time.
No arbitrary local clipped component or chosen inverse sheet.
-/
module
public import GeneralMultibrot.ActualDLPhysicalFullModelComponent
public import GeneralMultibrot.ActualDLTrueChainComponents
public import GeneralMultibrot.ActualDLFatRetention
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.ActualDLPhysicalFullModelComponent GeneralMultibrot.ActualDLTrueChainComponents
open GeneralMultibrot.ActualDLFatRetention GeneralMultibrot.ActualFineIslandComponentChain
open GeneralMultibrot.ActualFineIslandLocalDegree GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualDLThinChainPullback
set_option maxHeartbeats 1700000

/-- Every actual c-free backward chain has the true univalent
restriction of the entire t-fold polynomial onto its base petal. -/
theorem actual_cfree_chain_bijOn {d:ℕ}(hd:2≤d)(c:ℂ){R:ℕ→Set ℂ}
    (hC:∀t,IsCompact (R t)∧IsConnected (R t))(hN:∀t,(R t).Nontrivial)
    (hF:∀t,criticalIter d c ''R (t+1)=R t)(hNo:∀t,c∉R t)
    (hFull:IsPreconnected (R 0)ᶜ):
    (∀t,IsPreconnected (R t)ᶜ)∧
    (∀t,∀x∈R t,R t=connectedComponentIn (((criticalIter d c)^[t])⁻¹'R 0) x)∧
    ∀t,BijOn ((criticalIter d c)^[t]) (R t) (R 0):=by
  let f:=criticalIter d c
  obtain ⟨hRf,hStep,hAll⟩:=actual_connected_inverse_petals_full_components hd c hC hN hF hNo hFull
  have hB(t:ℕ):BijOn f (R (t+1)) (R t):=by
    obtain ⟨x,hx⟩:=(hN (t+1)).nonempty
    have hxT:f x∈R t:=hF t ▸ mem_image_of_mem _ hx
    rw[hStep t x hx]
    exact (actual_one_step_fine_island_shape hd c (hC t).1 (hC t).2 (hRf t) (hN t) hxT).2 (hNo t)
  refine ⟨hRf,hAll,?_⟩
  intro t;induction t with
  | zero=>simpa only[iterate_zero] using bijOn_id (R 0)
  | succ t ih=>rw[iterate_succ];exact ih.comp (hB t)

/-- Restrict a true global inverse petal to a compact full connected
subcontinuum of its target via its actual bijective return. The
result is the ENTIRE connected component of the smaller inverse. -/
theorem actual_subcontinuum_inverse_component {d t:ℕ}(hd:2≤d){c:ℂ}
    {P K E:Set ℂ}(hP:IsCompact P)(hEK:E⊆K)(hEc:IsCompact E)(hEp:IsConnected E)
    (hEf:IsPreconnected Eᶜ)(hEn:E.Nontrivial)
    (hB:BijOn ((criticalIter d c)^[t]) P K)
    (hOld:∀z∈P,P=connectedComponentIn (((criticalIter d c)^[t])⁻¹'K) z):
    let F:=(criticalIter d c)^[t]
    let W:=P∩F⁻¹'E
    F ''W=E∧IsCompact W∧IsConnected W∧IsPreconnected Wᶜ∧W.Nontrivial∧
      ∀z∈W,W=connectedComponentIn (F⁻¹'E) z:=by
  let F:=(criticalIter d c)^[t]
  let W:=P∩F⁻¹'E
  have hFc:=return_continuous d c t
  have hImg:F ''P=K:=hB.image_eq
  obtain ⟨e,he⟩:=actual_compact_chart_homeomorph hP hFc.continuousOn hB.injOn hImg
  let U:Set K:=(Subtype.val)⁻¹'E
  have hUp:IsPreconnected U:=by
    rw[←IsInducing.subtypeVal.isPreconnected_image,Subtype.image_preimage_coe,inter_eq_right.2 hEK]
    exact hEp.isPreconnected
  have hEq:W=((Subtype.val:P→ℂ)∘e.symm) ''U:=by
    ext z;constructor
    · intro hz
      refine ⟨e ⟨z,hz.1⟩,?_,?_⟩
      · change (e ⟨z,hz.1⟩:ℂ)∈E;rw[he];exact hz.2
      · simp
    · rintro ⟨w,hw,rfl⟩
      refine ⟨(e.symm w).2,?_⟩
      change ((criticalIter d c)^[t]) (e.symm w)∈E
      rw[←he (e.symm w),e.apply_symm_apply];exact hw
  have hWp:IsPreconnected W:=by rw[hEq];exact hUp.image _ (continuous_subtype_val.comp e.symm.continuous).continuousOn
  have hFW:F ''W=E:=by
    ext z;constructor
    · rintro ⟨w,hw,rfl⟩;exact hw.2
    · intro hz;obtain ⟨w,hw,hW⟩:=hB.surjOn (hEK hz)
      have hW':F w=z:=hW
      exact ⟨w,⟨hw,show F w∈E from hW'.symm ▸ hz⟩,hW'⟩
  have hComp:∀z∈W,W=connectedComponentIn (F⁻¹'E) z:=by
    intro z hz
    refine subset_antisymm (hWp.subset_connectedComponentIn hz inter_subset_right) ?_
    intro w hw
    refine ⟨?_,connectedComponentIn_subset _ _ hw⟩
    exact (hOld z hz.1).symm ▸ connectedComponentIn_mono _ (preimage_mono hEK) hw
  obtain ⟨x,hx,y,hy,hne⟩:=hEn
  obtain ⟨u,hu,huEq⟩:=hFW.symm ▸ hx
  obtain ⟨v,hv,hvEq⟩:=hFW.symm ▸ hy
  have hWn:W.Nontrivial:=⟨u,hu,v,hv,fun h=>hne (huEq.symm.trans ((congrArg F h).trans hvEq))⟩
  have hGeo:=actual_inverse_component_compact_full hd c hEc hEf hu.2
  refine ⟨hFW,?_,?_,?_,hWn,hComp⟩
  · change IsCompact W;rw[hComp u hu];exact hGeo.1
  · change IsConnected W;rw[hComp u hu];exact hGeo.2.1
  · change IsPreconnected Wᶜ;rw[hComp u hu];exact hGeo.2.2

/-- Exact thin component transfer through the full backward fat
chain, at the true total number t+k of polynomial iterates. -/
theorem actual_cfree_thin_chain_full_components {d k:ℕ}(hd:2≤d){c:ℂ}
    {R:ℕ→Set ℂ}
    (hC:∀t,IsCompact (R t)∧IsConnected (R t))(hN:∀t,(R t).Nontrivial)
    (hF:∀t,criticalIter d c ''R (t+1)=R t)(hNo:∀t,c∉R t)
    (hFull:IsPreconnected (R 0)ᶜ)
    {E Q:Set ℂ}(hE0:E⊆R 0)(hEc:IsCompact E)(hEp:IsConnected E)(hEf:IsPreconnected Eᶜ)(hEn:E.Nontrivial)
    (hEcomp:∀z∈E,E=connectedComponentIn (((criticalIter d c)^[k])⁻¹'Q) z):
    let f:=criticalIter d c
    let W:ℕ→Set ℂ:=fun t=>R t∩(f^[t])⁻¹'E
    (∀t, f^[t] ''W t=E∧IsCompact (W t)∧IsConnected (W t)∧IsPreconnected (W t)ᶜ∧(W t).Nontrivial)∧
    (∀t,∀z∈W t,W t=connectedComponentIn ((f^[t+k])⁻¹'Q) z)∧
    (∀t,BijOn (f^[t]) (R t) (R 0)):=by
  let f:=criticalIter d c
  let W:ℕ→Set ℂ:=fun t=>R t∩(f^[t])⁻¹'E
  obtain ⟨_,hAll,hB⟩:=actual_cfree_chain_bijOn hd c hC hN hF hNo hFull
  have hGeo(t:ℕ):f^[t] ''W t=E∧IsCompact (W t)∧IsConnected (W t)∧IsPreconnected (W t)ᶜ∧(W t).Nontrivial∧
      ∀z∈W t,W t=connectedComponentIn ((f^[t])⁻¹'E) z:=
    actual_subcontinuum_inverse_component hd (hC t).1 hE0 hEc hEp hEf hEn (hB t) (hAll t)
  refine ⟨fun t=>⟨(hGeo t).1,(hGeo t).2.1,(hGeo t).2.2.1,(hGeo t).2.2.2.1,(hGeo t).2.2.2.2.1⟩,?_,hB⟩
  intro t z hz
  have hzE:f^[t] z∈E:=hz.2
  have hEz:=hEcomp _ hzE
  have hzQ:f^[k] (f^[t] z)∈Q:=(show f^[t] z∈(f^[k])⁻¹'Q from connectedComponentIn_subset _ _ (hEz ▸ hzE))
  have h:=actual_inverse_component_compose (return_continuous d c t) hzQ
  rw[show t+k=k+t by omega,iterate_add,h,←hEz]
  exact (hGeo t).2.2.2.2.2 z hz

end GeneralMultibrot.ActualDLThinChainPullback

/- A true connected full compact target pruning that retains every
actual critical orbit value lying in the selected original cap
has a connected full selected inverse under ANY iterate. This
follows by the exact one-step critical/regular component shape:
at a critical step the smaller target still contains c, and at
a regular step the full component is bijective. No abstract
monodromy or independently chosen connected seed is required. -/
module
public import GeneralMultibrot.ActualFineIslandComponentChain
public import GeneralMultibrot.ActualDLThinInversePetalFamily
public import GeneralMultibrot.ActualDLPrunedCriticalValues
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.ActualFineIslandLocalDegree GeneralMultibrot.ActualFineIslandComponentChain
open GeneralMultibrot.ActualDLThinInversePetalFamily GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualDLPrunedInverseConnected
set_option maxHeartbeats 1900000

/-- A genuine full inverse component of a nontrivial compact
continuum is nontrivial, since it maps onto that actual target. -/
theorem actual_full_inverse_component_nontrivial {d t:ℕ}(hd:2≤d){c:ℂ}
    {T:Set ℂ}(hT:IsCompact T)(hTc:IsConnected T)(hTf:IsPreconnected Tᶜ)(hTn:T.Nontrivial)
    {x:ℂ}(hx:(criticalIter d c)^[t] x∈T):
    (connectedComponentIn (((criticalIter d c)^[t])⁻¹'T) x).Nontrivial:=by
  have hOnto:=actual_iterate_full_component_surj hd c hT hTc hTf hTn t x hx
  obtain ⟨u,hu,v,hv,hne⟩:=hTn
  obtain ⟨a,ha,hea⟩:=hOnto.symm ▸ hu
  obtain ⟨b,hb,heb⟩:=hOnto.symm ▸ hv
  exact ⟨a,ha,b,hb,fun h=>hne (hea.symm.trans ((congrArg ((criticalIter d c)^[t]) h).trans heb))⟩

/-- Exact one-step inverse of a smaller full continuum inside a
chosen physical compact component. -/
theorem actual_one_step_pruned_component {d:ℕ}(hd:2≤d){c:ℂ}
    {L T:Set ℂ}(hL:IsCompact L)(hLc:IsConnected L)(hLf:IsPreconnected Lᶜ)(hLn:L.Nontrivial)
    (hT:IsCompact T)(hTc:IsConnected T)(hTf:IsPreconnected Tᶜ)(hTn:T.Nontrivial)
    (hTL:T⊆L)(hRet:c∈L→c∈T){x:ℂ}(hx:criticalIter d c x∈T):
    connectedComponentIn ((criticalIter d c)⁻¹'L) x∩(criticalIter d c)⁻¹'T=
      connectedComponentIn ((criticalIter d c)⁻¹'T) x:=by
  let f:=criticalIter d c
  let A:=connectedComponentIn (f⁻¹'L) x
  let B:=connectedComponentIn (f⁻¹'T) x
  have hBA:B⊆A:=connectedComponentIn_mono x (preimage_mono hTL)
  have hBT:B⊆f⁻¹'T:=connectedComponentIn_subset _ _
  refine subset_antisymm ?_ (fun z hz=>⟨hBA hz,hBT hz⟩)
  obtain ⟨hCrit,hReg⟩:=actual_one_step_fine_island_shape hd c hL hLc hLf hLn (hTL hx)
  obtain ⟨hCrit',hReg'⟩:=actual_one_step_fine_island_shape hd c hT hTc hTf hTn hx
  by_cases hc:c∈L
  · change A∩f⁻¹'T⊆B
    rw[show B=f⁻¹'T from hCrit' (hRet hc)]
    exact inter_subset_right
  · intro z hz
    obtain ⟨v,hv,he⟩:∃v∈B,f v=f z:=(hReg' (fun h=>hc (hTL h))).surjOn hz.2
    exact (hReg hc).injOn (hBA hv) hz.1 he ▸ hv

/-- Exact all-iterate smaller target inverse inside any prescribed
actual older full component, anchored at any preimage of the
smaller target. Critical value retention is the literal actual
finite postcritical set, not the complete global fibre. -/
theorem actual_pruned_component_eq {d:ℕ}(hd:2≤d){c:ℂ}
    {L T:Set ℂ}(hL:IsCompact L)(hLc:IsConnected L)(hLf:IsPreconnected Lᶜ)(hLn:L.Nontrivial)
    (hT:IsCompact T)(hTc:IsConnected T)(hTf:IsPreconnected Tᶜ)(hTn:T.Nontrivial)(hTL:T⊆L):
    ∀t:ℕ,(L∩criticalValueSet d c t⊆T)→∀x:ℂ,(criticalIter d c)^[t] x∈T→
    connectedComponentIn (((criticalIter d c)^[t])⁻¹'L) x∩((criticalIter d c)^[t])⁻¹'T=
      connectedComponentIn (((criticalIter d c)^[t])⁻¹'T) x:=by
  let f:=criticalIter d c
  intro t
  induction t with
  | zero=>
    intro _ x hx
    change x∈T at hx
    have hLT:connectedComponentIn T x=T:=subset_antisymm (connectedComponentIn_subset _ _)
      (hTc.isPreconnected.subset_connectedComponentIn hx subset_rfl)
    have hLL:connectedComponentIn L x=L:=subset_antisymm (connectedComponentIn_subset _ _)
      (hLc.isPreconnected.subset_connectedComponentIn (hTL hx) subset_rfl)
    simpa only[iterate_zero,id_eq,preimage_id,hLT,hLL,inter_eq_right.mpr hTL]
  | succ t ih=>
    intro hRet x hx
    have hxT:f^[t] (f x)∈T:=by simpa only[iterate_succ_apply] using hx
    let L₁:=connectedComponentIn ((f^[t])⁻¹'L) (f x)
    let T₁:=connectedComponentIn ((f^[t])⁻¹'T) (f x)
    have hL₁:=actual_inverse_component_compact_full hd c hL hLf (hTL hxT)
    have hT₁:=actual_inverse_component_compact_full hd c hT hTf hxT
    have hL₁n:L₁.Nontrivial:=actual_full_inverse_component_nontrivial hd hL hLc hLf hLn (hTL hxT)
    have hT₁n:T₁.Nontrivial:=actual_full_inverse_component_nontrivial hd hT hTc hTf hTn hxT
    have hT₁L:T₁⊆L₁:=connectedComponentIn_mono _ (preimage_mono hTL)
    have hRet':L∩criticalValueSet d c t⊆T:=fun z hz=>hRet ⟨hz.1,by
      obtain ⟨r,hr,rfl⟩:=hz.2;exact ⟨r,⟨hr.1,hr.2.trans (Nat.le_succ _)⟩,rfl⟩⟩
    have hEq:L₁∩(f^[t])⁻¹'T=T₁:=ih hRet' (f x) hxT
    have hRet₁:c∈L₁→c∈T₁:=by
      intro hc
      have hFL:f^[t] c∈L:=connectedComponentIn_subset ((f^[t])⁻¹'L) (f x) hc
      have hCV:f^[t] c∈criticalValueSet d c (t+1):=by
        refine ⟨t+1,⟨by omega,le_rfl⟩,?_⟩
        change f^[t+1] 0=f^[t] c
        rw[iterate_succ_apply,show f 0=c from criticalIter_zero (by omega:0<d) c]
      exact hEq ▸ (show c∈L₁∩(f^[t])⁻¹'T from ⟨hc,hRet ⟨hFL,hCV⟩⟩)
    have hxT₁:f x∈T₁:=mem_connectedComponentIn hxT
    have h₁:=actual_one_step_pruned_component hd hL₁.1 hL₁.2.1 hL₁.2.2 hL₁n
      hT₁.1 hT₁.2.1 hT₁.2.2 hT₁n hT₁L hRet₁ hxT₁
    have hf:Continuous f:=by simpa only[iterate_one] using return_continuous d c 1
    have hC₁:connectedComponentIn ((f^[t+1])⁻¹'L) x=connectedComponentIn (f⁻¹'L₁) x:=by
      rw[iterate_succ];exact actual_inverse_component_compose hf (hTL hxT)
    have hC₂:connectedComponentIn ((f^[t+1])⁻¹'T) x=connectedComponentIn (f⁻¹'T₁) x:=by
      rw[iterate_succ];exact actual_inverse_component_compose hf hxT
    rw[hC₁,hC₂,←h₁]
    change (connectedComponentIn (f⁻¹'L₁) x)∩((f^[t+1])⁻¹'T)=(connectedComponentIn (f⁻¹'L₁) x)∩f⁻¹'T₁
    ext z;constructor
    · rintro ⟨hz,ht⟩
      have hzL:f z∈L₁:=connectedComponentIn_subset (f⁻¹'L₁) x hz
      have hzT:f^[t] (f z)∈T:=by
        change (f^[t+1]) z∈T at ht
        rw[iterate_succ_apply] at ht;exact ht
      exact ⟨hz,show f z∈T₁ from hEq ▸ (show f z∈L₁∩(f^[t])⁻¹'T from ⟨hzL,hzT⟩)⟩
    · rintro ⟨hz,ht⟩
      have h:f z∈L₁∩(f^[t])⁻¹'T:=hEq.symm ▸ ht
      refine ⟨hz,?_⟩
      change f^[t+1] z∈T
      rw[iterate_succ_apply];exact h.2

/-- The entire selected compact inverse of a critical-value
retaining pruning is compact, connected and full, with no seed
condition. The original older cap can be anchored independently.
-/ 
theorem actual_pruned_inverse_connected {d t:ℕ}(hd:2≤d){c:ℂ}
    {K L T:Set ℂ}(hL:IsCompact L)(hLc:IsConnected L)(hLf:IsPreconnected Lᶜ)(hLn:L.Nontrivial)
    (hT:IsCompact T)(hTc:IsConnected T)(hTf:IsPreconnected Tᶜ)(hTn:T.Nontrivial)
    (hTL:T⊆L)(hRet:L∩criticalValueSet d c t⊆T)
    {x:ℂ}(hx:(criticalIter d c)^[t] x∈L)(hK:K=connectedComponentIn (((criticalIter d c)^[t])⁻¹'L) x):
    let F:=(criticalIter d c)^[t]
    let W:=K∩F⁻¹'T
    IsCompact W∧IsConnected W∧IsPreconnected Wᶜ∧W.Nontrivial∧F ''W=T∧
      ∀z∈W,W=connectedComponentIn (F⁻¹'T) z:=by
  let F:=(criticalIter d c)^[t]
  let W:=K∩F⁻¹'T
  obtain ⟨w,hw⟩:=hTn.nonempty
  have hKL:F ''K=L:=by rw[hK];exact actual_iterate_full_component_surj hd c hL hLc hLf hLn t x hx
  obtain ⟨z,hz,he⟩:=hKL.symm ▸ hTL hw
  have hzT:F z∈T:=he.symm ▸ hw
  have hKz:K=connectedComponentIn (F⁻¹'L) z:=hK.trans (connectedComponentIn_eq (hK ▸ hz))
  have hW:W=connectedComponentIn (F⁻¹'T) z:=by dsimp[W];rw[hKz];exact actual_pruned_component_eq hd hL hLc hLf hLn hT hTc hTf hTn hTL t hRet z hzT
  have hGeo:=actual_inverse_component_compact_full hd c hT hTf hzT
  change IsCompact W∧IsConnected W∧IsPreconnected Wᶜ∧W.Nontrivial∧F ''W=T∧∀u∈W,W=connectedComponentIn (F⁻¹'T) u
  rw[hW]
  exact ⟨hGeo.1,hGeo.2.1,hGeo.2.2,actual_full_inverse_component_nontrivial hd hT hTc hTf hTn hzT,
    actual_iterate_full_component_surj hd c hT hTc hTf hTn t z hzT,fun u hu=>connectedComponentIn_eq hu⟩

end GeneralMultibrot.ActualDLPrunedInverseConnected

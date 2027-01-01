/- True full selected compact-tree inverse inside a genuine filled
return cap. A connected complete sub-bush whose marked fibre
exhausts the actual selected cap degree forces the entire selected
inverse tree to be connected and full. It follows from exact
polynomial component geometry, not presumed global bouquet
saturation. -/
module
public import GeneralMultibrot.ActualDLThinInversePetalFamily
public import GeneralMultibrot.ActualDLSelectedTreePullbacks
public import GeneralMultibrot.ActualFilledCapDegree
public import GeneralMultibrot.ActualPeriodicPhysicalFullTower
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.ActualDLThinInversePetalFamily GeneralMultibrot.ActualFineIslandComponentChain
open GeneralMultibrot.ActualDLSelectedTreePullbacks GeneralMultibrot.ActualSelectedDiskCapture
open GeneralMultibrot.ActualFilledCapDegree GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualDLSelectedCapTreeInverse
set_option maxHeartbeats 1800000

/-- Every component of the physical target-tree inverse in the
actual selected old cap maps onto the same target. One connected
seed exhausting a full fibre therefore forces the whole selected
inverse to be the single true global polynomial inverse component
of the smaller target tree. -/
theorem actual_cap_tree_inverse_connected_from_exhausted_fibre {d t:ℕ}(hd:2≤d){c:ℂ}
    {K L T S:Set ℂ}(hT:IsCompact T)(hTc:IsConnected T)(hTf:IsPreconnected Tᶜ)(hTn:T.Nontrivial)
    (hTL:T⊆L){x:ℂ}(hK:K=connectedComponentIn (((criticalIter d c)^[t])⁻¹'L) x)
    (hS:IsConnected S)(hST:S⊆K∩((criticalIter d c)^[t])⁻¹'T)
    {w:ℂ}(hw:w∈T)
    (hCard:{z:ℂ|z∈S∧(criticalIter d c)^[t] z=w}.ncard={z:ℂ|z∈K∧(criticalIter d c)^[t] z=w}.ncard):
    let F:=(criticalIter d c)^[t]
    let W:=K∩F⁻¹'T
    IsCompact W∧IsConnected W∧IsPreconnected Wᶜ∧W.Nontrivial∧F ''W=T∧
      (∀z∈W,W=connectedComponentIn (F⁻¹'T) z)∧
      {z:ℂ|z∈W∧F z=w}.ncard={z:ℂ|z∈K∧F z=w}.ncard:=by
  let F:ℂ→ℂ:=(criticalIter d c)^[t]
  let W:=K∩F⁻¹'T
  let P: Set ℂ:={z|z∈S∧F z=w}
  let Q: Set ℂ:={z|z∈K∧F z=w}
  have hPQ:P⊆Q:=fun z hz=>⟨(hST hz.1).1,hz.2⟩
  have hQF:Q.Finite:=(actual_iterate_fiber_finite hd c w t).subset (fun _ hz=>hz.2)
  have hEq:P=Q:=eq_of_subset_of_ncard_le hPQ hCard.symm.le hQF
  obtain ⟨z₀,hzS⟩:=hS.nonempty
  let C:=connectedComponentIn (F⁻¹'T) z₀
  have hSC:S⊆C:=hS.isPreconnected.subset_connectedComponentIn hzS (hST.trans inter_subset_right)
  have hSW:S⊆W:=hST
  have hCK:C⊆K:=by
    have hzK: z₀∈K:=(hST hzS).1
    have hKz:K=connectedComponentIn (F⁻¹'L) z₀:=hK ▸ connectedComponentIn_eq (hK ▸ hzK)
    rw[hKz]
    exact connectedComponentIn_mono _ (preimage_mono hTL)
  have hCW:C⊆W:=fun z hz=>⟨hCK hz,connectedComponentIn_subset _ _ hz⟩
  have hWC:W⊆C:=by
    intro z hz
    let D:=connectedComponentIn (F⁻¹'T) z
    have hKz:K=connectedComponentIn (F⁻¹'L) z:=hK ▸ connectedComponentIn_eq (hK ▸ hz.1)
    have hDK:D⊆K:=by rw[hKz];exact connectedComponentIn_mono _ (preimage_mono hTL)
    have hDO:F ''D=T:=actual_iterate_full_component_surj hd c hT hTc hTf hTn t z hz.2
    obtain ⟨v,hv,he⟩:=hDO.symm ▸ hw
    have hVQ:v∈Q:=⟨hDK hv,he⟩
    have hvC:v∈C:=hSC (hEq.symm ▸ hVQ).1
    have he1:C=connectedComponentIn (F⁻¹'T) v:=connectedComponentIn_eq hvC
    have he2:D=connectedComponentIn (F⁻¹'T) v:=connectedComponentIn_eq hv
    exact he1.symm ▸ (he2 ▸ (show z∈D from mem_connectedComponentIn hz.2))
  have hW:C=W:=subset_antisymm hCW hWC
  have hGeo:=actual_inverse_component_compact_full hd c hT hTf (hST hzS).2
  have hWcomp:∀z∈W,W=connectedComponentIn (F⁻¹'T) z:=by
    intro z hz
    have hzC:z∈C:=hW.symm ▸ hz
    exact hW.symm.trans (connectedComponentIn_eq (show z∈connectedComponentIn (F⁻¹'T) z₀ from hzC))
  have hzPre:F z₀∈T:=(hST hzS).2
  have hWonto:F ''W=T:=hW ▸ actual_iterate_full_component_surj hd c hT hTc hTf hTn t z₀ hzPre
  have hWn:W.Nontrivial:=by
    obtain ⟨u,hu,v,hv,hne⟩:=hTn
    obtain ⟨u',hu',he⟩:=hWonto.symm ▸ hu
    obtain ⟨v',hv',hf⟩:=hWonto.symm ▸ hv
    exact ⟨u',hu',v',hv',fun h=>hne (he.symm.trans ((congrArg F h).trans hf))⟩
  have hWF:{z:ℂ|z∈W∧F z=w}=Q:=by
    ext z;constructor
    · rintro ⟨hz,he⟩;exact ⟨hz.1,he⟩
    · rintro ⟨hz,he⟩;exact ⟨⟨hz,show F z∈T from he.symm ▸ hw⟩,he⟩
  have hWgeo:IsCompact W∧IsConnected W∧IsPreconnected Wᶜ:=by rw[←hW];exact hGeo
  exact ⟨hWgeo.1,hWgeo.2.1,hWgeo.2.2,hWn,hWonto,hWcomp,congrArg Set.ncard hWF⟩

/-- The actual filled cap degree certificate supplies the exhausted
fibre condition without any global bouquet-fiber assumption. A
chosen model-normalized seed of equal reduced regular degree is
enough to recover the whole selected physical tree inverse. -/
theorem actual_filled_cap_tree_inverse_of_seed {d t e:ℕ}(hd:2≤d){c:ℂ}
    {Y Y' K L T S:Set ℂ}(A:FilledEnd Y K)(B:FilledEnd Y' L)
    (R:MarkedReturn A B ((criticalIter d c)^[t]) e)
    (hCV:Disjoint Y' (criticalValueSet d c t))
    (hT:IsCompact T)(hTc:IsConnected T)(hTf:IsPreconnected Tᶜ)(hTn:T.Nontrivial)(hTL:T⊆L)
    {x:ℂ}(hK:K=connectedComponentIn (((criticalIter d c)^[t])⁻¹'L) x)
    (hS:IsConnected S)(hST:S⊆K∩((criticalIter d c)^[t])⁻¹'T)
    {w:ℂ}(hw:w∈T)(hwReg:w∉criticalValueSet d c t)
    (hCard:{z:ℂ|z∈S∧(criticalIter d c)^[t] z=w}.ncard=e):
    let F:=(criticalIter d c)^[t]
    let W:=K∩F⁻¹'T
    IsCompact W∧IsConnected W∧IsPreconnected Wᶜ∧W.Nontrivial∧F ''W=T∧
      (∀z∈W,W=connectedComponentIn (F⁻¹'T) z)∧
      {z:ℂ|z∈W∧F z=w}.ncard=e:=by
  have hFull:=actual_filled_peripheral_degree_eq_regular_cap_fiber hd c A B hCV R.maps R.diff R.proper R.cap R.ann R.rel R.count (hTL hw) hwReg
  obtain ⟨hWc,hWp,hWf,hWn,hWO,hWcomp,hWcard⟩:=actual_cap_tree_inverse_connected_from_exhausted_fibre hd hT hTc hTf hTn hTL hK hS hST hw (hCard.trans hFull.symm)
  exact ⟨hWc,hWp,hWf,hWn,hWO,hWcomp,hWcard.trans hFull⟩

end GeneralMultibrot.ActualDLSelectedCapTreeInverse

/- Actual compact selected preimages of forward-invariant trees.
They retain exactly the connected obstacle components meeting the
old tree. No global full bouquet saturation is assumed; the true
chosen return collar or sewn cap determines which component is
used and local degree is analyzed separately. -/
module
public import GeneralMultibrot.ActualDLExactRelativeRingCover
public import GeneralMultibrot.ActualDLThinInversePetalFamily
@[expose] public section
noncomputable section
open Set Topology Function Complex
open GeneralMultibrot.ActualDLInverseCollars GeneralMultibrot.ActualDLThinInversePetalFamily
open GeneralMultibrot.ActualPreimageFullness GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualFineIslandComponentChain
open GeneralMultibrot.ActualDLActualTree GeneralMultibrot.ActualDLExactRelativeRingCover
namespace GeneralMultibrot.ActualDLSelectedTreePullbacks
set_option maxHeartbeats 1500000

/-- The whole chosen preimage component of an invariant compact
full continuum contains the original tree; all genuine connected
preimage obstacles touching the tree lie in this SAME component. -/
theorem actual_invariant_tree_selected_preimage {d t:ℕ}(hd:2≤d){c:ℂ}{T:Set ℂ}
    (hT:IsCompact T)(hTc:IsConnected T)(hTf:IsPreconnected Tᶜ)(hTn:T.Nontrivial)
    (hTG:T⊆filledJuliaSet d c)(hInv:MapsTo ((criticalIter d c)^[t]) T T)
    {x:ℂ}(hx:x∈T):
    let F:=(criticalIter d c)^[t]
    let W:=connectedComponentIn (F⁻¹'T) x
    IsCompact W∧IsConnected W∧IsPreconnected Wᶜ∧W.Nontrivial∧W⊆filledJuliaSet d c∧T⊆W∧
      MapsTo F W T∧F ''W=T∧
      ∀E:Set ℂ,IsPreconnected E→E⊆F⁻¹'T→(E∩T).Nonempty→E⊆W:=by
  let F:ℂ→ℂ:=(criticalIter d c)^[t]
  let W:=connectedComponentIn (F⁻¹'T) x
  have hFT:F x∈T:=hInv hx
  obtain ⟨hW,hWc,hWf⟩:=actual_inverse_component_compact_full hd c hT hTf hFT
  have hTW:T⊆W:=hTc.isPreconnected.subset_connectedComponentIn hx hInv
  have hWG:W⊆filledJuliaSet d c:=by
    have hh:W⊆F⁻¹'filledJuliaSet d c:=(connectedComponentIn_subset _ _).trans (preimage_mono hTG)
    rwa[iterate_filled_preimage hd c] at hh
  have hFW:MapsTo F W T:=connectedComponentIn_subset _ _
  have hFWImg:F ''W=T:=actual_iterate_full_component_surj hd c hT hTc hTf hTn t x hFT
  refine ⟨hW,hWc,hWf,hTn.mono hTW,hWG,hTW,hFW,hFWImg,?_⟩
  intro E hE hPre hTouch
  obtain ⟨w,hwE,hwT⟩:=hTouch
  rw[connectedComponentIn_eq (hTW hwT)]
  exact hE.subset_connectedComponentIn hwE hPre

/-- A complete actual selected inverse of any enclosed compact
obstacle meeting the old tree lies in the same chosen pulled
back tree. This applies to the whole initial bush and the two
actual thin obstacles, not only selected ray marks. -/
theorem actual_inverse_obstacle_in_selected_tree {d t:ℕ}{c:ℂ}{T Q K:Set ℂ}
    (hQ:Q⊆T)(hK:IsPreconnected K)(hComp:∀z∈K,K=connectedComponentIn (((criticalIter d c)^[t])⁻¹'Q) z)
    {x:ℂ}(hTree:T⊆connectedComponentIn (((criticalIter d c)^[t])⁻¹'T) x)
    (hHit:(K∩T).Nonempty):
    K⊆connectedComponentIn (((criticalIter d c)^[t])⁻¹'T) x:=by
  obtain ⟨z,hzK,hzT⟩:=hHit
  have hPre:K⊆((criticalIter d c)^[t])⁻¹'T:=by
    rw[hComp z hzK];exact (connectedComponentIn_subset _ _).trans (preimage_mono hQ)
  rw[connectedComponentIn_eq (hTree hzT)]
  exact hK.subset_connectedComponentIn hzK hPre

/-- Source and target actual compact sets for the common-cap
wave have the literal required near-hole complement map.
Invariance supplies T⊆W; target inclusion and exact local
preimage saturation, not any global covering degree, supply
both physical `hCap` and `hMap`. -/
theorem actual_selected_tree_wave_geometry {d t:ℕ}{c:ℂ}{T K E X Y:Set ℂ}
    (hKT:K⊆T)(hTE:T⊆E)(hInv:MapsTo ((criticalIter d c)^[t]) T E)
    {x:ℂ}(hx:x∈T)(hTc:IsPreconnected T)
    (I:InverseCollar d t c K K X Y):
    let W:=connectedComponentIn (((criticalIter d c)^[t])⁻¹'E) x
    T⊆W∧(∀z∈T\K,id z∈E\K)∧
      (∀z∈W\K,z∈I.U\K→(criticalIter d c)^[t] z∈E\K):=by
  let F:ℂ→ℂ:=(criticalIter d c)^[t]
  let W:=connectedComponentIn (F⁻¹'E) x
  have hTW:T⊆W:=hTc.subset_connectedComponentIn hx hInv
  exact ⟨hTW,fun z hz=>⟨hTE hz.1,hz.2⟩,actual_inverse_collar_tree_complement I (connectedComponentIn_subset _ _)⟩

end GeneralMultibrot.ActualDLSelectedTreePullbacks

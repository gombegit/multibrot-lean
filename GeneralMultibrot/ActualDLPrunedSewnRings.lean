/- Actual full selected pruned physical inverses and their genuine
sewn one-hole annular return charts. Critical-value retention alone
gives connectedness and the exact global marked cap degree. The
pruned target width is bounded by the actual unpruned old cap. -/
module
public import GeneralMultibrot.ActualDLPrunedInverseConnected
public import GeneralMultibrot.ActualDLFilledPrunedTreeCover
public import GeneralMultibrot.ActualDLInnerRingMono
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualDLPrunedInverseConnected GeneralMultibrot.ActualDLFilledPrunedTreeCover
open GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualDLPrunedSewnRings
set_option maxHeartbeats 1800000

/-- Actual sewn ring of any contained genuine full compact
continuum. Its geometry is transported by the actual cap homeo. -/
theorem actual_sewn_ring_coordinates {Y K T:Set ℂ}(A:FilledEnd Y K)
    (hT:IsCompact T)(hTc:IsConnected T)(hTf:IsPreconnected Tᶜ)(hTn:T.Nontrivial)(hTK:T⊆K):
    ∃C:RingCoordinates A.D (A.H ''T),Nonempty (ReflectedOrdinaryEnd C.theta C.P C.h):=by
  have hCap:A.H ''T⊆A.D:=(image_mono (hTK.trans A.KV)).trans A.HV
  have hFull:IsPreconnected (A.H ''T)ᶜ:=by
    rw[←Set.image_compl_eq A.H.bijective]
    exact A.H.isPreconnected_image.mpr hTf
  obtain ⟨C⟩:=actual_ring_coordinates_exists A.Dopen A.Dsimply A.Dbounded (hT.image A.H.continuous)
    (A.H.isPreconnected_image.mpr hTc.isPreconnected) hFull (hTn.image A.H.injective) hCap
  exact ⟨C,actual_ordinary_reflected_log C.exteriorPair (show A.D\(A.H ''T)⊆(A.H ''T)ᶜ from fun _ hz=>hz.2) C.chart⟩

/-- All geometry and actual ring coordinates for a true selected
pruned cap inverse, independent of an arbitrary model seed. -/
theorem actual_pruned_sewn_return_rings {d t e:ℕ}(hd:2≤d){c:ℂ}
    {Y Y' K L T:Set ℂ}(A:FilledEnd Y K)(B:FilledEnd Y' L)
    (R:MarkedReturn A B ((criticalIter d c)^[t]) e)(he:0<e)
    (hL:IsCompact L)(hLc:IsConnected L)(hLf:IsPreconnected Lᶜ)(hLn:L.Nontrivial)
    (hT:IsCompact T)(hTc:IsConnected T)(hTf:IsPreconnected Tᶜ)(hTn:T.Nontrivial)(hTL:T⊆L)
    {x:ℂ}(hx:(criticalIter d c)^[t] x∈L)(hK:K=connectedComponentIn (((criticalIter d c)^[t])⁻¹'L) x)
    (hCV:Disjoint Y' (criticalValueSet d c t))(hRet:L∩criticalValueSet d c t⊆T)
    (Bcap:RingCoordinates B.D B.C):
    let F:=(criticalIter d c)^[t]
    let W:=K∩F⁻¹'T
    IsCompact W∧IsConnected W∧IsPreconnected Wᶜ∧W.Nontrivial∧F ''W=T∧
    (∀z∈W,W=connectedComponentIn (F⁻¹'T) z)∧
    ∃C:RingCoordinates A.D (A.H ''W),∃D:RingCoordinates B.D (B.H ''T),
      Nonempty (ReflectedOrdinaryEnd C.theta C.P C.h)∧
      Nonempty (ReflectedOrdinaryEnd D.theta D.P D.h)∧
      Nonempty (ActualWaveReturnCover C D R.G e)∧D.h⁻¹≤Bcap.h⁻¹:=by
  obtain ⟨hWC,hWc,hWf,hWn,hWF,hWcomp⟩:=actual_pruned_inverse_connected hd hL hLc hLf hLn hT hTc hTf hTn hTL hRet hx hK
  obtain ⟨C,RC⟩:=actual_sewn_ring_coordinates A hWC hWc hWf hWn inter_subset_left
  obtain ⟨D,RD⟩:=actual_sewn_ring_coordinates B hT hTc hTf hTn hTL
  have hCap:B.H ''T⊆B.C:=(image_mono hTL).trans B.HC.le
  exact ⟨hWC,hWc,hWf,hWn,hWF,hWcomp,C,D,RC,RD,
    actual_filled_pruned_tree_return_cover hd A B R he rfl hWC hTL hT hCV hRet C D,
    actual_nested_inner_ring_width hCap (hTn.nonempty.image _) D Bcap⟩

end GeneralMultibrot.ActualDLPrunedSewnRings

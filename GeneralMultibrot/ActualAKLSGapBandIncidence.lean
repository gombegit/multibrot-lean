/- A true connected local gap cannot cross either of its
projected analytic quotient boundaries. Connectedness is the
physical Jordan-sector local approach, not a model assertion. -/
module
public import GeneralMultibrot.ActualAKLSPhysicalQuotientRep
public import GeneralMultibrot.ActualAKLSContactContourNesting
public import GeneralMultibrot.ActualMultiStarSectorIncidence

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualSectorJordanApproach
open GeneralMultibrot.ActualMultiStarSectorIncidence GeneralMultibrot.ActualCharacteristicSectorCore
open GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualAKLSPhysicalQuotientRep GeneralMultibrot.ActualAKLSContactContourNesting
namespace GeneralMultibrot.ActualAKLSGapBandIncidence
set_option maxHeartbeats 3000000

theorem actual_preconnected_interior_side {S D:Set ℂ}(hS:IsPreconnected S)
    (hD:IsOpen D)(hOff:Disjoint S (frontier D)){w:ℂ}(hw:w∈S)(hwD:w∈D):
    S⊆D:=by
  apply hS.subset_of_closure_inter_subset hD ⟨w,hw,hwD⟩
  intro z hz
  by_contra he
  exact disjoint_left.1 hOff hz.2 ⟨hz.1,by rwa [hD.interior_eq]⟩

theorem actual_preconnected_exterior_side {S D:Set ℂ}(hS:IsPreconnected S)
    (hD:IsOpen D)(hOff:Disjoint S (frontier D)){w:ℂ}(hw:w∈S)(hwD:w∉closure D):
    S⊆(closure D)ᶜ:=by
  refine hS.subset_right_of_subset_union hD isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_right (compl_subset_compl.2 subset_closure)) ?_ ⟨w,hw,hwD⟩
  intro z hz
  by_cases he:z∈closure D
  · left
    by_contra hzD
    exact disjoint_left.1 hOff hz ⟨he,by rwa [hD.interior_eq]⟩
  · right;exact he

theorem actual_preconnected_quotient_band {S:Set ℂ}(hS:IsPreconnected S)
    (F G:ℂ≃ₜℂ)(hOffF:Disjoint S (contour F))(hOffG:Disjoint S (contour G))
    {w:ℂ}(hw:w∈S)(hwF:w∈disk F)(hwG:w∉closedDisk G):
    S⊆disk F\closedDisk G:=by
  have hFo:IsOpen (disk F):=F.isOpenMap _ isOpen_ball
  have hGo:IsOpen (disk G):=G.isOpenMap _ isOpen_ball
  have hFS:S⊆disk F:=actual_preconnected_interior_side hS hFo (frontier_disk F ▸ hOffF) hw hwF
  have hGS:S⊆(closedDisk G)ᶜ:=by
    rw [←closure_disk G]
    exact actual_preconnected_exterior_side hS hGo (frontier_disk G ▸ hOffG) hw (by rwa [closure_disk G])
  exact fun z hz=>⟨hFS hz,hGS hz⟩

/-- Use the verified physical local Jordan sector at a true co-landing
pair. The map may be a locally calibrated quotient representative;
the two actual projected boundaries need only be avoided. -/
theorem actual_local_gap_band {d:ℕ}(hd:2≤d){a x:ℂ}(ha:a∈multibrotSet d)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hA:Tendsto (fun t=>physicalStrip hd a (t,A)) (𝓝[>]0) (𝓝 x))
    (hB:Tendsto (fun t=>physicalStrip hd a (t,B)) (𝓝[>]0) (𝓝 x))
    {r:ℝ}(hr:0<r){P:ℂ→ℂ}
    (hP:ContinuousOn P (gapSector hd a x A B∩ball x r))
    (F G:ℂ≃ₜℂ)
    (hOffF:∀z∈gapSector hd a x A B∩ball x r,P z∉contour F)
    (hOffG:∀z∈gapSector hd a x A B∩ball x r,P z∉contour G)
    (hSample:∀δ>0,∃z∈gapSector hd a x A B∩ball x δ,P z∈disk F\closedDisk G):
    ∃δ>0,MapsTo P (gapSector hd a x A B∩ball x δ) (disk F\closedDisk G):=by
  obtain ⟨δ,hδ,S,hS,hSc,hCover⟩:=actual_sector_local_approach hd ha hAB hB1 hA hB hr
  obtain ⟨z,hz,hSample'⟩:=hSample δ hδ
  have hzS:z∈S:=hCover hz
  have hPre:IsPreconnected (P '' S):=hSc.image P (hP.mono hS)
  have hOF:Disjoint (P '' S) (contour F):=disjoint_left.2 (by
    rintro _ ⟨w,hw,rfl⟩;exact hOffF w (hS hw))
  have hOG:Disjoint (P '' S) (contour G):=disjoint_left.2 (by
    rintro _ ⟨w,hw,rfl⟩;exact hOffG w (hS hw))
  have hMap:=actual_preconnected_quotient_band hPre F G hOF hOG (mem_image_of_mem P hzS) hSample'.1 hSample'.2
  exact ⟨δ,hδ,fun w hw=>hMap (mem_image_of_mem P (hCover hw))⟩

end GeneralMultibrot.ActualAKLSGapBandIncidence

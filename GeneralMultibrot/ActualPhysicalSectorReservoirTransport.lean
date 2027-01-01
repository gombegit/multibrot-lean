/- Actual sector sheets are enclosed in their old physical host and
avoid the other child reservoirs by literal forward images of the
completed rays. The boundary rays of the sector are retained. -/
module
public import GeneralMultibrot.ActualPetalAvoidOtherLandedRays
public import GeneralMultibrot.ActualDLBetaAngularWindow
public import GeneralMultibrot.ActualRawStripNesting
public import GeneralMultibrot.ActualPeriodicLiftCrossingCount
public import GeneralMultibrot.ActualOldStarCells
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDLBetaAngularWindow GeneralMultibrot.ActualRawStripNesting
open GeneralMultibrot.ActualPeriodicLiftCrossingCount GeneralMultibrot.ActualMarkedRayCuts
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualOldCriticalGate
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2000000

theorem actual_old_cuts_exclude_distinct_sector_boundary {d:ℕ}(hd:2≤d){c a:ℂ}
    (hc:c∈multibrotSet d){X:Set ℂ}(ha:a∉X){A B:ℝ}
    (hA:A∈landingAngles d hd c a)(hB:B∈landingAngles d hd c a)
    (hI:Disjoint (oldCuts d hd c X) (inside hd c a A B)):
    Disjoint (oldCuts d hd c X) (inside hd c a A B∪cut hd c a A B):=by
  refine disjoint_left.2 ?_
  intro z hzOld hz
  rcases hz with hz|hz
  · exact disjoint_left.1 hI hzOld hz
  · obtain ⟨v,hv,hzv⟩:=mem_iUnion₂.1 hzOld
    have hne:v≠a:=fun h=>ha (h ▸ hv)
    have hzA:z∈star d hd c a:=union_subset (ray_sub_star hd hA) (ray_sub_star hd hB) hz
    exact disjoint_left.1 (star_disjoint hd hc hne) hzv hzA

theorem actual_forward_sector_sheet_in_old_host {d k:ℕ}(hd:2≤d){c v:ℂ}
    (hc:c∈multibrotSet d){X R J:Set ℂ}{H:ℝ}
    (hX:MapsTo (criticalIter d c) X X)
    (hJ:Disjoint (oldCuts d hd c X) J)
    (hPush:MapsTo ((criticalIter d c)^[k]) R J)
    (hR:IsPreconnected R)
    (hHeight:∀z∈R,greenPotential d c z<H)
    (hΩ:IsOpen (cell d hd c X H v))
    {a:ℂ}(ha:a∈cell d hd c X H v)(hClose:a∈closure R):
    R⊆cell d hd c X H v:=by
  have hCut:MapsTo ((criticalIter d c)^[k]) (oldCuts d hd c X) (oldCuts d hd c X):=
    (old_cut_forward hd hc hX).iterate _
  have hRsub:R⊆(truncatedCuts d hd c X H)ᶜ:=by
    intro z hz
    intro hzCut
    rcases hzCut with hzCut|hzCut
    · exact disjoint_left.1 hJ (hCut hzCut) (hPush hz)
    · exact (not_le_of_gt (hHeight _ hz)) hzCut
  obtain ⟨z,hzΩ,hzR⟩:=mem_closure_iff_nhds.1 hClose _ (hΩ.mem_nhds ha)
  have he:cell d hd c X H v=connectedComponentIn (truncatedCuts d hd c X H)ᶜ z:=
    connectedComponentIn_eq hzΩ
  rw[he]
  exact hR.subset_connectedComponentIn hzR hRsub

theorem actual_forward_sector_sheet_disjoint_wrong_ray {d k:ℕ}(hd:2≤d){c a v:ℂ}
    (hc:c∈multibrotSet d){A B θ:ℝ}
    (hA:A∈landingAngles d hd c a)(hB:B∈landingAngles d hd c a)
    (hθ:θ∈landingAngles d hd c v)
    (hvNe:((criticalIter d c)^[k]) v≠a)
    (hvOut:((criticalIter d c)^[k]) v∉inside hd c a A B)
    {R:Set ℂ}(hPush:MapsTo ((criticalIter d c)^[k]) R
      (inside hd c a A B∪cut hd c a A B)):
    Disjoint R (actualClosedRay hd c θ v):=by
  refine disjoint_left.2 ?_
  intro z hz hRay
  let w:=((criticalIter d c)^[k]) v
  have hwL:(d:ℝ)^k*θ∈landingAngles d hd c w:=actual_ray_shift_lands (k:=k) hd hc hθ
  have hRay':((criticalIter d c)^[k]) z∈actualClosedRay hd c ((d:ℝ)^k*θ) w:=
    actual_completed_ray_maps (k:=k) hd hc θ hRay
  rcases hPush hz with hIn|hCut
  · have hWhole:=actual_distinct_ray_whole_in_sector hd hc hvNe.symm hA hB hwL
      ⟨_,hRay',hIn⟩
    exact hvOut (hWhole ⟨0,le_rfl,by simp[completedRay,extendLanding]⟩)
  · have hStar:((criticalIter d c)^[k]) z∈star d hd c a:=
      union_subset (ray_sub_star hd hA) (ray_sub_star hd hB) hCut
    exact disjoint_left.1 (star_disjoint hd hc hvNe) (ray_sub_star hd hwL hRay') hStar

theorem actual_forward_sheet_child_reservoir {d k:ℕ}(hd:2≤d){c a:ℂ}
    (hc:c∈multibrotSet d){A B:ℝ}(hA:A∈landingAngles d hd c a)
    (hB:B∈landingAngles d hd c a){ι:Type*}[Finite ι]{Ω Q R:Set ℂ}
    (hΩ:IsOpen Ω)(hΩb:IsBounded Ω)(hΩf:IsPreconnected Ωᶜ)
    (hQΩ:Q⊆Ω)(hQG:Q⊆filledJuliaSet d c)(hQc:IsPreconnected Q)
    (hRΩ:R⊆Ω)(hRG:∀z∈R,0<greenPotential d c z)(hRc:IsPreconnected R)
    (hPush:MapsTo ((criticalIter d c)^[k]) R (inside hd c a A B∪cut hd c a A B))
    {b:ℂ}(hbQ:b∈Q)(hbR:b∈closure R)
    (T:ι→Set ℂ)(hTc:∀i,IsCompact (T i))(hTp:∀i,IsPreconnected (T i))
    (hTG:∀i,T i⊆filledJuliaSet d c)(hD:∀i,Disjoint Q (T i))
    (v:ι→ℂ)(hv:∀i,v i∈T i)(θ:ι→ℝ)(hθ:∀i,θ i∈landingAngles d hd c (v i))
    (hvNe:∀i,((criticalIter d c)^[k]) (v i)≠a)
    (hvOut:∀i,((criticalIter d c)^[k]) (v i)∉inside hd c a A B):
    ∃W:Set ℂ,IsOpen W∧IsSimplyConnected W∧IsBounded W∧Q⊆W∧R⊆W∧
      W⊆Ω\⋃i,(T i∪actualClosedRay hd c (θ i) (v i)):=by
  have hAvoidQ:∀i,Disjoint Q (T i∪actualClosedRay hd c (θ i) (v i)):=
    fun i=>actual_petal_disjoint_other_landed_ray hd hc (hθ i) hQG (hD i) (hv i)
  have hAvoidR:∀i,Disjoint R (T i∪actualClosedRay hd c (θ i) (v i)):=by
    intro i
    refine disjoint_left.2 ?_
    intro z hz hz'
    rcases hz' with hT|hRay
    · exact (hRG _ hz).ne' (greenPotential_zero_of_mem_filled hd (hTG i hT))
    · exact disjoint_left.1 (actual_forward_sector_sheet_disjoint_wrong_ray hd hc hA hB
        (hθ i) (hvNe i) (hvOut i) hPush) hz hRay
  have hQ:Q⊆Ω\⋃i,(T i∪actualClosedRay hd c (θ i) (v i)):=by
    intro z hz
    refine ⟨hQΩ hz,?_⟩
    intro h
    obtain ⟨i,hi⟩:=mem_iUnion.1 h
    exact disjoint_left.1 (hAvoidQ i) hz hi
  have hR:R⊆Ω\⋃i,(T i∪actualClosedRay hd c (θ i) (v i)):=by
    intro z hz
    refine ⟨hRΩ hz,?_⟩
    intro h
    obtain ⟨i,hi⟩:=mem_iUnion.1 h
    exact disjoint_left.1 (hAvoidR i) hz hi
  exact actual_landed_ray_sector_reservoir hd hc hΩ hΩb hΩf T hTc hTp v hv θ hθ hbQ hQc hQ hRc hR hbR

end GeneralMultibrot.ActualNormalizedFilledEnd

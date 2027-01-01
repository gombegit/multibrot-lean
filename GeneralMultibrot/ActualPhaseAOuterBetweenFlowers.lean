/-
Private general-degree Multibrot. The exact AL S2 outer count of h+1
actual centers (including the original old star) separating every
point of each of two actual next flowers. All separators belong to
the actual time-hp preimage graph of X. The h new vertices lie in one
old host, so do not separate the original vertex from the other host.
-/
module
public import GeneralMultibrot.ActualPhaseAStarVisits

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAOrbitCellIncidence GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOuterCellSeparators GeneralMultibrot.ActualSeparatorPullback
open GeneralMultibrot.ActualPhaseAOuterGrowth GeneralMultibrot.ActualPhaseAInnerNoCut GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualPhaseAStarVisits GeneralMultibrot.ActualSingleCellRefinement GeneralMultibrot.ActualOldCriticalGate
open GeneralMultibrot.RepellingLandingMotion
noncomputable section
namespace GeneralMultibrot.ActualPhaseAOuterBetweenFlowers
set_option maxHeartbeats 2400000

theorem actual_state_outer_between_flowers {d p q:ℕ} (hd:2≤d) (hq:2≤q) {c y:ℂ}
    (hc:c∈RepellingInfinite d) (hy:ExactPeriodicPoint d c y p) {H:ℝ} (hH:0<H) {X:Set ℂ}
    (Lold:LittleReturn d c p) (Lnew:LittleReturn d c (p*q))
    (O:ReturnGeom Lold) (G:ReturnGeom Lnew)
    (S:CellSystem hd c H Lold X)
    (N:CellSystem hd c H Lnew (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lnew⊆littleFill Lold)
    {i j:Fin p} (hij:i≠j) {x:ℂ}
    (hx:x∈X∩frontier (cell d hd c X H (S.sample i)))
    (hxj:x∈frontier (cell d hd c X H (S.sample j)))
    (hxNe:x≠(criticalIter d c)^[i.val] S.y) :
    ∀h:ℕ,∃Y:Finset ℂ,Y.card=h+1∧∀w∈Y,(criticalIter d c)^[h*p] w∈X∧
      ∀u∈actualFlower Lnew j,∀v∈actualFlower Lnew i,RaySeparates hd c w u v := by
  classical
  let f:=criticalIter d c
  let Ω:=fun k:Fin p=>cell d hd c X H (S.sample k)
  let B:=fun k:Fin p=>actualFlower Lnew k
  have hp:=hy.1
  have hOld(v:ℂ)(hv:v∈X):∃k,ExactPeriodicPoint d c v k∧1<‖cycleMultiplier d c v k‖:=by
    obtain ⟨k,hk,hP⟩:=S.oldPeriods v hv
    exact ⟨k,hP,hc.2.1 _ _ hP.periodic⟩
  have hxK:x∈filledJuliaSet d c:=by
    obtain ⟨k,hk,hP⟩:=S.oldPeriods x hx.1
    exact (actual_new_mark_orbit_permutation hd hP).2.1 ⟨⟨0,hP.1⟩,rfl⟩
  obtain ⟨A0,B0,hA0,hB0,hNe0⟩:=S.oldDividing x hx.1
  have hDiv:DividingMark hd c x:=⟨p,hp,A0,B0,hA0,hB0,hNe0,(S.oldFullReturn _ hx.1).2 A0 hA0⟩
  have hxPh:(phases d hd c x).Nonempty:=⟨phaseAngle A0,norm_phaseAngle A0,hA0⟩
  have hFL:=actual_state_next_flowers hd hq hc hy hH Lold Lnew O G S N hSub
  have hBΩ(k:Fin p):B k⊆Ω k:=(hFL k).2.2.2.2.2.2
  have hSepX:∀u∈B j,∀v∈B i,RaySeparates hd c x u v:=by
    obtain ⟨A,D,hAD,hD1,hA,hD,hjU,hiV⟩:=actual_adjacent_cells_separated_at_common_center hd hc.1 hH S.oldFinite hOld
      hDiv hx.1 hxK (mem_connectedComponentIn (S.sampleFree j)) (mem_connectedComponentIn (S.sampleFree i))
      (S.disjoint hij.symm) (frontier_subset_closure hxj) (frontier_subset_closure hx.2)
    exact fun u hu v hv=>⟨A,D,hAD,hD1,hA,hD,hjU (hBΩ j hu),hiV (hBΩ i hv)⟩
  intro h
  obtain ⟨Y,hCard,hY⟩:=actual_state_outer_separates_next_flower hd hq hc hy hH Lold Lnew O G S N hSub i hx hxNe h
  have hxY:x∉Y:=by
    intro h
    exact connectedComponentIn_subset _ _ (hY _ h).1 (Or.inl (mem_iUnion₂.2 ⟨x,hx.1,star_center_mem hxPh⟩))
  refine ⟨insert x Y,by rw [Finset.card_insert_of_notMem hxY,hCard],?_⟩
  intro w hw
  rcases Finset.mem_insert.1 hw with rfl|hw
  · exact ⟨(S.oldMap.iterate _) hx.1,hSepX⟩
  obtain ⟨hwΩ,hwF,hws⟩:=hY _ hw
  refine ⟨hwF,?_⟩
  intro u hu v hv
  obtain ⟨A,D,hAD,hD1,hA,hD,hxU,hvV⟩:=hws v hv
  have hPh:(phases d hd c w).Nonempty:=⟨phaseAngle A,norm_phaseAngle A,hA⟩
  have hwX:w∉X:=fun he=>connectedComponentIn_subset _ _ hwΩ (Or.inl (mem_iUnion₂.2 ⟨w,he,star_center_mem hPh⟩))
  have hNo:Disjoint (Ω j) (star d hd c w):=by
    refine disjoint_left.2 ?_
    intro z hz hzW
    have hzG:greenPotential d c z<H:=lt_of_not_ge (fun he=>connectedComponentIn_subset _ _ hz (Or.inr he))
    have hzCell:z∈cell d hd c X H w:=new_star_in_its_old_cell hd hc.1 hwX hPh hH ⟨hzW,hzG⟩
    have he:cell d hd c X H w=Ω i:=(connectedComponentIn_eq hwΩ).symm
    have hzI:z∈Ω i:=he ▸ hzCell
    exact disjoint_left.1 (S.disjoint hij.symm) hz hzI
  have huNo:u∉cut hd c w A D:=fun he=>disjoint_left.1 hNo (hBΩ j hu) (union_subset (ray_sub_star hd hA) (ray_sub_star hd hD) he)
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 w):=by simp only [physicalStrip_eq_angle_ray];exact hA
  have hDL:Tendsto (fun t=>physicalStrip hd c (t,D)) (𝓝[>] 0) (𝓝 w):=by simp only [physicalStrip_eq_angle_ray];exact hD
  obtain ⟨_,_,_,hCov,_,_⟩:=dynamical_ray_pair_two_components hd hc.1 hAD hD1 hAL hDL
  have huU:u∈inside hd c w A D:=by
    rcases (hCov.symm ▸ huNo : u∈inside hd c w A D∪outside hd c w A D) with h|h
    · exact h
    · have hSep:RaySeparates hd c w x u:=⟨A,D,hAD,hD1,hA,hD,hxU,h⟩
      exact (actual_ray_separator_forces_star_in_host hd hc.1
        (show IsPreconnected (Ω j) from isPreconnected_connectedComponentIn) hxK (frontier_subset_closure hxj) (hBΩ j hu) hSep hNo).elim
  exact ⟨A,D,hAD,hD1,hA,hD,huU,hvV⟩

end GeneralMultibrot.ActualPhaseAOuterBetweenFlowers

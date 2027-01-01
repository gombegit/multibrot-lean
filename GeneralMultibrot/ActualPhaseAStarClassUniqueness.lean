/-
Private general-degree Multibrot S1 uniqueness at base time. Two
distinct actual flowers adjacent to the same real marked star
cannot be connected inside any other true star disk, even by a
non-simple completed path. Actual old ray separation, not an
abstract incidence tree, proves this.
-/
module
public import GeneralMultibrot.ActualPhaseAProperStarRepresentative
public import GeneralMultibrot.ActualPhaseAOuterBetweenFlowers

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAFlowerAnnulus
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualCutCellSetup GeneralMultibrot.ActualPhaseAStarDiskSetup GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualPhaseAStarPathClassification GeneralMultibrot.ActualPhaseAStarVisits
open GeneralMultibrot.ActualOuterCellSeparators GeneralMultibrot.ActualSeparatorPullback
open GeneralMultibrot.ActualPhaseAOrbitCellIncidence GeneralMultibrot.ActualOldCriticalGate
noncomputable section
namespace GeneralMultibrot.ActualPhaseAStarClassUniqueness
set_option maxHeartbeats 1700000

/-- For two distinct true flowers adjacent to x, every true star
representative joining them lies in that very star. -/
theorem actual_state_two_flower_star_unique {d p q:ℕ}(hd:2≤d)(hq:2≤q){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){H:ℝ}(hH:0<H){X:Set ℂ}
    (Lold:LittleReturn d c p)(Lnew:LittleReturn d c (p*q))(O:ReturnGeom Lold)(G:ReturnGeom Lnew)
    (St:CellSystem hd c H Lold X)
    (N:CellSystem hd c H Lnew (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lnew⊆littleFill Lold)
    (B:∀i:Fin p,CutCell hd c X (cell d hd c X H (St.sample i)) (actualFlower Lnew i) H)
    {i j:Fin p}(hij:i≠j){x w:↥X}
    (hx₀:∃k:Fin (B i).m,((B i).b k:ℂ)=x.1)(hx₁:∃k:Fin (B j).m,((B j).b k:ℂ)=x.1)
    (γ:C(I,ℂ))(h0:γ 0∈actualFlower Lnew i)(h1:γ 1∈actualFlower Lnew j)
    (hγ:∀t∈Ioo (0:I) 1,γ t∈actualStarDisk St B w):w=x:=by
  let Ω:=fun i:Fin p=>cell d hd c X H (St.sample i)
  let C:=fun i:Fin p=>actualFlower Lnew i
  let D:=actualStarDisk St B
  let E:=obstacle (Lnew:=Lnew) St B
  have hOld(v:ℂ)(hv:v∈X):∃k,ExactPeriodicPoint d c v k∧1<‖cycleMultiplier d c v k‖:=by
    obtain ⟨k,hk,hP⟩:=St.oldPeriods v hv
    exact ⟨k,hP,hc.2.1 _ _ hP.periodic⟩
  have hxK:x.1∈filledJuliaSet d c:=by
    obtain ⟨k,hk,hP⟩:=St.oldPeriods x.1 x.2
    exact (actual_new_mark_orbit_permutation hd hP).2.1 ⟨⟨0,hP.1⟩,rfl⟩
  obtain ⟨A,B₀,hA,hB,hNe⟩:=St.oldDividing x.1 x.2
  have hDiv:DividingMark hd c x.1:=⟨p,hy.1,A,B₀,hA,hB,hNe,(St.oldFullReturn _ x.2).2 A hA⟩
  have hGeo:=actual_state_next_flowers hd hq hc hy hH Lold Lnew O G St N hSub
  have hCO(k:Fin p):C k⊆Ω k:=(hGeo k).2.2.2.2.2.2
  obtain ⟨k,hk⟩:=hx₀
  obtain ⟨l,hl⟩:=hx₁
  have hxF0:x.1∈frontier (Ω i):=hk ▸ ((B i).b k).2.2
  have hxF1:x.1∈frontier (Ω j):=hl ▸ ((B j).b l).2.2
  obtain ⟨a,b,hab,hb1,ha,hb,hU,hV⟩:=actual_adjacent_cells_separated_at_common_center hd hc.1 hH St.oldFinite hOld
    hDiv x.2 hxK (mem_connectedComponentIn (St.sampleFree i)) (mem_connectedComponentIn (St.sampleFree j))
    (St.disjoint hij) (frontier_subset_closure hxF0) (frontier_subset_closure hxF1)
  have hSep:RaySeparates hd c x.1 (γ 0) (γ 1):=⟨a,b,hab,hb1,ha,hb,hU (hCO i h0),hV (hCO j h1)⟩
  have hState:=actual_state_star_disks hd hq hc hy hH Lold Lnew O G St N hSub B
  have hD:∀s:↥X,D s=connectedComponentIn Eᶜ s.1∧IsSimplyConnected (D s):=hState.2.2.1
  have hDis:Pairwise fun s t=>Disjoint (D s) (D t):=hState.2.2.2.1
  by_contra hne
  have hNo:Disjoint (range γ) (star d hd c x.1):=by
    refine disjoint_left.2 ?_
    rintro z ⟨t,rfl⟩ hStar
    by_cases ht:t∈Ioo (0:I) 1
    · have hW:(γ t)∈D w:=hγ t ht
      have hFree:(γ t)∈Eᶜ:=connectedComponentIn_subset _ _ ((hD w).1 ▸ hW)
      exact disjoint_left.1 (hDis hne) hW (Or.inl ⟨hFree,hStar⟩)
    · have hEnd:t=0∨t=1:=by
        rcases eq_or_lt_of_le t.2.1 with he|ht0
        · exact Or.inl (Subtype.ext he.symm)
        rcases eq_or_lt_of_le t.2.2 with he|ht1
        · exact Or.inr (Subtype.ext he)
        exact (ht ⟨ht0,ht1⟩).elim
      rcases hEnd with rfl|rfl
      · exact connectedComponentIn_subset _ _ (hCO i h0) (Or.inl (mem_iUnion₂.2 ⟨x.1,x.2,hStar⟩))
      · exact connectedComponentIn_subset _ _ (hCO j h1) (Or.inl (mem_iUnion₂.2 ⟨x.1,x.2,hStar⟩))
  exact raySeparates_not_preconnected hd hc.1 hSep (isPreconnected_range γ.continuous) hNo (mem_range_self (0:I)) (mem_range_self (1:I))

end GeneralMultibrot.ActualPhaseAStarClassUniqueness

/- The correct periodic inverse star is the one containing the
actual divider. This is derived by an actual old-ray separator
between its two attached physical phase hosts. A connected
lifted proper path joining those hosts meets the true old star,
and the truncated old star travels into the target star under
the exact polynomial return. No independent choice of a
modular or symbolic inverse branch. -/
module
public import GeneralMultibrot.ActualStarArmCapGerm
public import GeneralMultibrot.ActualSingleCellRefinement
public import GeneralMultibrot.ActualRawStripNesting
public import GeneralMultibrot.ActualPhaseAStarPathClassification
public import GeneralMultibrot.ActualPhaseAStarVisits

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldCriticalGate
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualPhaseAOrbitCellIncidence
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualRawStripNesting GeneralMultibrot.ActualSingleCellRefinement
open GeneralMultibrot.ActualSeparatorPullback GeneralMultibrot.ActualPhaseAStarVisits
open GeneralMultibrot.ActualOuterCellSeparators GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualPhaseAStarPathClassification GeneralMultibrot.ActualStarArmCapGerm
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAFlowerAnnulus
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualCutCellSetup
open GeneralMultibrot.ActualPhaseAStarDiskSetup
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 2200000

/-- Any actual return fixing one physical divider sends its
entire genuine ray star into the same star. -/
theorem actual_H4_fixed_star_maps {d m:ℕ}(hd:2≤d){c a:ℂ}(hc:c∈multibrotSet d)
    (hF:((criticalIter d c)^[m]) a=a):
    MapsTo ((criticalIter d c)^[m]) (star d hd c a) (star d hd c a):=by
  intro z hz
  obtain ⟨u,hu,hR⟩:=mem_iUnion₂.1 hz
  obtain ⟨A,hA⟩:=exists_real_angle hu.1
  have hLand:A∈landingAngles d hd c a:=by change Tendsto (GeneralMultibrot.DynamicalRays.rayPt (chi d hd) c (phaseAngle A)) _ _;rw [hA];exact hu.2
  have hzR:z∈actualClosedRay hd c A a:=by rw [closedRay_phase_eq,hA];exact hR
  have hm:=actual_completed_ray_maps (k:=m) (b:=a) hd hc A hzR
  have hL:=actual_ray_shift_lands (k:=m) hd hc hLand
  rw [hF] at hm hL
  exact ray_sub_star hd hL hm

/-- The actual inverse component is pinned to a true divider by
the old ray separator. Connectedness of its truncated star
identifies the selected component exactly, without requiring its
proper representative already to pass through the divider. -/
theorem actual_H4_periodic_inverse_star_component {d m:ℕ}(hd:2≤d){c a:ℂ}
    (hc:c∈multibrotSet d)(hF:((criticalIter d c)^[m]) a=a)
    {H:ℝ}(hH:0<H){D T:Set ℂ}
    (hDlow:star d hd c a∩{z|greenPotential d c z<H}⊆D)
    (hDhigh:D⊆{z|greenPotential d c z<H})
    (hT:IsPreconnected T)(hTD:T⊆((criticalIter d c)^[m])⁻¹'D)
    {z w:ℂ}(hz:z∈T)(hw:w∈T)(hSep:RaySeparates hd c a z w):
    T⊆connectedComponentIn (((criticalIter d c)^[m])⁻¹'D) a:=by
  let F:ℂ→ℂ:=(criticalIter d c)^[m]
  let k:ℝ:=(d:ℝ)^m
  have hk:0<k:=by dsimp [k];positivity
  have hStarN:(phases d hd c a).Nonempty:=by
    obtain ⟨A,B,_,_,hA,_,_,_⟩:=hSep
    exact ⟨phaseAngle A,norm_phaseAngle A,hA⟩
  have haK:a∈filledJuliaSet d c:=by
    obtain ⟨u,hu⟩:=hStarN
    exact (isClosed_filledJuliaSet hd c).frontier_subset
      (GeneralMultibrot.DynamicalRays.landing_mem_boundary hd (globalChart d hd) hc hu.1 hu.2)
  let W:=star d hd c a∩{z|greenPotential d c z<H/k}
  have hWa:a∈W:=⟨star_center_mem hStarN,by change greenPotential d c a<H/k;rw [greenPotential_zero_of_mem_filled hd haK];exact div_pos hH hk⟩
  have hWcon:IsPreconnected W:=star_below_preconnected hd hc (div_pos hH hk)
  have hWD:W⊆F⁻¹'D:=by
    intro v hv
    apply hDlow
    refine ⟨actual_H4_fixed_star_maps hd hc hF hv.1,?_⟩
    change greenPotential d c (F v)<H
    rw [show F=(criticalIter d c)^[m] from rfl,greenPotential_iterate d hd]
    change k*greenPotential d c v<H
    rw [mul_comm]
    exact (lt_div_iff₀ hk).mp hv.2
  have hHit:∃v,v∈T∧v∈star d hd c a:=by
    by_contra! h
    exact raySeparates_not_preconnected hd hc hSep hT (disjoint_left.2 h) hz hw
  obtain ⟨v,hvT,hvS⟩:=hHit
  have hVg:=hDhigh (hTD hvT)
  change greenPotential d c (F v)<H at hVg
  rw [show F=(criticalIter d c)^[m] from rfl,greenPotential_iterate d hd] at hVg
  have hvW:v∈W:=⟨hvS,(lt_div_iff₀ hk).mpr (by simpa [k,mul_comm] using hVg)⟩
  have hvComp:v∈connectedComponentIn (F⁻¹'D) a:=hWcon.subset_connectedComponentIn hWa hWD hvW
  rw [connectedComponentIn_eq hvComp]
  exact hT.subset_connectedComponentIn hvT hTD

/-- Actual physical star, with exact same degree-p return and
two adjacent old host cells, instantiates the preceding inverse
component theorem. Only actual points of the connected lifted
proper path in those two hosts are required. -/
theorem actual_H4_periodic_state_star_component {d p q m:ℕ}(hd:2≤d)(hq:2≤q){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){H:ℝ}(hH:0<H){X:Set ℂ}
    (Lold:LittleReturn d c p)(Lnew:LittleReturn d c (p*q))(O:ReturnGeom Lold)(G:ReturnGeom Lnew)
    (St:CellSystem hd c H Lold X)
    (N:CellSystem hd c H Lnew (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lnew⊆littleFill Lold)
    (B:∀i:Fin p,CutCell hd c X (cell d hd c X H (St.sample i)) (actualFlower Lnew i) H)
    (x:↥X)(hm:p∣m){T:Set ℂ}(hT:IsPreconnected T)
    (hTD:T⊆((criticalIter d c)^[m])⁻¹'(actualStarDisk St B x))
    {i j:Fin p}(hij:i≠j)
    (hi:∃k:Fin (B i).m,((B i).b k:ℂ)=x.1)(hj:∃k:Fin (B j).m,((B j).b k:ℂ)=x.1)
    {z w:ℂ}(hz:z∈T)(hw:w∈T)
    (hzΩ:z∈cell d hd c X H (St.sample i))(hwΩ:w∈cell d hd c X H (St.sample j)):
    T⊆connectedComponentIn (((criticalIter d c)^[m])⁻¹'(actualStarDisk St B x)) x.1:=by
  have hOld(v:ℂ)(hv:v∈X):∃k,ExactPeriodicPoint d c v k∧1<‖cycleMultiplier d c v k‖:=by
    obtain ⟨k,hk,hP⟩:=St.oldPeriods v hv
    exact ⟨k,hP,hc.2.1 _ _ hP.periodic⟩
  obtain ⟨k,hk,hP⟩:=St.oldPeriods x.1 x.2
  have hxK:x.1∈filledJuliaSet d c:=(actual_new_mark_orbit_permutation hd hP).2.1 ⟨⟨0,hP.1⟩,rfl⟩
  obtain ⟨A,B₀,hA,hB,hNe⟩:=St.oldDividing x.1 x.2
  have hDiv:DividingMark hd c x.1:=⟨p,hy.1,A,B₀,hA,hB,hNe,(St.oldFullReturn _ x.2).2 A hA⟩
  obtain ⟨k,hk⟩:=hi
  obtain ⟨l,hl⟩:=hj
  have hxF0:x.1∈frontier (cell d hd c X H (St.sample i)):=hk ▸ ((B i).b k).2.2
  have hxF1:x.1∈frontier (cell d hd c X H (St.sample j)):=hl ▸ ((B j).b l).2.2
  obtain ⟨u,v,hu,hv,huL,hvL,hU,hV⟩:=actual_adjacent_cells_separated_at_common_center hd hc.1 hH St.oldFinite hOld
    hDiv x.2 hxK (mem_connectedComponentIn (St.sampleFree i)) (mem_connectedComponentIn (St.sampleFree j))
    (St.disjoint hij) (frontier_subset_closure hxF0) (frontier_subset_closure hxF1)
  have hSep:RaySeparates hd c x.1 z w:=⟨u,v,hu,hv,huL,hvL,hU hzΩ,hV hwΩ⟩
  have hState:=actual_state_star_disks hd hq hc hy hH Lold Lnew O G St N hSub B
  have hDisk:actualStarDisk St B x=connectedComponentIn (obstacle (Lnew:=Lnew) St B)ᶜ x.1:=(hState.2.2.1 x).1
  have hLow:star d hd c x.1∩{z|greenPotential d c z<H}⊆actualStarDisk St B x:=by
    rw [hDisk]
    exact actual_old_star_below_disk St B (actual_old_stars_miss_bodies hd hq hc hy hH Lold Lnew O G St N hSub B).2 x hDisk
  have hHigh:actualStarDisk St B x⊆{z|greenPotential d c z<H}:=by
    intro z hz
    have hNo:=connectedComponentIn_subset _ _ (hDisk ▸ hz)
    change greenPotential d c z<H
    exact lt_of_not_ge (fun h=>hNo (Or.inl (Or.inl (show z∈outer d c H from h))))
  have hFaux:∀s:ℕ,((criticalIter d c)^[p])^[s] x.1=x.1:=by
    intro s
    induction s with
    | zero=>rfl
    | succ s ih=>rw [iterate_succ_apply',ih,(St.oldFullReturn _ x.2).1]
  have hF:(criticalIter d c)^[m] x.1=x.1:=by
    obtain ⟨s,rfl⟩:=hm
    rw [iterate_mul]
    exact hFaux s
  exact actual_H4_periodic_inverse_star_component hd hc.1 hF hH hLow hHigh hT hTD hz hw hSep

end GeneralMultibrot.ActualDLRealAttachment

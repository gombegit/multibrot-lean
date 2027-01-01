/-
Private general-degree Multibrot.
Exact finite strip decomposition into all d inward sectors and pairwise
disjoint excluded sides, from the complete physical lifted boundary
list and true critical-value degree. No old-center exclusion is presumed
inside an intermediate strip.
-/
module
public import GeneralMultibrot.ActualRawBoundaryPairs
public import GeneralMultibrot.ActualExcludedStripSides
public import GeneralMultibrot.ActualCoLandingPeriod
public import GeneralMultibrot.DynamicalFullness

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualMarkedRayCuts
open GeneralMultibrot.ActualRawBoundaryPairs GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualBoundaryFiberCount GeneralMultibrot.ActualCompletedBoundaryLifts
open GeneralMultibrot.ActualSectorJordanApproach GeneralMultibrot.ActualOldGateArc
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.ActualFiniteStripCells
open GeneralMultibrot.ActualExcludedStripSides GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.ActualMarkedPreimageIsolation GeneralMultibrot.LittleReturnGeometry
noncomputable section
namespace GeneralMultibrot.ActualRawStripExactSides
set_option maxHeartbeats 2300000

/-- Actual closed exterior of a bounded Jordan domain is connected.
Use the verified plane Schoenflies theorem; it is not asserted from
mere simple connectedness or an unspecified boundary image. -/
theorem jordan_compl_preconnected {V:Set ℂ} (hV:TauCeti.IsJordanDomain V) : IsPreconnected Vᶜ := by
  obtain ⟨e,_,he,_⟩:=hV.isJordanCurve_frontier.exists_homeomorph_image_sphere
  have hEq := hV.isJordanCurve_frontier.eq_filledHull_sdiff_of_isOpen_of_isBounded hV.isOpen hV.isBounded
  rw [←he] at hEq
  rw [hEq,←Set.image_compl_eq e.bijective]
  have hExt:(closedBall (0:ℂ) 1)ᶜ={z:ℂ|1<‖z‖}:=by
    ext z; simp [mem_closedBall_zero_iff,not_le]
  have hCon:IsPreconnected (closure (closedBall (0:ℂ) 1)ᶜ) := by
    rw [hExt];exact (exterior_preconnected 1 zero_le_one).closure
  rw [closure_compl,interior_closedBall _ one_ne_zero] at hCon
  exact hCon.image _ e.continuous.continuousOn

/-- Choose the increasing angular order of two distinct actual rays,
or reverse their order with one turn, so that the prescribed physical
connected source is in the inward side. -/
theorem orient_actual_boundary_pair {d:ℕ} (hd:2≤d) {c x a u v:ℂ}
    (hc:c∈multibrotSet d) (hu:‖u‖=1) (hv:‖v‖=1) (huv:u≠v)
    (hU:Tendsto (rayPt (ActualRawBoundaryPairs.χ d hd) c u) (𝓝[>] 0) (𝓝 x))
    (hV:Tendsto (rayPt (ActualRawBoundaryPairs.χ d hd) c v) (𝓝[>] 0) (𝓝 x))
    {W:Set ℂ} (hW:IsPreconnected W) (ha:a∈W)
    (hDis:Disjoint W (closedRay (ActualRawBoundaryPairs.χ d hd) c u x∪
      closedRay (ActualRawBoundaryPairs.χ d hd) c v x)) :
    ∃ A B:ℝ,A<B ∧ B<A+1 ∧ A∈landingAngles d hd c x ∧ B∈landingAngles d hd c x ∧
      (actualClosedRay hd c A x∪actualClosedRay hd c B x=
        closedRay (ActualRawBoundaryPairs.χ d hd) c u x∪closedRay (ActualRawBoundaryPairs.χ d hd) c v x) ∧
      W⊆connectedComponentIn (actualClosedRay hd c A x∪actualClosedRay hd c B x)ᶜ
        (physicalStrip hd c (1,(A+B)/2)) := by
  obtain ⟨A,hA⟩:=exists_real_angle hu
  obtain ⟨B0,hB0⟩:=exists_real_angle hv
  let k:ℤ := -⌊B0-A⌋
  let B := B0+(k:ℝ)
  have hB:phaseAngle B=v:=by rw [show B=B0+(k:ℝ) from rfl,phaseAngle_add_int,hB0]
  have hABw:A≤B:=by dsimp [B,k];push_cast;linarith [Int.floor_le (B0-A)]
  have hAB:A<B:=lt_of_le_of_ne hABw (fun he=>huv (hA.symm.trans ((congrArg phaseAngle he).trans hB)))
  have hB1:B<A+1:=by dsimp [B,k];push_cast;linarith [Int.lt_floor_add_one (B0-A)]
  have hAL:A∈landingAngles d hd c x:=by change Tendsto (rayPt _ c (phaseAngle A)) _ _;rw [hA];exact hU
  have hBL:B∈landingAngles d hd c x:=by change Tendsto (rayPt _ c (phaseAngle B)) _ _;rw [hB];exact hV
  have hA':Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 x):=by
    simp only [physicalStrip_eq_angle_ray,hA];exact hU
  have hB':Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 x):=by
    simp only [physicalStrip_eq_angle_ray,hB];exact hV
  let G := actualClosedRay hd c A x∪actualClosedRay hd c B x
  let S := connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
  let T := connectedComponentIn Gᶜ (physicalStrip hd c (1,(B+A+1)/2))
  have hG:G=closedRay (ActualRawBoundaryPairs.χ d hd) c u x∪closedRay (ActualRawBoundaryPairs.χ d hd) c v x:=by
    dsimp [G]
    rw [closedRay_phase_eq,closedRay_phase_eq,hA,hB]
  have hWsub:W⊆Gᶜ:=fun z hz h=>disjoint_left.1 hDis hz (hG ▸ h)
  obtain ⟨_,_,_,hCover,_,_⟩:=dynamical_ray_pair_two_components hd hc hAB hB1 hA' hB'
  have haC:a∈S∪T:=by change S∪T=Gᶜ at hCover;rw [hCover];exact hWsub ha
  rcases haC with haS|haT
  · have hSub:W⊆S:=by
      have h:=hW.subset_connectedComponentIn ha hWsub
      have e:S=connectedComponentIn Gᶜ a:=connectedComponentIn_eq haS
      exact Eq.mpr (congrArg (fun B:Set ℂ=>W⊆B) e) h
    exact ⟨A,B,hAB,hB1,hAL,hBL,hG,hSub⟩
  · have hA1:A+1∈landingAngles d hd c x:=by simpa using landingAngles_add_int hAL 1
    have hA1eq:actualClosedRay hd c (A+1) x=actualClosedRay hd c A x:=by
      rw [closedRay_phase_eq,closedRay_phase_eq,show phaseAngle (A+1)=phaseAngle A by simpa using phaseAngle_add_int A 1]
    have hG':actualClosedRay hd c B x∪actualClosedRay hd c (A+1) x=G:=by
      rw [hA1eq,union_comm]
    have hSub:W⊆T:=by
      have h:=hW.subset_connectedComponentIn ha hWsub
      have e:T=connectedComponentIn Gᶜ a:=connectedComponentIn_eq haT
      exact Eq.mpr (congrArg (fun B:Set ℂ=>W⊆B) e) h
    refine ⟨B,A+1,hB1,by linarith,hBL,hA1,hG'.trans hG,?_⟩
    rw [hG',show (B+(A+1))/2=(B+A+1)/2 by ring]
    exact hSub

/-- Each intermediate value-phase raw strip really has d marked
vertex pairs, its full content is the intersection of their inward
sides and low Green region, and their excluded open sides are pairwise
disjoint. -/
theorem actual_value_strip_inward_excluded {d n:ℕ} (hd:2≤d) (hn:0<n)
    {c q a:ℂ} (hc:c∈multibrotSet d) {A B H:ℝ} (hH:0<H)
    (hAB:A<B) (hB1:B<A+1)
    (hA:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 q))
    (hB:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 q))
    (hReg:q∉criticalValueSet d c n)
    (hcV:c∈sectorBelow hd c A B H q)
    (ha:(criticalIter d c)^[n] a∈sectorBelow hd c A B H q)
    (hAvoid:∀ z∈connectedComponentIn (((criticalIter d c)^[n])⁻¹' (sectorBelow hd c A B H q)) a,
      ∀ i<n-1,(criticalIter d c)^[i] z≠0) :
    let V:=sectorBelow hd c A B H q
    let W:=connectedComponentIn (((criticalIter d c)^[n])⁻¹' V) a
    ∃ x:Fin d → ℂ,∃ L R:Fin d → ℝ,Injective x ∧
      range x={z|z∈closure W∧(criticalIter d c)^[n] z=q} ∧
      (∀ i,L i<R i ∧ R i<L i+1 ∧ L i∈landingAngles d hd c (x i) ∧ R i∈landingAngles d hd c (x i)) ∧
      let I := fun i=>connectedComponentIn (actualClosedRay hd c (L i) (x i)∪actualClosedRay hd c (R i) (x i))ᶜ
        (physicalStrip hd c (1,(L i+R i)/2))
      let E := fun i=>connectedComponentIn (actualClosedRay hd c (L i) (x i)∪actualClosedRay hd c (R i) (x i))ᶜ
        (physicalStrip hd c (1,(R i+L i+1)/2))
      W={z|greenPotential d c z<H/(d:ℝ)^n}∩⋂ i,I i ∧
      Pairwise (fun i j=>Disjoint (E i) (E j)) := by
  dsimp only
  let F:ℂ → ℂ:=(criticalIter d c)^[n]
  let V:=sectorBelow hd c A B H q
  let W:=connectedComponentIn (F⁻¹' V) a
  let X:={z:ℂ // z∈closure W∧F z=q}
  let HD:=H/(d:ℝ)^n
  have hHD:0<HD:=by dsimp [HD];positivity
  have hVJ:TauCeti.IsJordanDomain V:=actual_truncated_sector_jordan_domain hd hc hH hAB hB1 hA hB
  have hq: q∈closure V:=by
    apply frontier_subset_closure
    have e:=target_ray_segment hd hc hH hAB hB1 hA hB (v:=stripExp (0,A)) (Or.inl rfl) (t:=0)
      ⟨le_rfl,hH.le⟩
    simpa [extendLanding] using e
  have hCard:Nat.card X=d:=value_phase_boundary_fiber_natCard hd c hn hVJ.isOpen
    hVJ.isConnected.isPreconnected hVJ.isBounded (jordan_compl_preconnected hVJ) hcV ha hAvoid
    hq hReg hVJ.isPreconnectedApproachAt
  let e:X≃Fin d:=(Nat.equivFinOfCardPos (show Nat.card X≠0 by rw [hCard];omega)).trans (finCongr hCard)
  let x:Fin d → ℂ:=fun i=>(e.symm i).1
  have hxInj:Injective x:=fun i j he=>e.symm.injective (Subtype.ext he)
  have hxRange:range x={z|z∈closure W∧F z=q}:=by
    ext z;constructor
    · rintro ⟨i,rfl⟩
      exact (e.symm i).2
    · intro hz
      exact ⟨e ⟨z,hz⟩,by simp [x]⟩
  obtain ⟨α,β,hPh,hDis,hFr⟩:=actual_raw_boundary_pairs hd hc hH hAB hB1 hA hB hReg a
  have hWc:IsPreconnected W:=isPreconnected_connectedComponentIn
  have hWa:a∈W:=mem_connectedComponentIn ha
  have hWo:IsOpen W:=(hVJ.isOpen.preimage (return_continuous d c n)).connectedComponentIn
  choose L R hLR hR1 hL hR hEq hIn using fun i:Fin d=>
    orient_actual_boundary_pair hd hc (hPh (e.symm i)).1 (hPh (e.symm i)).2.1
      (hPh (e.symm i)).2.2.1 (hPh (e.symm i)).2.2.2.2.2.1
      (hPh (e.symm i)).2.2.2.2.2.2 hWc hWa (hDis (e.symm i))
  have hLland(i:Fin d):Tendsto (fun t=>physicalStrip hd c (t,L i)) (𝓝[>] 0) (𝓝 (x i)):=by
    have e:=hL i
    change Tendsto (rayPt (ActualRawBoundaryPairs.χ d hd) c (phaseAngle (L i))) _ _ at e
    simpa only [physicalStrip_eq_angle_ray] using e
  have hRland(i:Fin d):Tendsto (fun t=>physicalStrip hd c (t,R i)) (𝓝[>] 0) (𝓝 (x i)):=by
    have e:=hR i
    change Tendsto (rayPt (ActualRawBoundaryPairs.χ d hd) c (phaseAngle (R i))) _ _ at e
    simpa only [physicalStrip_eq_angle_ray] using e
  let G:=fun i=>actualClosedRay hd c (L i) (x i)∪actualClosedRay hd c (R i) (x i)
  have hPairDis:Pairwise (fun i j=>Disjoint (G i) (G j)):=by
    intro i j hij
    exact (star_disjoint hd hc (fun he=>hij (hxInj he))).mono
      (union_subset (ray_sub_star hd (hL i)) (ray_sub_star hd (hR i)))
      (union_subset (ray_sub_star hd (hL j)) (ray_sub_star hd (hR j)))
  have hFront:frontier W⊆outer d c HD∪⋃ i,G i:=by
    intro z hz
    rcases hFr hz with h|h
    · exact Or.inl h
    · obtain ⟨u,hu⟩:=mem_iUnion.1 h
      refine Or.inr (mem_iUnion.2 ⟨e u,?_⟩)
      rw [show G (e u)=_ from hEq (e u)]
      simpa using hu
  have hWH:W⊆{z|greenPotential d c z<HD}:=by
    intro z hz
    have hWmap:W⊆F⁻¹' V:=connectedComponentIn_subset _ _
    have h:(F z)∈V:=hWmap hz
    have hH':greenPotential d c (F z)<H:=h.2
    rw [show greenPotential d c (F z)=(d:ℝ)^n*greenPotential d c z from greenPotential_iterate d hd c z n] at hH'
    exact (lt_div_iff₀ (by positivity:0<(d:ℝ)^n)).2 (by rwa [mul_comm])
  let I:=fun i=>connectedComponentIn (G i)ᶜ (physicalStrip hd c (1,(L i+R i)/2))
  let E:=fun i=>connectedComponentIn (G i)ᶜ (physicalStrip hd c (1,(R i+L i+1)/2))
  have hEqW:W={z|greenPotential d c z<HD}∩⋂ i,I i:=
    actual_strip_by_boundary_pairs hd (by omega:0<d) hc hHD hLR hR1 hLland hRland hPairDis hWo hWc hWa hWH hIn hFront
  refine ⟨x,L,R,hxInj,hxRange,fun i=>⟨hLR i,hR1 i,hL i,hR i⟩,hEqW,?_⟩
  intro i j hij
  have hiC:x i∈closure W:=(e.symm i).2.1
  have hjC:x j∈closure W:=(e.symm j).2.1
  exact excluded_side_pair_disjoint hd hc (fun he=>hij (hxInj he))
    (hLR i) (hR1 i) (hLR j) (hR1 j) (hL i) (hR i) (hL j) (hR j)
    (closure_mono (hIn j) hiC) (closure_mono (hIn i) hjC)

end GeneralMultibrot.ActualRawStripExactSides

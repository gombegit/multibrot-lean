/- A model pair of matched actual co-landing rays which separates
the candidate periodic landing from the new compact survivor induces
one genuine physical finite ray-cut component containing the survivor
and excluding the candidate even from its closure. -/
module
public import GeneralMultibrot.ActualSharedRelativeChartSelection
public import GeneralMultibrot.ActualPrimitiveClosedPairLandingDirect
public import GeneralMultibrot.ActualIntrinsicSameSide
public import GeneralMultibrot.ActualCompactPairSide
public import GeneralMultibrot.ActualRelativeSlitGraph
public import GeneralMultibrot.ActualPairedRelativePuzzleMarking

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualPairedRelativePuzzleMarking
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualIntrinsicSameSide GeneralMultibrot.ActualCompactPairSide
open GeneralMultibrot.ActualRelativeSlitGraph GeneralMultibrot.ActualCompactRayGraphPairCriterion
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPuzzleDomainMapping
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualPrimitiveClosedPairLandingDirect
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.ActualPairedRelativePuzzleComponents GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualOrbitPortraitUnlink (physicalStrip_eq_angle_ray)
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualPrimitiveIntrinsicPairSeparator
set_option maxHeartbeats 2100000

theorem actual_intrinsic_matched_pair_excludes_landing {d n m:ℕ}(hd:2≤d)
    {a b x y w u:ℂ}(ha:a∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b n}{Ca:ModelChart S.base.left}{Cb:ModelChart S.base.right}
    (M:PairedPuzzleMarking S Ca Cb x y m){i j:M.X}(hij:i≠j)
    (hStar:M.za i=M.za j){K E:Set ℂ}(hK:K⊆littleFill S.base.left.L)
    (h0:(0:ℂ)∈K)(hw:w∈littleFill S.base.left.L)
    (hAvoid:∀z∈K,z≠M.za i)(hwAvoid:w≠M.za i)
    (hInside:∀z∈K,Ca.J z∈connectedComponentIn
      (pairCompact hd Ca.a (M.qa i) (M.qa j) (Ca.J (M.za i)))ᶜ 0)
    (hOut:Ca.J w∉connectedComponentIn
      (pairCompact hd Ca.a (M.qa i) (M.qa j) (Ca.J (M.za i)))ᶜ 0)
    (hE:∀v∈E,‖v‖=1)
    (hEK:∀v∈E,∃z∈K,Tendsto
      (rayPt (fun p=>globalChi d hd p.1 p.2) a v) (𝓝[>]0) (𝓝 z))
    (hu:u∈closure E)(hLand:Tendsto
      (rayPt (fun p=>globalChi d hd p.1 p.2) a u) (𝓝[>]0) (𝓝 w)):False:=by
  let K₀:=littleFill S.base.left.L
  have hSub:K₀⊆S.base.left.L.V:=(littleFill_subset_U _).trans
    (subset_closure.trans S.base.left.L.closureIn)
  have hKG:K₀⊆filledJuliaSet d a:=tracked_fill_subset_global S.base.hn S.base.left
  obtain ⟨A,B,hAB,hB1,hAi,hBj⟩:=distinct_phases_ordered_angles (M.unit i) (M.unit j)
    (fun he=>hij (Subtype.ext he))
  obtain ⟨P,Q,hPQ,hQ1,hPi,hQj⟩:=distinct_phases_ordered_angles (M.qaUnit i) (M.qaUnit j)
    (fun he=>hij (M.qaInj he))
  have hA:A∈landingAngles d hd a (M.za i):=by
    change Tendsto (rayPt _ a (phaseAngle A)) _ _
    rw [hAi];exact M.zaLand i
  have hB:B∈landingAngles d hd a (M.za i):=by
    change Tendsto (rayPt _ a (phaseAngle B)) _ _
    rw [hBj,hStar];exact M.zaLand j
  have hP:P∈landingAngles d hd Ca.a (Ca.J (M.za i)):=by
    change Tendsto (rayPt _ Ca.a (phaseAngle P)) _ _
    rw [hPi];exact M.qaLand i
  have hQ:Q∈landingAngles d hd Ca.a (Ca.J (M.za i)):=by
    change Tendsto (rayPt _ Ca.a (phaseAngle Q)) _ _
    rw [hQj,hStar];exact M.qaLand j
  have hAP:Tendsto (fun t=>globalPhi d hd Ca.a (Ca.J (physicalStrip hd a (t,A))))
      (𝓝[>]0) (𝓝 (phaseAngle P)):=by
    simp only [physicalStrip_eq_angle_ray,hAi,hPi];exact M.qaLim i
  have hBQ:Tendsto (fun t=>globalPhi d hd Ca.a (Ca.J (physicalStrip hd a (t,B))))
      (𝓝[>]0) (𝓝 (phaseAngle Q)):=by
    simp only [physicalStrip_eq_angle_ray,hBj,hQj];exact M.qaLim j
  have h0K:0∈K₀:=hK h0
  have h0G:0∈filledJuliaSet d a:=hKG h0K

  have hAL:Tendsto (fun t=>physicalStrip hd a (t,A)) (𝓝[>]0) (𝓝 (M.za i)):=by
    simp only[physicalStrip_eq_angle_ray]
    exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd a (t,B)) (𝓝[>]0) (𝓝 (M.za i)):=by
    simp only[physicalStrip_eq_angle_ray]
    exact hB
  let D:=actualClosedRay hd a A (M.za i) ∪ actualClosedRay hd a B (M.za i)
  let V:=connectedComponentIn Dᶜ (0:ℂ)
  have hCompare(z:ℂ)(hz:z∈K₀)(hNe:z≠M.za i):
      z∈V↔Ca.J z∈connectedComponentIn
        (pairCompact hd Ca.a (M.qa i) (M.qa j) (Ca.J (M.za i)))ᶜ 0:=by
    have hzM:Ca.J z∈filledJuliaSet d Ca.a:=Ca.Img ▸ mem_image_of_mem _ hz
    have h0M:Ca.J (0:ℂ)∈filledJuliaSet d Ca.a:=Ca.Img ▸ mem_image_of_mem _ h0K
    have hNeM:Ca.J z≠Ca.J (M.za i):=fun he=>hNe (Ca.Ji (hSub hz) (hSub (M.zaK i)) he)
    have h0NeM:Ca.J (0:ℂ)≠Ca.J (M.za i):=fun he=>
      hAvoid 0 h0 (Ca.Ji (hSub h0K) (hSub (M.zaK i)) he)
    have hPhys:=actual_full_pair_same_side_iff hd ha.1 hAB hB1 hAL hBL
      h0G (hKG hz) (hAvoid 0 h0) hNe
    have hMod:=actual_compact_pair_same_side_iff hd Ca.ha.1 hPQ hQ1 hP hQ
      h0M hzM h0NeM hNeM
    have hIntr:=actual_intrinsic_same_side_iff hd S.base.hn ha S.base.left Ca
      (M.zaK i) h0K hz (hAvoid 0 h0) hNe hAB hB1 hPQ hQ1 hA hB hP hQ hAP hBQ
    rw[hPi,hQj,Ca.J0] at hMod
    rw[Ca.J0] at hIntr
    exact hPhys.trans (hIntr.trans hMod.symm)
  have hKv:K⊆V:=fun z hz=>(hCompare z (hK hz) (hAvoid z hz)).2 (hInside z hz)
  have hwV:w∉V:=fun h=>hOut ((hCompare w hw hwAvoid).1 h)
  exact hwV (actual_closed_pair_landing_from_phases hd ha.1 hAL hBL hE hKv hEK hu hLand hwAvoid)

end GeneralMultibrot.ActualPrimitiveIntrinsicPairSeparator

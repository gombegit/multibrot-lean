/-
Private general-degree Multibrot. Actual physical separation input
to AL S2 for paths between two distinct old-phase flowers. The
physical outer-cut count is h+1 at time hp, while an inner beta
cannot be separated from any of its actual old little phase by
any other center of time t.
-/
module
public import GeneralMultibrot.ActualPhaseAFlowerGrowth

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAOrbitCellIncidence GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOuterCellSeparators GeneralMultibrot.ActualOuterFirstSeparator GeneralMultibrot.ActualSeparatorPullback
open GeneralMultibrot.ActualPhaseAOuterGrowth GeneralMultibrot.ActualPhaseAInnerNoCut GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualSingleCellRefinement GeneralMultibrot.ActualAdjacentStarCellRefinement
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualSectorJordanApproach
open GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.RepellingLandingMotion
noncomputable section
namespace GeneralMultibrot.ActualPhaseAStarVisits
set_option maxHeartbeats 2200000

/-- Two distinct true old cells adjacent to the same old center occupy
different actual consecutive sectors there. In one sector the
checked local Jordan approach and isolation of every other old star
give a single old host touching the center. This is valid for
arbitrary degree and all numbers of rays. -/
theorem actual_adjacent_cells_separated_at_common_center {d:ℕ} (hd:2≤d) {c a b x:ℂ}
    (hc:c∈multibrotSet d) {H:ℝ} (hH:0<H) {X:Set ℂ} (hX:X.Finite)
    (hOld:∀v∈X,∃p,ExactPeriodicPoint d c v p∧1<‖cycleMultiplier d c v p‖)
    (hDiv:DividingMark hd c x) (hxX:x∈X) (hxK:x∈filledJuliaSet d c)
    (ha:a∈cell d hd c X H a) (hb:b∈cell d hd c X H b)
    (hDis:Disjoint (cell d hd c X H a) (cell d hd c X H b))
    (hxa:x∈closure (cell d hd c X H a)) (hxb:x∈closure (cell d hd c X H b)) :
    ∃ A B:ℝ,A<B∧B<A+1∧A∈landingAngles d hd c x∧B∈landingAngles d hd c x∧
      cell d hd c X H a⊆inside hd c x A B∧cell d hd c X H b⊆outside hd c x A B := by
  let Ω:=cell d hd c X H a
  let Ξ:=cell d hd c X H b
  have hΩ:Ω⊆(truncatedCuts d hd c X H)ᶜ:=connectedComponentIn_subset _ _
  have hΞ:Ξ⊆(truncatedCuts d hd c X H)ᶜ:=connectedComponentIn_subset _ _
  obtain ⟨p,hp,hμ⟩:=hOld x hxX
  obtain ⟨m,hm,A0,B0,hA0,hB0,hNe,hP0⟩:=hDiv
  have haNo:a∉star d hd c x:=fun he=>hΩ ha (Or.inl (mem_iUnion₂.2 ⟨x,hxX,he⟩))
  obtain ⟨A,B,hGap,hB1,haU⟩:=actual_point_inside_adjacent_star_sector hd hm hc hp hμ hA0 hB0 hNe hP0 haNo
  let U:=inside hd c x A B
  have hPair:cut hd c x A B⊆star d hd c x:=union_subset (ray_sub_star hd hGap.1) (ray_sub_star hd hGap.2.1)
  have hΩU:Ω⊆U:=by
    change Ω⊆connectedComponentIn (actualClosedRay hd c A x∪actualClosedRay hd c B x)ᶜ _
    rw [connectedComponentIn_eq haU]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn ha
      (fun z hz he=>hΩ hz (Or.inl (mem_iUnion₂.2 ⟨x,hxX,hPair he⟩)))
  have hbU:b∉U:=by
    intro hbU
    have hB:Ξ⊆U:=by
      change Ξ⊆connectedComponentIn (cut hd c x A B)ᶜ _
      rw [connectedComponentIn_eq hbU]
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hb
        (fun z hz he=>hΞ hz (Or.inl (mem_iUnion₂.2 ⟨x,hxX,hPair he⟩)))
    obtain ⟨r,hr,hIso⟩:=actual_preimage_stars_local_isolation (n:=0) hd hc hX hOld (full_phases_finite_nonempty hd hc hp hμ).2
    have hG:Continuous (fun w=>greenPotential d c w):=(continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
    obtain ⟨s,hs,hsG⟩:=Metric.mem_nhds_iff.mp (hG.continuousAt (Iio_mem_nhds (show greenPotential d c x<H by rw [greenPotential_zero_of_mem_filled hd hxK];exact hH)))
    have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 x):=by simp only [physicalStrip_eq_angle_ray];exact hGap.1
    have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 x):=by simp only [physicalStrip_eq_angle_ray];exact hGap.2.1
    obtain ⟨δ,hδ,P,hP,hPc,hCover⟩:=actual_sector_local_approach hd hc hGap.2.2.1 hB1 hAL hBL (lt_min hr hs)
    change P⊆U∩ball x (min r s) at hP
    change U∩ball x δ⊆P at hCover
    obtain ⟨u,hu,huΩ⟩:=mem_closure_iff_nhds.1 hxa _ (ball_mem_nhds x hδ)
    obtain ⟨v,hv,hvΞ⟩:=mem_closure_iff_nhds.1 hxb _ (ball_mem_nhds x hδ)
    have huP:u∈P:=hCover ⟨hΩU huΩ,hu⟩
    have hvP:v∈P:=hCover ⟨hB hvΞ,hv⟩
    have hPS:P⊆(truncatedCuts d hd c X H)ᶜ:=by
      intro z hz he
      rcases he with he|he
      · obtain ⟨w,hw,hzw⟩:=mem_iUnion₂.1 he
        by_cases h:w=x
        · subst w;exact disjoint_left.1 (complete_star_avoids_adjacent_sector hd hc hGap hB1) hzw (hP hz).1
        · exact disjoint_left.1 (hIso w (by simpa using hw) h) (ball_subset_ball (min_le_left _ _) (hP hz).2) hzw
      · exact not_le_of_gt (hsG (ball_subset_ball (min_le_right _ _) (hP hz).2)) he
    have hvΩ:v∈Ω:=by
      change v∈connectedComponentIn (truncatedCuts d hd c X H)ᶜ a
      rw [connectedComponentIn_eq huΩ]
      exact hPc.subset_connectedComponentIn huP hPS hvP
    exact disjoint_left.1 hDis hvΩ hvΞ
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 x):=by simp only [physicalStrip_eq_angle_ray];exact hGap.1
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 x):=by simp only [physicalStrip_eq_angle_ray];exact hGap.2.1
  obtain ⟨_,_,_,hCov,_,_⟩:=dynamical_ray_pair_two_components hd hc hGap.2.2.1 hB1 hAL hBL
  have hbNo:b∉cut hd c x A B:=fun he=>hΞ hb (Or.inl (mem_iUnion₂.2 ⟨x,hxX,hPair he⟩))
  have hbW:b∈outside hd c x A B:=(hCov.symm ▸ hbNo : b∈U∪outside hd c x A B).resolve_left hbU
  have hΞW:Ξ⊆outside hd c x A B:=by
    change Ξ⊆connectedComponentIn (cut hd c x A B)ᶜ _
    rw [connectedComponentIn_eq hbW]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hb
      (fun z hz he=>hΞ hz (Or.inl (mem_iUnion₂.2 ⟨x,hxX,hPair he⟩)))
  exact ⟨A,B,hGap.2.2.1,hB1,hGap.1,hGap.2.1,hΩU,hΞW⟩

/-- An inner old beta cannot be separated from any point in the whole
actual old filled phase by another any-depth old preimage star.
Consequently it cannot be separated from the genuine next flower. -/
theorem actual_state_inner_no_separation {d p:ℕ} (hd:2≤d) {c a:ℂ}
    (hc:c∈RepellingInfinite d) {H:ℝ} {X:Set ℂ}
    (L:LittleReturn d c p) (O:ReturnGeom L) (S:CellSystem hd c H L X)
    {J:ℂ→ℂ} {V0:Set ℂ} (T:HybridGeom (a:=a) L J V0) (i:Fin p) :
    ∀t:ℕ,∀v z:ℂ,(criticalIter d c)^[t] v∈X→v≠(criticalIter d c)^[i.val] S.y→
      z∈(criticalIter d c)^[i.val+1] '' littleFill L→
      ¬RaySeparates hd c v ((criticalIter d c)^[i.val] S.y) z := by
  let f:=criticalIter d c
  let K:=f^[i.val+1] '' littleFill L
  let β:=f^[i.val] S.y
  have hp:0<p:=by have hi:=i.isLt;omega
  have hβ:β∈K:=by
    have e:(S.marks i).x (S.reserved i)∈range (S.marks i).x:=mem_range_self _
    rw [S.fullFiber i,S.reserve i] at e
    exact e.1
  have hKglob:K⊆filledJuliaSet d c:=by
    rintro _ ⟨w,hw,rfl⟩
    have hwK:=littleCycle_subset_filled hp L (mem_littleCycle.2 ⟨0,hp,w,hw,rfl⟩)
    have hInv:MapsTo f (filledJuliaSet d c) (filledJuliaSet d c):=
      fun z hz=>by rwa [←preimage_filledJuliaSet hd c] at hz
    exact (hInv.iterate _) hwK
  intro t v z hv hvNe hz hSep
  have hPc:IsPreconnected (K\{v}):=actual_state_inner_preimages_noncut hd hc L O S T i t v hv
  have hPh:(phases d hd c v).Nonempty:=by obtain ⟨A,B,hAB,hB1,hA,hB,_,_⟩:=hSep;exact ⟨phaseAngle A,norm_phaseAngle A,hA⟩
  have hNo:Disjoint (K\{v}) (star d hd c v):=by
    refine disjoint_left.2 ?_
    intro w hw hwV
    have e:w∈filledJuliaSet d c∩star d hd c v:=⟨hKglob hw.1,hwV⟩
    rw [star_filled_inter hd hc.1 hPh] at e
    exact hw.2 e
  exact raySeparates_not_preconnected hd hc.1 hSep hPc hNo ⟨hβ,fun he=>hvNe (mem_singleton_iff.1 he).symm⟩
    ⟨hz,fun he=>raySeparates_ne_right hd hSep (mem_singleton_iff.1 he).symm⟩

end GeneralMultibrot.ActualPhaseAStarVisits

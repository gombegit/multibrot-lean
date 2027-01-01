/-
Private general-degree Multibrot. Any genuine old gate whose two
endpoint rays have the same old landing vertex is the sole gate of
a one-neighbor cell; therefore in a cell with more than one genuine
adjacent old center each actual gate is bounded by distinct centers.
-/
module
public import GeneralMultibrot.ActualGlobalGateCount
public import GeneralMultibrot.ActualOldGateArc

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldCriticalGate
open GeneralMultibrot.ActualGlobalGateCount GeneralMultibrot.ActualOldGateArc
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCharacteristicSectorCore GeneralMultibrot.ActualSectorJordanApproach
open GeneralMultibrot.ActualMarkedRayCuts GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualCoLandingPeriod
noncomputable section
namespace GeneralMultibrot.ActualGateDistinctCenters
set_option maxHeartbeats 1700000

/-- If both endpoints of one complete old angular gate land at the
same genuine old mark b, its entire actual cell is the associated
truncated sector, with exactly the single adjacent old vertex b. -/
theorem actual_same_center_gate_single_neighbor {d:ℕ} (hd:2≤d) {c a b:ℂ}
    (hc:c∈multibrotSet d) {X:Set ℂ} (hX:X.Finite)
    (hOld:∀x∈X,∃p,ExactPeriodicPoint d c x p∧1<‖cycleMultiplier d c x p‖)
    {H:ℝ} (hH:0<H) (hb:b∈X) (g:↥(gatePairs hd c X (cell d hd c X H a) H))
    (hA:g.1.1∈landingAngles d hd c b) (hB:g.1.2∈landingAngles d hd c b) :
    cell d hd c X H a=sectorBelow hd c g.1.1 g.1.2 H b∧
      X∩frontier (cell d hd c X H a)={b} := by
  let A:=g.1.1
  let B:=g.1.2
  let Ω:=cell d hd c X H a
  let U:=inside hd c b A B
  let S:=sectorBelow hd c A B H b
  have hAB:A<B:=g.2.2.1.2.2.1
  have hB1:B<A+1:=g.2.2.2.1
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b):=by
    simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b):=by
    simp only [physicalStrip_eq_angle_ray];exact hB
  have hNo:Disjoint (oldCuts d hd c X) U:=by
    refine disjoint_left.2 ?_
    intro z hz hzU
    obtain ⟨x,hx,hStar⟩:=mem_iUnion₂.1 hz
    obtain ⟨u,hu,hRay⟩:=mem_iUnion₂.1 hStar
    obtain ⟨θ,hθ⟩:=exists_real_angle hu.1
    have hL:θ∈landingAngles d hd c x:=by
      change Tendsto (rayPt _ c (phaseAngle θ)) _ _
      rw [hθ];exact hu.2
    have hMark(j:ℤ):θ+j∈oldAngles hd c X:=by
      change phaseAngle (θ+j)∈oldPhaseUnion hd c X
      rw [phaseAngle_add_int,hθ];exact mem_iUnion₂.2 ⟨x,hx,hu⟩
    have hLine:=ray_outside_sector_of_angle_exclusion hd hc hAB hB1 hA hB hL
      (fun j=>g.2.2.1.2.2.2.2 _ (hMark j))
    have hR:z∈actualClosedRay hd c θ x:=by rw [closedRay_phase_eq,hθ];exact hRay
    exact disjoint_left.1 hLine hR hzU
  have hGSub:cut hd c b A B⊆oldCuts d hd c X:=by
    intro z hz
    exact mem_iUnion₂.2 ⟨b,hb,(union_subset (ray_sub_star hd hA) (ray_sub_star hd hB)) hz⟩
  have hSub:S⊆(truncatedCuts d hd c X H)ᶜ:=by
    rintro z ⟨hz,hzH⟩ (hOld'|hOut)
    · exact disjoint_left.1 hNo hOld' hz
    · change H≤greenPotential d c z at hOut
      change greenPotential d c z<H at hzH
      exact (not_le_of_gt hzH) hOut
  have hPc:IsPreconnected S:=actual_truncated_left_sector_preconnected hd hc hAB hB1 hH hAL hBL
  obtain ⟨_,_,_,_,hE,_⟩:=dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  let p:=physicalStrip hd c (H/2,(A+B)/2)
  have hpΩ:p∈Ω:=g.2.2.2.2 ⟨(H/2,(A+B)/2),⟨⟨half_pos hH,half_lt_self hH⟩,by constructor <;> linarith⟩,rfl⟩
  have hpS:p∈S:=⟨hE ⟨(H/2,(A+B)/2),⟨half_pos hH,by constructor <;> linarith⟩,rfl⟩,by
    change greenPotential d c (physicalStrip hd c (H/2,(A+B)/2))<H
    rw [physicalStrip_green hd hc (half_pos hH)];exact half_lt_self hH⟩
  have hΩS:Ω⊆S:=by
    have hΩsub:Ω⊆(cut hd c b A B)ᶜ:=fun z hz h=>connectedComponentIn_subset _ _ hz (Or.inl (hGSub h))
    have hUeq:U=connectedComponentIn (cut hd c b A B)ᶜ p:=connectedComponentIn_eq hpS.1
    intro z hz
    refine ⟨?_,?_⟩
    · change z∈U;rw [hUeq];exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hpΩ hΩsub hz
    · change greenPotential d c z<H
      exact lt_of_not_ge (fun e=>connectedComponentIn_subset _ _ hz (Or.inr (show z∈outer d c H from e)))
  have hEq:Ω=S:=subset_antisymm hΩS (by
    have e:Ω=connectedComponentIn (truncatedCuts d hd c X H)ᶜ p:=connectedComponentIn_eq hpΩ
    rw [e];exact hPc.subset_connectedComponentIn hpS hSub)
  refine ⟨hEq,?_⟩
  ext z;constructor
  · rintro ⟨hzX,hzF⟩
    have hzK:z∈filledJuliaSet d c:=by
      obtain ⟨n,hn,hμ⟩:=hOld z hzX
      obtain ⟨u,hu⟩:=(full_phases_finite_nonempty hd hc hn hμ).2
      exact (isClosed_filledJuliaSet hd c).frontier_subset (landing_mem_boundary hd (globalChart d hd) hc hu.1 hu.2)
    have hzG:=greenPotential_zero_of_mem_filled hd hzK
    change z∈frontier Ω at hzF
    rw [hEq] at hzF
    change z∈frontier (_∩{z:ℂ|greenPotential d c z<H}) at hzF
    rw [actual_truncated_sector_frontier_eq hd hc hH hAB hB1 hAL hBL,
      capJordan_eq_three_arcs hd c (q:=b) hH hAB] at hzF
    rcases hzF with (⟨t,ht,e⟩|⟨⟨t,θ⟩,⟨ht,hθ⟩,e⟩)|⟨t,ht,e⟩
    · rw [←e,completedRay_green hd hc hAL _ ht.1] at hzG
      subst t;simpa [completedRay,extendLanding] using e.symm
    · change t=H at ht;subst t
      rw [←e,physicalStrip_green hd hc hH] at hzG
      exact (hH.ne' hzG).elim
    · rw [←e,completedRay_green hd hc hBL _ ht.1] at hzG
      subst t;simpa [completedRay,extendLanding] using e.symm
  · intro hz
    have e:z=b:=hz;subst z
    refine ⟨hb,?_⟩
    change b∈frontier Ω
    rw [hEq]
    change b∈frontier (_∩{z:ℂ|greenPotential d c z<H})
    rw [actual_truncated_sector_frontier_eq hd hc hH hAB hB1 hAL hBL,
      capJordan_eq_three_arcs hd c (q:=b) hH hAB]
    exact Or.inl (Or.inl ⟨0,⟨le_rfl,hH.le⟩,by simp [completedRay,extendLanding]⟩)

end GeneralMultibrot.ActualGateDistinctCenters

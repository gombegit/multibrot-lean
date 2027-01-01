/-
Private general-degree Multibrot. All true attached flower ideal arcs
are calibrated against EVERY actual old-ray pair sector in one common
normalized star disk. No presumed boundary correspondence or LC.
-/
module
public import GeneralMultibrot.ActualPhaseAStarIdealArcs
public import GeneralMultibrot.ActualStarIdealPairSides

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAStarDiskSetup
open GeneralMultibrot.ActualPhaseAStarIdealArcs GeneralMultibrot.ActualStarIdealPairSides
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualCutCellSetup GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualStarArmCapGerm GeneralMultibrot.ActualStarArmPaths GeneralMultibrot.ActualStarPairCrosscut
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualShiftedRayModel
open GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualStarDiskIdealArcs GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualCharacteristicGapWidth
noncomputable section
namespace GeneralMultibrot.ActualPhaseAStarIdealCalibration
set_option maxHeartbeats 2600000

/-- Each actual old pair gives distinct true cap marks and complementary
closed ideal arcs, calibrated against the physical sectors. -/
theorem actual_state_ideal_pair_calibration {d p q:ℕ} (hd:2≤d) (hq:2≤q) {c y:ℂ}
    (hc:c∈RepellingInfinite d) (hy:ExactPeriodicPoint d c y p) {H:ℝ} (hH:0<H) {X:Set ℂ}
    (Lold:LittleReturn d c p) (Lnew:LittleReturn d c (p*q))
    (O:ReturnGeom Lold) (G:ReturnGeom Lnew)
    (S:CellSystem hd c H Lold X)
    (N:CellSystem hd c H Lnew (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lnew⊆littleFill Lold)
    (B:∀i:Fin p,CutCell hd c X (cell d hd c X H (S.sample i)) (actualFlower Lnew i) H)
    (x:↥X) {ψ:ℂ→ℂ}
    (hψ:TauCeti.IsNormalizedRiemannMapOn ψ (connectedComponentIn (obstacle (Lnew:=Lnew) S B)ᶜ x.1) x.1)
    {a b:ℝ} (hab:a<b) (hb1:b<a+1)
    (ha:a∈landingAngles d hd c x.1) (hb:b∈landingAngles d hd c x.1) :
    let D:=connectedComponentIn (obstacle (Lnew:=Lnew) S B)ᶜ x.1
    ∃u v:ℂ,u≠v∧‖u‖=1∧‖v‖=1∧
      ∃ α:Path u v,∃β:Path v u,
        Injective α∧Injective β∧range α∪range β=sphere (0:ℂ) 1∧range α∩range β={u,v}∧
        closure (ψ '' (D∩inside hd c x.1 a b))∩sphere (0:ℂ) 1⊆range α∧
        closure (ψ '' (D∩outside hd c x.1 a b))∩sphere (0:ℂ) 1⊆range β := by
  let D:=connectedComponentIn (obstacle (Lnew:=Lnew) S B)ᶜ x.1
  obtain ⟨_,hMiss⟩:=actual_old_stars_miss_bodies hd hq hc hy hH Lold Lnew O G S N hSub B
  obtain ⟨hE,_,hDisk,_,_⟩:=actual_state_star_disks hd hq hc hy hH Lold Lnew O G S N hSub B
  have hDopen:IsOpen D:=hE.isOpen_compl.connectedComponentIn
  have hStar:=actual_old_star_below_disk S B hMiss x (hDisk x).1
  have hDG:D⊆{z|greenPotential d c z<H}:=by
    intro z hz
    by_contra h
    have hh: H≤greenPotential d c z:=le_of_not_gt h
    exact connectedComponentIn_subset _ _ hz (Or.inl (Or.inl hh))
  have hneq:phaseAngle a≠phaseAngle b:=phaseAngle_ne_of_strict_turn hab hb1
  have hcap:physicalStrip hd c (H,a)≠physicalStrip hd c (H,b):=by
    intro he
    obtain ⟨_,k,hk⟩:=(physicalStrip_fibers hd hc.1 hH hH).1 he
    exact hneq (phaseAngle_eq_iff.2 ⟨k,hk⟩).symm
  have hδ:0<dist (physicalStrip hd c (H,a)) (physicalStrip hd c (H,b))/3:=div_pos (dist_pos.2 hcap) (by norm_num)
  obtain ⟨ra,hra,Ga,hGa,hLa⟩:=actual_star_arm_cap_germ hd hq hc hy hH Lold Lnew O G S N hSub B x hψ ha hδ
  obtain ⟨rb,hrb,Gb,hGb,hLb⟩:=actual_star_arm_cap_germ hd hq hc hy hH Lold Lnew O G S N hSub B x hψ hb hδ
  have hne:=actual_distinct_cap_marks hc.1 hψ hH hneq Ga Gb hGa hGb
  have hu:‖Ga.F 0‖=1:=by simpa using Ga.circle _ Ga.atSide (by simp)
  have hv:‖Gb.F 0‖=1:=by simpa using Gb.circle _ Gb.atSide (by simp)
  obtain ⟨γ,hγ,hγB,hγR⟩:=actual_disk_old_pair_crosscut hd hc.1 hH ha hb hneq hDopen hψ hStar hDG hu hv hne hLa hLb
  obtain ⟨α,β,hα,hβ,hCov,hInter,hU,hW⟩:=actual_old_pair_ideal_sides hd hc.1 hH hab hb1 ha hb hDopen hψ hStar hu hv hne γ hγ hγB hγR
  exact ⟨_,_,hne,hu,hv,α,β,hα,hβ,hCov,hInter,hU,hW⟩

/-- A relatively open ideal side contained in one closed circle arc
cannot reach a shared endpoint. The opposite nontrivial simple arc
approaches each endpoint through points outside the first arc. -/
theorem open_circle_side_avoids_ends {u v:ℂ} (hu:‖u‖=1) (hv:‖v‖=1) (huv:u≠v)
    (α:Path u v) (β:Path v u) (hβ:Injective β)
    (hCov:range α∪range β=sphere (0:ℂ) 1) (hInter:range α∩range β={u,v})
    {J:Set ℂ} (hJ:J⊆range α)
    (hJopen:∀z∈J,∃W:Set ℂ,IsOpen W∧z∈W∧W∩{w:ℂ|‖w‖=1}⊆J) :
    Disjoint J ({u,v}:Set ℂ) := by
  have hβNorm(t:unitInterval):‖β t‖=1:=mem_sphere_zero_iff_norm.1 (hCov ▸ (show β t∈range α∪range β from Or.inr (mem_range_self t)))
  have hInterior(t:unitInterval)(ht:t∈Ioo (0:unitInterval) 1):β t∉range α:=by
    intro he
    have he':β t∈({u,v}:Set ℂ):=hInter ▸ (show β t∈range α∩range β from ⟨he,mem_range_self t⟩)
    rcases he' with he'|he'
    · exact ht.2.ne (hβ (he'.trans β.target.symm))
    · exact ht.1.ne' (hβ ((mem_singleton_iff.1 he').trans β.source.symm))
  have h01:(0:unitInterval)≠1:=by intro he;have h:=congrArg Subtype.val he;norm_num at h
  have hzero: (0:unitInterval)∈closure (Ioo (0:unitInterval) 1):=by
    rw [closure_Ioo h01]
    simp
  have hone: (1:unitInterval)∈closure (Ioo (0:unitInterval) 1):=by
    rw [closure_Ioo h01]
    simp
  refine disjoint_left.2 ?_
  intro z hz hEnd
  obtain ⟨W,hWo,hzW,hW⟩:=hJopen z hz
  have he:∃t:unitInterval,t∈Ioo (0:unitInterval) 1∧β t∈W:=by
    rcases hEnd with he|he
    · have ht:β 1∈W:=β.target.symm ▸ (he ▸ hzW)
      obtain ⟨t,hw,hi⟩:=mem_closure_iff_nhds.1 hone _ (β.continuous.continuousAt.tendsto (hWo.mem_nhds ht))
      exact ⟨t,hi,hw⟩
    · have hzv:z=v:=he
      have ht:β 0∈W:=β.source.symm ▸ (hzv ▸ hzW)
      obtain ⟨t,hw,hi⟩:=mem_closure_iff_nhds.1 hzero _ (β.continuous.continuousAt.tendsto (hWo.mem_nhds ht))
      exact ⟨t,hi,hw⟩
  obtain ⟨t,ht,hw⟩:=he
  exact hInterior t ht (hJ (hW ⟨hw,hβNorm t⟩))

/-- A true lower ideal flower arc follows the physical side label
for the entire arc. -/
theorem actual_ideal_arc_in_calibrated_side {h l r:ℝ} {P ψ J:ℂ→ℂ} {D U F:Set ℂ}
    (hh:0<h) (hV:P '' cutSector h l r⊆D∩U)
    (hF:closure (ψ '' (D∩U))∩sphere (0:ℂ) 1⊆F)
    {j:ℝ→ℂ} (hLim:∀t∈Ioo l r,‖j t‖=1∧Tendsto (ψ∘P)
      (𝓝[cutSector h l r] ((t:ℂ)*Complex.I)) (𝓝 (j t))) :
    j '' Ioo l r⊆F := by
  rintro z ⟨t,ht,rfl⟩
  haveI:NeBot (𝓝[cutSector h l r] ((t:ℂ)*Complex.I)):=mem_closure_iff_nhdsWithin_neBot.1 (sector_side_mem_closure hh ht)
  have hCls:j t∈closure (ψ '' (D∩U)):=mem_closure_of_tendsto (hLim t ht).2
    (Filter.mem_of_superset self_mem_nhdsWithin (fun w hw=>⟨P w,hV ⟨w,hw,rfl⟩,rfl⟩))
  exact hF ⟨hCls,mem_sphere_zero_iff_norm.2 (hLim t ht).1⟩

end GeneralMultibrot.ActualPhaseAStarIdealCalibration

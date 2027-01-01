/-
Private general-degree Multibrot. The actual recursive CellSystem
contains exact partial-return raw sources. Their target is the unique
old characteristic value cell; each source nestedness and target
complete old angular interval are proved from actual star invariance,
physical sample membership, and the already verified state geometry.
-/
module
public import GeneralMultibrot.ActualPhaseAStateBase
public import GeneralMultibrot.ActualALGatePersistence
public import GeneralMultibrot.ActualPeriodicLiftCrossingCount

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAOrbitCellIncidence GeneralMultibrot.ActualPeriodicLiftCrossingCount
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualGlobalGateCount GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualOldCriticalGate GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
noncomputable section
namespace GeneralMultibrot.ActualPhaseAPartialSource
set_option maxHeartbeats 2000000

theorem actual_state_marked_partial_source {d p:ℕ} (hd:2≤d) {c:ℂ}
    (hc:c∈RepellingInfinite d) {H:ℝ} (hH:0<H) {X:Set ℂ}
    (L:LittleReturn d c p) (O:ReturnGeom L) (S:CellSystem hd c H L X) :
    NextGap (oldAngles hd c X) S.A S.B∧
      ∀i:Fin p,S.W i⊆cell d hd c X H (S.sample i) := by
  let f:=criticalIter d c
  have hp:0<p:=by have h:=S.smaller;omega
  let i0:Fin p:=⟨0,hp⟩
  let K:=fun i:Fin p=>f^[i.val+1] '' littleFill L
  let a:=fun i:Fin p=>f^[i.val+1] 0
  have hY:S.y∈X:=by
    have e:(S.marks i0).x (S.reserved i0)∈range (S.marks i0).x:=mem_range_self _
    rw [S.fullFiber i0,S.reserve i0] at e
    have hYk:S.y∈K i0:=e.1
    have e':S.y∈X∩K i0:=by rw [S.contact i0];exact rfl
    exact e'.1
  have hA0:S.A∈oldAngles hd c X:=mem_iUnion₂.2 ⟨S.y,hY,norm_phaseAngle _,S.gap.1⟩
  have hB0:S.B∈oldAngles hd c X:=mem_iUnion₂.2 ⟨S.y,hY,norm_phaseAngle _,S.gap.2.1⟩
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,S.A)) (𝓝[>] 0) (𝓝 S.y):=by simp only [physicalStrip_eq_angle_ray];exact S.gap.1
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,S.B)) (𝓝[>] 0) (𝓝 S.y):=by simp only [physicalStrip_eq_angle_ray];exact S.gap.2.1
  obtain ⟨_,_,_,_,hEU,_⟩:=dynamical_ray_pair_two_components hd hc.1 S.gap.2.2.1 S.gapWidth hAL hBL
  have hTarget:NextGap (oldAngles hd c X) S.A S.B:=by
    refine ⟨hA0,hB0,S.gap.2.2.1,S.gapWidth.le,?_⟩
    intro θ hθ hIn
    have hInS:physicalStrip hd c (1,θ)∈inside hd c S.y S.A S.B:=hEU ⟨(1,θ),⟨one_pos,hIn⟩,rfl⟩
    exact disjoint_left.1 S.exclude ((actual_old_cut_phase_iff hd hc.1 one_pos).2 hθ) hInS
  have hRep(x:ℂ)(hx:x∈X):∃n,ExactPeriodicPoint d c x n∧1<‖cycleMultiplier d c x n‖:=by
    obtain ⟨n,hn,hp'⟩:=S.oldPeriods x hx
    exact ⟨n,hp',hc.2.1 _ _ hp'.periodic⟩
  have hKglob(i:Fin p):K i⊆filledJuliaSet d c:=by
    rintro _ ⟨z,hz,rfl⟩
    have hzK:=littleCycle_subset_filled hp L (mem_littleCycle.2 ⟨0,hp,z,hz,rfl⟩)
    have hInv:MapsTo f (filledJuliaSet d c) (filledJuliaSet d c):=fun z hz=>by rwa [←preimage_filledJuliaSet hd c] at hz
    exact (hInv.iterate _) hzK
  have haK(i:Fin p):a i∈K i:=mem_image_of_mem _ O.zero
  have haX(i:Fin p):a i∉X:=by
    intro hx
    obtain ⟨n,hn,hp'⟩:=S.oldPeriods _ hx
    have hNo:=critical_orbit_cannot_meet_preperiodic hc (m:=0) hp'.1
      (by simpa only [orbitPoint,iterate_zero,id_eq] using hp'.periodic.2)
    exact hNo (i.val+1) rfl
  have hHost:=actual_new_mark_only_in_own_host hd hc.1 hH S.oldFinite hRep S.sampleFree hKglob S.capture S.disjoint S.cover haK haX
  refine ⟨hTarget,?_⟩
  intro i
  let m:=S.m i
  let W:=S.W i
  let Ω:=cell d hd c X H (S.sample i)
  have hW:W=connectedComponentIn ((f^[m]) ⁻¹' sectorBelow hd c S.A S.B H S.y) (a i):=by
    change S.W i=connectedComponentIn ((f^[S.m i]) ⁻¹' sectorBelow hd c S.A S.B H S.y) (a i)
    rw [S.WExact i,S.mExact i];rfl
  have hWne:W.Nonempty:=Set.Nonempty.of_closure ((show (K i).Nonempty from ⟨a i,haK i⟩).mono (S.marks i).filled_capture)
  have hWa:a i∈W:=by
    have hs:a i∈((f^[m]) ⁻¹' sectorBelow hd c S.A S.B H S.y):=by
      rw [hW] at hWne;exact connectedComponentIn_nonempty_iff.1 hWne
    rw [hW];exact mem_connectedComponentIn hs
  have hWp:IsPreconnected W:=by rw [hW];exact isPreconnected_connectedComponentIn
  have hMap:MapsTo (f^[m]) W (sectorBelow hd c S.A S.B H S.y):=by rw [hW];exact connectedComponentIn_subset _ _
  have hWsub:W⊆(truncatedCuts d hd c X H)ᶜ:=by
    intro z hz he
    rcases he with he|he
    · exact disjoint_left.1 S.exclude ((old_cut_forward hd hc.1 S.oldMap).iterate m he) (hMap hz).1
    · have hCap:=hz
      change z∈S.W i at hCap
      rw [(S.marks i).exact_source] at hCap
      have hlt:greenPotential d c z<H/(d:ℝ)^m:=hCap.1
      have hD:1≤(d:ℝ)^m:=one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))
      have hle:H/(d:ℝ)^m≤H:=div_le_self hH.le hD
      change H≤greenPotential d c z at he
      exact (not_le_of_gt (hlt.trans_le hle)) he
  have hEq:Ω=connectedComponentIn (truncatedCuts d hd c X H)ᶜ (a i):=connectedComponentIn_eq (hHost.1 i)
  change W⊆Ω
  rw [hEq];exact hWp.subset_connectedComponentIn hWa hWsub

end GeneralMultibrot.ActualPhaseAPartialSource

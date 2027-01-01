/- Literal old-cut geometry in the shared finite actual phase
envelope. The true comparison maps the WHOLE old ray graph and
each ACTUAL open old cell by its corresponding marked orbit
point. A Riemann disk for each target cell comes from its
actual connected full bounded topology. No compact little
Julia set is assumed to move under this comparison. -/
module
public import GeneralMultibrot.ActualB13PhysicalRayGraphImage
public import GeneralMultibrot.ActualB13PairedTowerPhaseEnvelope
public import GeneralMultibrot.ActualReturnDiskNormalForm
@[expose] public section
noncomputable section
open Set Filter Topology Function Metric Complex
open GeneralMultibrot GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualPreimageFullness GeneralMultibrot.ActualFiniteCutRationalLamination
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDividingPeriodicPhases GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualAKLSMarkedRayLift
open GeneralMultibrot.ActualMultiNonreturnValueBranches GeneralMultibrot.ActualPrimitiveNestCutAvoidance
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3800000

theorem actual_old_cut_transport_from_phase_union {d:ℕ}(hd:2≤d){a b:ℂ}{X Y:Set ℂ}
    (F:ℂ≃ₜℂ)(hPhase:oldPhaseUnion hd a X=oldPhaseUnion hd b Y)
    (hRay:exactRayMark d hd a b (oldPhaseUnion hd a X) F):
    F '' oldCuts d hd a X=oldCuts d hd b Y:=by
  have hPhases(u:ℂ):
      (∃x∈X,u∈phases d hd a x)↔(∃y∈Y,u∈phases d hd b y):=by
    constructor
    · rintro ⟨x,hx,hu⟩
      have h : u∈oldPhaseUnion hd a X:=mem_iUnion₂.2 ⟨x,hx,hu⟩
      rw [hPhase] at h
      obtain ⟨y,hy,huy⟩:=mem_iUnion₂.1 h
      exact ⟨y,hy,huy⟩
    · rintro ⟨y,hy,hu⟩
      have h : u∈oldPhaseUnion hd b Y:=mem_iUnion₂.2 ⟨y,hy,hu⟩
      rw [←hPhase] at h
      obtain ⟨x,hx,hux⟩:=mem_iUnion₂.1 h
      exact ⟨x,hx,hux⟩
  exact actual_full_physical_cut_image hd F hPhases
    (fun u hu t ht=>hRay u (by obtain ⟨x,hx,hux⟩:=hu;exact mem_iUnion₂.2 ⟨x,hx,hux⟩) t ht)

/-- Every literal old finite marked cell has its own actual
Riemann chart, normalized at its single critical orbit mark. -/
theorem actual_tower_terminal_cell_disk {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{W:ℝ}
    (T:Tower hd c b W)(hc:c∈RepellingInfinite d)(n:ℕ)(i:Fin (T.p n)):
    Nonempty (DiskCoordinates (towerTerminalCell T n i) (criticalOrbit d c (i.val+1))):=by
  have hMark:=actual_tower_terminal_flower_in_cell T hc n i (actual_tower_prefix_point_mem_own_flower T n i)
  have hRep:∀x∈marks d c T.p₀ T.q T.y T.X₀ n,∃k,ExactPeriodicPoint d c x k∧1<‖cycleMultiplier d c x k‖:=by
    intro x hx
    obtain ⟨k,_,hp⟩:=(T.cell n).oldPeriods x hx
    exact ⟨k,hp,hc.2.1 _ _ hp.periodic⟩
  obtain ⟨ho,hc',hb,hFull⟩:=cell_properties hd hc.1 (T.cell n).oldFinite hRep (show (0:ℝ)<1 by norm_num)
    ((T.cell n).sampleFree i)
  exact actual_disk_coordinates ho (GeneralMultibrot.ActualLittleFillProperties.actual_full_target_simplyConnected ho hc'.2 hb hFull ⟨_,hMark⟩) hb hMark

/-- Actual finite QC comparison on two physical towers of the
same depth, not merely an independent pseudo-homeomorphism
for each return. It simultaneously marks all selected real
ray phases, the finite critical orbit prefix, and EVERY old
cell needed by the E terminal connector. -/
theorem actual_tower_finite_physical_graph_cmp {d:ℕ}{hd:2≤d}{a b:ℂ}{bound:ℕ}{W W':ℝ}
    (T:Tower hd a bound W)(T':Tower hd b bound W')
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    (ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (n j:ℕ){R:ℝ}(hR:0<R)(hR1:R≤1)(hp:T.p n=T'.p n)
    (hOld:oldPhaseUnion hd a (marks d a T.p₀ T.q T.y T.X₀ n)=
      oldPhaseUnion hd b (marks d b T'.p₀ T'.q T'.y T'.X₀ n)):
    ∃F:ℂ≃ₜℂ,∃β:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic F β∧
      (∀u:ℂ,‖u‖=1→∀t≥R,F (rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
        rayPt (fun p=>globalChi d hd p.1 p.2) b u t)∧
      exactRayMark d hd a b (pulledPhases d j (dividingPhases d hd a (T.p n))) F∧
      (∀k∈Icc (1:ℕ) (T.p n),F (criticalOrbit d a k)=criticalOrbit d b k)∧
      F '' truncatedCuts d hd a (marks d a T.p₀ T.q T.y T.X₀ n) 1=
        truncatedCuts d hd b (marks d b T'.p₀ T'.q T'.y T'.X₀ n) 1∧
      ∀i:Fin (T.p n),F '' towerTerminalCell T n i=towerTerminalCell T' n (Fin.cast hp i):=by
  let X:=marks d a T.p₀ T.q T.y T.X₀ n
  let Y:=marks d b T'.p₀ T'.q T'.y T'.X₀ n
  let Q:=T.p n
  let A:=dividingPhases d hd a Q
  have hF:MapsTo (fun u:ℂ=>u^d) A A:=dividing_forward hd (T.p_pos n) ha
  have hDis:=actual_tower_fine_pieces_pairwise_disjoint T ha n j hR hR1
  obtain ⟨F,β,hQC,hHigh,hRay,hMk,_,_⟩:=
    actual_finite_multistar_QC_comparison_of_separate_pieces hd (T.p_pos n) E hE ha hb hCut hR j hDis
  have hOldSub:oldPhaseUnion hd a X⊆A:=by
    intro u hu
    obtain ⟨x,hx,hu⟩:=mem_iUnion₂.1 hu
    exact actual_tower_old_phase_envelope T n x hx hu
  have hPull:A⊆pulledPhases d j A:=by
    intro u hu
    exact pulledPhases_mono_depth d hF (Nat.zero_le j) (show u∈pulledPhases d 0 A from
      ⟨hu.1.1,by simpa using hu⟩)
  have hCutImg:F '' oldCuts d hd a X=oldCuts d hd b Y:=
    actual_old_cut_transport_from_phase_union hd F hOld (fun u hu t ht=>hRay u (hPull (hOldSub hu)) t ht)
  have hOut:F '' outer d a 1=outer d b 1:=actual_high_region_image_from_true_rays hd ha.1 hb.1 F hR hR1 hHigh
  have hAll:F '' truncatedCuts d hd a X 1=truncatedCuts d hd b Y 1:=by
    rw[truncatedCuts,truncatedCuts,image_union,hCutImg,hOut]
  have hComple:F '' (truncatedCuts d hd a X 1)ᶜ=(truncatedCuts d hd b Y 1)ᶜ:=by
    rw[F.image_compl,hAll]
  refine ⟨F,β,hQC,hHigh,hRay,?_,hAll,?_⟩
  · intro k hk
    let i:Fin Q:=⟨k-1,by dsimp[Q];have h:=hk.2;have := T.p_pos n;omega⟩
    have hEq:i.val+1=k:=by dsimp[i];have h:=hk.1;omega
    simpa only[hEq] using hMk i
  · intro i
    let i':Fin (T'.p n):=Fin.cast hp i
    let x:=criticalOrbit d a (i.val+1)
    let y:=criticalOrbit d b (i'.val+1)
    have hx:x∈towerTerminalCell T n i:=actual_tower_terminal_flower_in_cell T ha n i (actual_tower_prefix_point_mem_own_flower T n i)
    have hy:y∈towerTerminalCell T' n i':=actual_tower_terminal_flower_in_cell T' hb n i' (actual_tower_prefix_point_mem_own_flower T' n i')
    have hx':x∈(truncatedCuts d hd a X 1)ᶜ:=connectedComponentIn_subset _ _ hx
    have hxy:F x=y:=hMk i
    rw[show towerTerminalCell T n i=connectedComponentIn (truncatedCuts d hd a X 1)ᶜ x from connectedComponentIn_eq hx,
      show towerTerminalCell T' n i'=connectedComponentIn (truncatedCuts d hd b Y 1)ᶜ y from connectedComponentIn_eq hy,
      F.image_connectedComponentIn hx',hComple,hxy]

end GeneralMultibrot.ActualNormalizedFilledEnd

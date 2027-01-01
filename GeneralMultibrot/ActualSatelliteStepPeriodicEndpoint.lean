/- Genuine satellite survivor step: a fixed absolute-return ray
limit in the old fill belongs to the child using the actual
characteristic sector.  The finite old divider portrait is removed
only for distinct candidate endpoints. -/
module
public import GeneralMultibrot.ActualPrimitiveClosedAngleFiniteVertices
public import GeneralMultibrot.ActualPrimitiveStepPeriodicEndpoint
public import GeneralMultibrot.ActualPairedSatelliteLift
public import GeneralMultibrot.ActualCompactPairSide
public import GeneralMultibrot.ActualRelativeSlitGraph

public import GeneralMultibrot.ActualRayReturnOrder
public import GeneralMultibrot.ActualOrbitPortraitUnlink
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualCompactPairSide
open GeneralMultibrot.ActualCompactRayGraphPairCriterion GeneralMultibrot.ActualRelativeSlitGraph
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPuzzleDomainMapping
open GeneralMultibrot.ActualPrimitiveClosedAngleFiniteVertices
open GeneralMultibrot.ActualPrimitiveStepPeriodicEndpoint
open GeneralMultibrot.ActualRationalFibers GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualFiniteLandingPortrait GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
open GeneralMultibrot.ActualOrbitPortraitUnlink (physicalStrip_eq_angle_ray)
namespace GeneralMultibrot.ActualSatelliteStepPeriodicEndpoint
set_option maxHeartbeats 2500000

theorem actual_satellite_step_periodic_angle_landing {d n q p:ℕ}(hd:2≤d)(hn:0<n)(hq:2≤q)(hp:0<p)
    {c x w u:ℂ}(hc:c∈RepellingInfinite d)
    (T:TrackedReturn d hd c n)(N:TrackedReturn d hd c (n*q))
    (hNest:littleFill N.L⊆littleFill T.L)(hx:x∈littleFill N.L)
    (hxP:ExactPeriodicPoint d c x n)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hA:A∈landingAngles d hd c x)(hB:B∈landingAngles d hd c x)
    (hAP:(phaseAngle A)^(d^(n*q))=phaseAngle A)
    (hClosed:((criticalIter d c)^[n] '' littleFill N.L)⊆closure (gapSector hd c x A B))
    (hSurv:∀z∈littleFill T.L,(∀j:ℕ,orbitPoint d c z (n+n*q*j)≠x)→
      (z∈littleFill N.L↔∀j:ℕ,orbitPoint d c z (n+n*q*j)∈gapSector hd c x A B))
    (hwOld:w∈littleFill T.L)(hwFix:((criticalIter d c)^[p]) w=w)
    {E:Set ℂ}(hE:∀v∈E,‖v‖=1)
    (hEK:∀v∈E,∃z∈littleFill N.L,Tendsto
      (rayPt (fun p=>globalChi d hd p.1 p.2) c v) (𝓝[>]0) (𝓝 z))
    (hu:u∈closure E)(hLand:Tendsto
      (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 w)):w∈littleFill N.L:=by
  let f:=criticalIter d c
  let F:=f^[n]
  let K:=littleFill N.L
  let K1:=F '' K
  let G:=gapSector hd c x A B
  have hxF:F x=x:=hxP.periodic.2
  have hKG:littleFill T.L⊆filledJuliaSet d c:=tracked_fill_subset_global hn T
  have hK1Old:K1⊆littleFill T.L:=by
    rintro _ ⟨z,hz,rfl⟩
    exact littleFill_return_invariant T.L (hNest hz)
  have hwP(j:ℕ):(f^[p])^[j] w=w:=by
    induction j with
    | zero=>rfl
    | succ j ih=>rw [iterate_succ_apply',ih,hwFix]
  have hwFP:F^[p] w=w:=by
    dsimp [F];rw [←iterate_mul,Nat.mul_comm,iterate_mul];exact hwP n
  by_cases he:w=x
  · exact he.symm ▸ hx
  have hAvoid(j:ℕ):orbitPoint d c w (n+n*q*j)≠x:=by
    intro h
    have hEq:n+n*q*j=n*(1+q*j):=by ring
    rw [orbitPoint,hEq,iterate_mul] at h
    exact he (actual_periodic_eventually_fixed_is_fixed_point F hp hwFP hxF h)
  by_contra hw
  have hBad:¬∀j:ℕ,orbitPoint d c w (n+n*q*j)∈G:=fun h=>hw ((hSurv w hwOld hAvoid).2 h)
  push_neg at hBad
  obtain ⟨j,hBad⟩:=hBad
  let l:=n+n*q*j
  let b:=f^[l] w
  have hbx:b≠x:=hAvoid j
  have hbOld:b∈littleFill T.L:=by
    dsimp [b,l]
    rw [show n+n*q*j=n*(1+q*j) by ring,iterate_mul]
    exact (show MapsTo F (littleFill T.L) (littleFill T.L)
      from fun _ hz=>littleFill_return_invariant T.L hz).iterate _ hwOld
  apply hBad
  change b∈G
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>]0) (𝓝 x):=by
    simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>]0) (𝓝 x):=by
    simp only [physicalStrip_eq_angle_ray];exact hB
  have hLine:=actual_closed_pair_line hd hc.1 hAL hBL
  have hIn(z:ℂ)(hz:z∈K1)(hNe:z≠x):z∈G:=by
    rcases CutTopology.closure_comp hLine.1 _ (hClosed hz) with h|h
    · exact h
    · exact False.elim (hNe (mem_singleton_iff.mp (hLine.2.le ⟨hKG (hK1Old hz),h⟩)))
  let a₀:=F 0
  have haK:a₀∈K1:=mem_image_of_mem _ N.h0
  have haNe:a₀≠x:=by
    intro he
    have h1:criticalOrbit d c n=x:=he
    have h2:criticalOrbit d c (n+n)=x:=by
      rw [criticalOrbit,iterate_add_apply,show f^[n] 0=x from he]
      exact hxF
    have hEq:n=n+n:=hc.2.2 (by rw [h1,h2])
    omega
  have haIn:=hIn a₀ haK haNe
  let U:Bool→ℂ:=fun t=>if t then phaseAngle A else phaseAngle B
  have hUN(t:Bool):‖U t‖=1:=by cases t <;> simp [U,norm_phaseAngle]
  have hUL(t:Bool):Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (U t))
      (𝓝[>]0) (𝓝 x):=by
    cases t
    · exact hB
    · exact hA
  -- use the two literal phases and the sector-containing connected component
  let P:=connectedComponentIn (puzzleRegion hd c (range U) 1) a₀
  have hGraph:finiteCompactGraph hd c U (fun _=>x)=
      pairCompact hd c (phaseAngle A) (phaseAngle B) x:=by
    ext z
    constructor
    · rintro (hz|hz)
      · exact Or.inl hz
      · obtain ⟨t,ht⟩:=mem_iUnion.1 hz
        cases t
        · exact Or.inr (Or.inr (by simpa [U] using ht))
        · exact Or.inr (Or.inl (by simpa [U] using ht))
    · rintro (hz|hz|hz)
      · exact Or.inl hz
      · exact Or.inr (mem_iUnion.2 ⟨true,by simpa [U] using hz⟩)
      · exact Or.inr (mem_iUnion.2 ⟨false,by simpa [U] using hz⟩)
  have hEq:connectedComponentIn
      (pairCompact hd c (phaseAngle A) (phaseAngle B) x)ᶜ a₀=P:=by
    rw [←hGraph]
    exact actual_compact_graph_component_eq_slit hd hc.1 U (fun _=>x) hUN hUL
      (hKG (hK1Old haK)) (fun _=>haNe)
  have hMem(z:ℂ)(hz:z∈K1)(hNe:z≠x):z∈P:=by
    rw [←hEq]
    exact (actual_compact_pair_same_side_iff hd hc.1 hAB hB1 hA hB
      (hKG (hK1Old haK)) (hKG (hK1Old hz)) haNe hNe).2
        (iff_of_true haIn (hIn z hz hNe))
  let D:=actualLandedPhases d hd c x
  have hD:D.Finite:=by
    have hr:0<n*q:=Nat.mul_pos hn (by omega)
    refine (eventualPhaseSet_finite hd hr (m:=0)).subset ?_
    intro v hv
    have hMu:=norm_ne_zero_iff.1 ((zero_lt_one.trans (hc.2.1 x n hxP.periodic)).ne')
    refine ⟨hv.1,?_⟩
    simpa using periodic_anchor_forces_every_landing_phase hd hc.1 hxP hMu
      hr (norm_phaseAngle A) hv.1 hA hv.2 hAP
  let E1: Set ℂ:=(fun v:ℂ=>v^(d^l)) '' E
  have hE1:∀v∈E1,‖v‖=1:=by
    rintro _ ⟨z,hz,rfl⟩;simp [norm_pow,hE z hz]
  have hE1K:∀v∈E1,∃z∈K1,Tendsto
        (rayPt (fun p=>globalChi d hd p.1 p.2) c v) (𝓝[>]0) (𝓝 z):=by
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨z,hz,hzL⟩:=hEK v hv
    refine ⟨f^[l] z,?_,image_ray_lands hd (globalChart d hd) hc.1 (hE v hv) l hzL⟩
    dsimp [l];rw [iterate_add_apply,iterate_mul]
    exact mem_image_of_mem F ((show MapsTo (f^[n*q]) K K
      from fun _ h=>littleFill_return_invariant N.L h).iterate j hz)
  have hu0:‖u‖=1:=closure_minimal (show E⊆{v:ℂ|‖v‖=1} from hE)
    (isClosed_eq continuous_norm continuous_const) hu
  have huc:u^(d^l)∈closure E1:=
    image_closure_subset_closure_image (continuous_id.pow _) (mem_image_of_mem _ hu)
  have hbL:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (u^(d^l)))
      (𝓝[>]0) (𝓝 b):=image_ray_lands hd (globalChart d hd) hc.1 hu0 l hLand
  have hxK1:x∈K1:=hxF ▸ mem_image_of_mem F hx
  have hUnit:∀v∈range U,‖v‖=1:=by rintro _ ⟨t,rfl⟩;exact hUN t
  have hL:∀v∈range U,∃z:ℂ,Tendsto
      (rayPt (fun p=>globalChi d hd p.1 p.2) c v) (𝓝[>]0) (𝓝 z):=by
    rintro _ ⟨t,rfl⟩;exact ⟨_,hUL t⟩
  -- b may itself belong to K1; then its sector membership is immediate.
  by_cases hbK:b∈K1
  · exact hIn b hbK hbx
  have hClose:=actual_closed_angles_finite_vertices_puzzle_closure (x:=a₀) (A:=range U) hd hc.1
    hE1 hE1K hD (fun v hv z hz hzL hNot=>by
      have he:z=x:=by by_contra hh;exact hNot (hMem z hz hh)
      exact ⟨hE1 v hv,he ▸ hzL⟩)
    (fun v hv=>⟨x,hxK1,hv.2⟩) (finite_range U) hUnit hL hbK huc hbL
  have hbPRegion:b∈puzzleRegion hd c (range U) 1:=by
    refine ⟨?_,?_⟩
    · change greenPotential d c b<1
      rw [greenPotential_zero_of_mem_filled hd (hKG hbOld)];norm_num
    · rintro ⟨v,⟨t,rfl⟩,⟨r,hr,he⟩|hl⟩
      · exact ray_not_mem_filledJulia hd (globalChart d hd) hc.1 (hUN t) hr
          (he.symm ▸ hKG hbOld)
      · exact hbx (tendsto_nhds_unique hl (hUL t))
  have hOpen:=(actual_puzzle_region_open_bounded hd hc.1 (finite_range U) hUnit hL 1).1
  have hbP:b∈P:=by
    by_contra hh
    exact (TauCeti.frontier_connectedComponentIn_subset_compl hOpen a₀
      ⟨hClose,by rw [hOpen.connectedComponentIn.interior_eq];exact hh⟩) hbPRegion
  exact ((actual_compact_pair_same_side_iff hd hc.1 hAB hB1 hA hB
    (hKG (hK1Old haK)) (hKG hbOld) haNe hbx).1 (hEq.ge hbP)).1 haIn

end GeneralMultibrot.ActualSatelliteStepPeriodicEndpoint

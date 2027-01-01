/- Exact physical critical-value sector of a satellite center.
The consecutive characteristic gap contains precisely the critical-value
phase center, and its vertex is that phase's actual unique shared
contact. The proof uses actual regulated cutpoint separation and
the genuine one-component-per-gap result, not a degree-two arm diagram. -/
module
public import GeneralMultibrot.UnboundedCenterSectorIncidenceCore
public import GeneralMultibrot.CenterSharedContactCut
public import GeneralMultibrot.UnboundedCenterCapBoundary
public import GeneralMultibrot.UnboundedActualRotatedBasedReturn
public import GeneralMultibrot.ActualRawBoundaryPairs
public import GeneralMultibrot.ActualRawStripExactSides

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedCenterSectorIncidenceCore
open GeneralMultibrot.UnboundedCenterCapBoundary
open GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedActualRotatedBasedReturn
open GeneralMultibrot.CenterSharedContactCut GeneralMultibrot.CenterContactDynamics
open GeneralMultibrot.CenterContactClassification GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterPhaseJordan GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.CenterInternalFixedMarks
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualMarkedPreimageIsolation GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualOldGateArc
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualSectorJordanApproach
open GeneralMultibrot.ActualRawStripExactSides GeneralMultibrot.ActualCompletedBoundaryLifts
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.UnboundedSatelliteCapIncidence
set_option maxHeartbeats 3000000

/-- The actual consecutive-ray sector at the marked satellite contact
contains only the true critical-value phase center. Every other phase
center would either bring its old vertex into the sector, or be
separated from the critical-value center by the very shared vertex. -/
theorem actual_satellite_sector_incidence {d p:ℕ} (hd:2≤d) {c q₀ q:ℂ} (hc:IsCenter d c p)
    (hp:1<p) {r:ℕ} (hr:r<p) (hqr:q=orbitPoint d c q₀ r)
    (hQ:∀ i,phaseContacts d c p i={orbitPoint d c q₀ i})
    {A B:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hA:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>]0) (𝓝 q))
    (hB:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>]0) (𝓝 q))
    (hNo:∀ θ∈Ioo A B,θ∉landingAngles d hd c q)
    (hcU:c∈connectedComponentIn (actualClosedRay hd c A q∪actualClosedRay hd c B q)ᶜ
      (physicalStrip hd c (1,(A+B)/2)))
    (hOut:∀ i,orbitPoint d c q₀ i∉connectedComponentIn
      (actualClosedRay hd c A q∪actualClosedRay hd c B q)ᶜ (physicalStrip hd c (1,(A+B)/2))) :
    let U₀:=connectedComponentIn (actualClosedRay hd c A q∪actualClosedRay hd c B q)ᶜ
      (physicalStrip hd c (1,(A+B)/2))
    q=orbitPoint d c q₀ 1 ∧ phaseFatou d c 1⊆U₀ ∧
      (∀ z∈centerMarks d c,z∈U₀→z=c) ∧
      ∀ i<p,i≠1→ orbitPoint d c 0 i∉U₀:=by
  dsimp only
  let K:=filledJuliaSet d c
  let L:=actualClosedRay hd c A q∪actualClosedRay hd c B q
  let U₀:=connectedComponentIn Lᶜ (physicalStrip hd c (1,(A+B)/2))
  have hLine:=actual_closed_pair_line hd hc.mem_multibrotSet hA hB
  have hrContact:q∈phaseContacts d c p r:=by rw [hQ r,←hqr];exact mem_singleton _
  have hqJ:=actual_phase_contact_frontier hd hc hrContact
  have hqK:q∈K:=by
    have h:=hqJ.1;rwa [(isClosed_filledJuliaSet hd c).closure_eq] at h
  have hqN:q∉interior K:=hqJ.2
  have hQi:∀ i,orbitPoint d c q₀ i∈closure (phaseFatou d c i):=fun i=>
    (show orbitPoint d c q₀ i∈phaseContacts d c p i by rw [hQ i];exact mem_singleton _).1
  have hzInt:∀ i,orbitPoint d c 0 i∈interior K:=fun i=>zInt hd hc i
  have hZ:orbitPoint d c 0 1=c:=by change criticalIter d c 0=c;exact criticalIter_zero (by omega) c
  have hPhaseK:∀ i,closure (phaseFatou d c i)⊆K:=fun i=>
    closure_minimal (connectedComponentIn_subset _ _ |>.trans interior_subset) (isClosed_filledJuliaSet hd c)
  have hPhaseCon:∀ i,IsPreconnected (closure (phaseFatou d c i)):=fun i=>
    isPreconnected_connectedComponentIn.closure
  have hPhaseBase:∀ i,orbitPoint d c 0 i∈phaseFatou d c i:=fun i=>mem_connectedComponentIn (hzInt i)
  have hContactOf:∀ i<p,orbitPoint d c 0 i∈U₀→ orbitPoint d c q₀ i=q:=by
    intro i hi hzi
    by_contra hne
    have hiR:i≠r:=fun he=>hne (he ▸ hqr.symm)
    have hNot:q∉closure (phaseFatou d c i):=by
      intro hqi
      have hDiff:phaseFatou d c r≠phaseFatou d c i:=center_actual_phase_distinct hd hc hr hi hiR.symm
      have hC:q∈phaseContacts d c p i:=⟨hqi,r,hr,hDiff,hrContact.1⟩
      rw [hQ i] at hC
      exact hne hC.symm
    have hSub:closure (phaseFatou d c i)⊆Lᶜ:=by
      intro z hz hzL
      have hqz:z∈({q}:Set ℂ):=hLine.2 ▸ (⟨hPhaseK i hz,hzL⟩:z∈K∩L)
      exact hNot (hqz ▸ hz)
    have hU:= (hPhaseCon i).subset_connectedComponentIn (subset_closure (hPhaseBase i)) hSub
    rw [←connectedComponentIn_eq hzi] at hU
    exact hOut i (hU (hQi i))
  have hz1:orbitPoint d c 0 1∈U₀:=hZ.symm ▸ hcU
  have hq1:orbitPoint d c q₀ 1=q:=hContactOf 1 hp hz1
  have hBU:phaseFatou d c 1⊆U₀:=by
    have hSub:phaseFatou d c 1⊆Lᶜ:=by
      intro z hz hzL
      have hzI:z∈interior K:=connectedComponentIn_subset _ _ hz
      have hzq:z∈({q}:Set ℂ):=hLine.2 ▸ (⟨interior_subset hzI,hzL⟩:z∈K∩L)
      exact hqN (hzq ▸ hzI)
    have hSub':phaseFatou d c 1⊆connectedComponentIn Lᶜ (orbitPoint d c 0 1):=
      isPreconnected_connectedComponentIn.subset_connectedComponentIn (hPhaseBase 1) hSub
    rwa [←connectedComponentIn_eq hz1] at hSub'
  obtain ⟨M⟩:=actual_marked_coordinates hd hc
  have hUnique:∀ i<p,i≠1→ orbitPoint d c 0 i∉U₀:=by
    intro i hi hine hzi
    have hqi:orbitPoint d c q₀ i=q:=hContactOf i hi hzi
    have hC1:q∈closure (phaseFatou d c 1):=hq1 ▸ hQi 1
    have hCi:q∈closure (phaseFatou d c i):=hqi ▸ hQi i
    have hCut:orbitPoint d c 0 i∉connectedComponentIn (K\{q}) (orbitPoint d c 0 1):=
      (actual_shared_contact_cut hd hc M hp hi hine.symm hC1 hCi).2.1
    have h1:orbitPoint d c 0 1∈K\{q}:=
      ⟨interior_subset (hzInt 1),fun h=>hqN (h ▸ hzInt 1)⟩
    have hiM:orbitPoint d c 0 i∈K\{q}:=
      ⟨interior_subset (hzInt i),fun h=>hqN (h ▸ hzInt i)⟩
    exact hCut (consecutive_sector_single_component hd hc hAB hB1 hA hB hqK hNo h1 hiM hz1 hzi)
  refine ⟨hq1.symm,hBU,?_,hUnique⟩
  intro z hz hzU
  rw [centerMarks_eq hc] at hz
  obtain ⟨i,hi,rfl⟩:=hz
  have hi':i=1:=by
    by_contra hne
    exact hUnique i hi hne hzU
  subst i;exact hZ

/-- True characteristic cap and its selected rotated phase coordinates.
All orbit-mark exclusion hypotheses of the finite-cap boundary theorem
are now derived from the actual satellite portrait. -/
theorem actual_satellite_cap_data {d p:ℕ} (hd:2≤d) {c q₀ q:ℂ} (hc:IsCenter d c p)
    (hp:1<p) {r:ℕ} (hr:r<p) (hqr:q=orbitPoint d c q₀ r)
    (hQ:∀ i,phaseContacts d c p i={orbitPoint d c q₀ i})
    {A B:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hA:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>]0) (𝓝 q))
    (hB:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>]0) (𝓝 q))
    (hNo:∀ θ∈Ioo A B,θ∉landingAngles d hd c q)
    (hcU:c∈connectedComponentIn (actualClosedRay hd c A q∪actualClosedRay hd c B q)ᶜ
      (physicalStrip hd c (1,(A+B)/2)))
    (hOut:∀ i,orbitPoint d c q₀ i∉connectedComponentIn
      (actualClosedRay hd c A q∪actualClosedRay hd c B q)ᶜ (physicalStrip hd c (1,(A+B)/2)))
    (hFix:orbitPoint d c q p=q) :
    let V:=sectorBelow hd c A B 1 q
    ∃ G:MarkedPhaseFamily d p c,G.H 1 1=q ∧
      IsOpen V ∧ Bornology.IsBounded V ∧ IsPreconnected Vᶜ ∧ TraceConnected V ∧
      G.H 1 '' ball 0 1⊆V ∧
      (∀ z∈centerMarks d c,z∈V→z=orbitPoint d c 0 1) ∧
      Disjoint (frontier V) (centerMarks d c) ∧ q∈frontier V:=by
  dsimp only
  let V:=sectorBelow hd c A B 1 q
  let L:=actualClosedRay hd c A q∪actualClosedRay hd c B q
  let U₀:=connectedComponentIn Lᶜ (physicalStrip hd c (1,(A+B)/2))
  let K:=filledJuliaSet d c
  obtain ⟨hq1,hBU,hOnly,hUni⟩:=actual_satellite_sector_incidence hd hc hp hr hqr hQ hAB hB1 hA hB hNo hcU hOut
  have hLine:=actual_closed_pair_line hd hc.mem_multibrotSet hA hB
  have hVJ:TauCeti.IsJordanDomain V:=actual_truncated_sector_jordan_domain hd hc.mem_multibrotSet one_pos hAB hB1 hA hB
  have hUo:IsOpen U₀:=hLine.1.isOpen_compl.connectedComponentIn
  have hcZ:orbitPoint d c 0 1=c:=by change criticalIter d c 0=c;exact criticalIter_zero (by omega) c
  have hqC:q∈phaseContacts d c p 1:=by rw [hQ 1,←hq1];exact mem_singleton _
  have hqJ:=actual_phase_contact_frontier hd hc hqC
  have hqK:q∈K:=by simpa [(isClosed_filledJuliaSet hd c).closure_eq] using hqJ.1
  obtain ⟨G⟩:=actual_marked_phase_family hd hc
  obtain ⟨C,hC⟩:=G.chart 1 hp.le
  obtain ⟨ω,hω,hωq⟩:=C.bijClosed.surjOn hqC.1
  have hωN:‖ω‖=1:=by
    have hle:=mem_closedBall_zero_iff.mp hω
    by_contra hne
    have hlt:‖ω‖<1:=lt_of_le_of_ne hle hne
    have hmem: q∈phaseFatou d c 1:=hωq ▸ C.bijInner.mapsTo (mem_ball_zero_iff.mpr hlt)
    exact hqJ.2 (connectedComponentIn_subset _ _ hmem)
  have hωFix:ω^d=ω:=by
    apply C.bijClosed.injOn (mem_closedBall_zero_iff.mpr (by rw [norm_pow,hωN,one_pow]))
      hω
    rw [←hC,←actual_marked_phase_return hc.periodic.1 G 1 hp ω hω,hC,hωq]
    exact hFix
  let G':=rotated_family G hωN hωFix
  have hGq:G'.H 1 1=q:=by change G.H 1 (ω*1)=q;rw [mul_one,hC,hωq]
  obtain ⟨C',hC'⟩:=G'.chart 1 hp.le
  have hIn: G'.H 1 '' ball 0 1⊆V:=by
    rw [hC',C'.bijInner.image_eq]
    intro z hz
    refine ⟨hBU hz,?_⟩
    change greenPotential d c z<1
    have hzK:z∈K:=interior_subset (connectedComponentIn_subset _ _ hz)
    rw [greenPotential_zero_of_mem_filled hd hzK];exact one_pos
  have hAvoid:Disjoint (frontier V) (centerMarks d c):=by
    refine Set.disjoint_left.mpr fun z hz hzM=>?_
    obtain ⟨i,hi⟩:=hzM
    have hzI:z∈interior K:=hi ▸ zInt hd hc i
    have hzG:greenPotential d c z=0:=greenPotential_zero_of_mem_filled hd (interior_subset hzI)
    have hzUcl:z∈closure U₀:=closure_mono inter_subset_left hz.1
    have hzNot:z∉U₀:=fun hzU=>by
      have hzV:z∈V:=⟨hzU,by change greenPotential d c z<1;rw [hzG];exact one_pos⟩
      exact hz.2 (hVJ.isOpen.interior_eq.symm ▸ hzV)
    have hzL:z∈L:=(CutTopology.closure_comp hLine.1 _ hzUcl).resolve_left hzNot
    have hzq:z∈({q}:Set ℂ):=hLine.2 ▸ (⟨interior_subset hzI,hzL⟩:z∈K∩L)
    exact hqJ.2 (hzq ▸ hzI)
  have hqFr:q∈frontier V:=by
    have h:=GeneralMultibrot.ActualRawBoundaryPairs.target_ray_segment hd hc.mem_multibrotSet one_pos hAB hB1 hA hB
      (v:=GeneralMultibrot.PrimitiveHullInversion.stripExp (0,A)) (Or.inl rfl) (t:=0) ⟨le_rfl,zero_le_one⟩
    simpa [extendLanding] using h
  refine ⟨G',hGq,hVJ.isOpen,hVJ.isBounded,jordan_compl_preconnected hVJ,jordan_traceConnected hVJ,hIn,?_,hAvoid,hqFr⟩
  exact fun z hz hzV=>(hOnly z hz hzV.1).trans hcZ.symm

end GeneralMultibrot.UnboundedSatelliteCapIncidence

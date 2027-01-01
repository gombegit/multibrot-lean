/-
The actual selected narrow source has upper semicontinuous closure on
the genuine open characteristic wake. Use the raw enlarged target at
the limiting parameter, with true compact low-cap containment and the
unique critical-value fiber of the selected return. The globally
unselected inverse sheets may ramify; no hypothesis excluding all
postcritical marks is imposed.
-/
module
public import GeneralMultibrot.ActualNarrowSourceClosedGraph
public import GeneralMultibrot.ActualMovingCharacteristicCap
public import GeneralMultibrot.ActualRawReturnClosedLowerCap
public import GeneralMultibrot.ActualWakeNarrowCopyReturn
public import GeneralMultibrot.ActualValuePhaseRawCore

@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex TauCeti
open GeneralMultibrot
open GeneralMultibrot.ActualMovingCharacteristicCap GeneralMultibrot.ActualMovingFilledHull
open GeneralMultibrot.ActualRawReturnClosedLowerCap GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualNarrowPuzzleRegion GeneralMultibrot.ActualNarrowSampleComponent
open GeneralMultibrot.ActualWakeNarrowCopyReturn GeneralMultibrot.ActualValuePhaseRawCore
open GeneralMultibrot.ActualBackwardSectorChain GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualSectorJordanApproach
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.ActualNarrowSourceClosedGraph
namespace GeneralMultibrot.ActualGRSurvivorClosedGraph
set_option maxHeartbeats 2400000

theorem actual_narrow_source_closed_graph_independent_path {d n:ℕ}(hd:2≤d)(hn:0<n)
    {T:Set ℂ}(hT:T⊆multibrotSet d){Y:T→ℂ}{A B:ℝ}
    (hAB:A<B)(hB1:B<A+1)
    (hAP:(phaseAngle A)^(d^n)=phaseAngle A)(hBP:(phaseAngle B)^(d^n)=phaseAngle B)
    (hAM:∀ k,0<k→(phaseAngle A)^(d^k)=phaseAngle A→n≤k)
    (hY:∀c:T,PeriodicPointOfPeriod d c (Y c) n∧1<‖cycleMultiplier d c (Y c) n‖)
    (hA:∀c:T,A∈landingAngles d hd c (Y c))(hB:∀c:T,B∈landingAngles d hd c (Y c))
    (c₀:T)
    (hcU:(c₀:ℂ)∈gapSector hd c₀ (Y c₀) A B)
    (hEx:∀ j:ℕ,∀α∈landingAngles d hd c₀ (orbitPoint d c₀ (Y c₀) j),α∉Ioo A B)
    (hAvoid:∀j:ℕ,∀α∈landingAngles d hd c₀ (orbitPoint d c₀ (Y c₀) j),
      Disjoint (actualClosedRay hd c₀ α (orbitPoint d c₀ (Y c₀) j)) (gapSector hd c₀ (Y c₀) A B))
    {ι:Type*}{l:Filter ι}[NeBot l]{P:ι→T}(hP:Tendsto P l (𝓝 c₀))
    {Z:ι→ℂ}{z₀:ℂ}(hZ:Tendsto Z l (𝓝 z₀))
    (hOrbit:∀ᶠ i in l,Z i∈closure (narrowPuzzle hd (P i) n A B)):
    z₀∈closure (narrowPuzzle hd c₀ n A B):=by
  let D:=fun c:T=>sectorBelow hd c A B 1 (Y c)
  let F:=fun c:T=>(criticalIter d c)^[n]
  let S:=fun c:T=>narrowSample hd c n A B
  let W:=fun c:T=>narrowPuzzle hd c n A B
  have hF:Continuous (fun p:T × ℂ =>F p.1 p.2):=
    (continuous_orbitPoint_joint d n).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hS:Continuous S:=actual_narrow_sample_joint_continuous hd hT
  have hW(c:T):W c=connectedComponentIn (F c ⁻¹' D c) (S c):=
    actual_narrow_puzzle_eq_raw_component hd (hT c.2) hAB hB1 (hA c) (hB c) hAP
  have hsD(c:T):F c (S c)∈D c:=
    actual_narrow_sample_in_raw_source hd (hT c.2) hAB hB1 (hA c) (hB c) hAP
  have hsW(c:T):S c∈W c:=by rw [hW];exact mem_connectedComponentIn (hsD c)
  have hWF(c:T):W c⊆F c ⁻¹' D c:=by rw [hW];exact connectedComponentIn_subset _ _
  have hWC(c:T):IsPreconnected (W c):=by rw [hW];exact isPreconnected_connectedComponentIn
  have hContact:Y c₀∈closure (W c₀):=by
    rw [hW c₀]
    exact actual_narrow_sample_contacts_mark hd (hT c₀.2) hAB hB1 one_pos (hA c₀) (hB c₀) hAP
      (mem_connectedComponentIn (hsD c₀))
  obtain ⟨V,hVo,hVc,hVb,hVf,hyV,hcV,hRV,hClosedCap,hCap,hEarlier,hNest,hTail⟩:=
    actual_characteristic_raw_return_closed_lower_cap hd hn (hT c₀.2) hAB hB1
      (by norm_num:0<(2:ℝ)) (hA c₀) (hB c₀) hAP hAM (hY c₀).1.2 (hY c₀).2 hcU hEx hAvoid
  have hDcl:closure (D c₀)⊆V:=hClosedCap 1 one_pos (by norm_num)
  have hDsub:D c₀⊆V:=subset_closure.trans hDcl
  let U:=connectedComponentIn (F c₀ ⁻¹' V) (Y c₀)
  have hFix:F c₀ (Y c₀)=Y c₀:=(hY c₀).1.2
  have hUb:Bornology.IsBounded U:=
    (iterate_preimage_bounded hd c₀ n hVb).subset (connectedComponentIn_subset _ _)
  have hPre:IsOpen (F c₀ ⁻¹' V):=hVo.preimage (return_continuous d c₀ n)
  have hUo:IsOpen U:=hPre.connectedComponentIn
  have hYE:Y c₀∈U:=mem_connectedComponentIn (by change F c₀ (Y c₀)∈V; rwa [hFix])
  have hUback:U=backwardSource d c₀ n 0 V (Y c₀):=by simp [U,F,backwardSource]
  have hWsub:W c₀⊆U:=by
    have hi:insert (Y c₀) (W c₀)⊆F c₀ ⁻¹' V:=by
      intro z hz
      rcases mem_insert_iff.1 hz with rfl|hz
      · change F c₀ (Y c₀)∈V; rwa [hFix]
      · exact hDsub (hWF _ hz)
    have hc:IsPreconnected (insert (Y c₀) (W c₀)):=
      (hWC c₀).subset_closure (subset_insert _ _) (by
        intro z hz;rcases mem_insert_iff.1 hz with rfl|hz
        · exact hContact
        · exact subset_closure hz)
    exact (subset_insert _ _).trans (hc.subset_connectedComponentIn (mem_insert _ _) hi)
  have hsU:S c₀∈U:=hWsub (hsW c₀)
  have hDOpen:IsOpen (D c₀):= (actual_truncated_sector_jordan_domain hd (hT c₀.2) one_pos hAB hB1
    (by simp only [physicalStrip_eq_angle_ray];exact hA c₀) (by simp only [physicalStrip_eq_angle_ray];exact hB c₀)).isOpen
  have hDPre:IsPreconnected (D c₀):=actual_truncated_left_sector_preconnected hd (hT c₀.2) hAB hB1 one_pos
    (by simp only [physicalStrip_eq_angle_ray];exact hA c₀) (by simp only [physicalStrip_eq_angle_ray];exact hB c₀)
  have hcD:(c₀:ℂ)∈D c₀:=⟨hcU,by
    change greenPotential d c₀ (c₀:ℂ)<1
    have e:=greenPotential_step d hd c₀ 0
    rw [criticalIter_zero (by omega:0<d) (c₀:ℂ),greenPotential_zero_of_mem hd (hT c₀.2),mul_zero] at e
    rw [e];norm_num⟩
  have hNo(z:ℂ)(hz:z∈U)(i:ℕ)(hi:i<n-1): (criticalIter d c₀)^[i] z≠0:=by
    intro e
    have hIm:=backwardSource_image (n:=n) (k:=0) hd (c₀:ℂ) (Y c₀) hVo hVb hFix hyV (i+1) (by omega)
    rw [Nat.zero_add,←hUback] at hIm
    have hmem:(c₀:ℂ)∈(criticalIter d c₀)^[i+1] '' U:=by
      exact ⟨z,hz,by rw [iterate_succ_apply',e,criticalIter_zero (by omega:0<d)]⟩
    rw [hIm] at hmem
    exact hEarlier (i+1) (by omega) (by omega) hmem
  have hCore:IsPreconnected (U∩F c₀ ⁻¹' D c₀):=
    value_phase_raw_core_connected hd c₀ hn hVo hVc hVb hVf (by change F c₀ (Y c₀)∈V;rw [hFix];exact hyV)
      hNo hDOpen hDPre hcD hDsub
  have hCoreEq:W c₀=U∩F c₀ ⁻¹' D c₀:=by
    apply subset_antisymm (fun z hz=>⟨hWsub hz,hWF _ hz⟩)
    rw [hW c₀]
    exact hCore.subset_connectedComponentIn ⟨hsU,hsD c₀⟩ inter_subset_right
  obtain ⟨hJ,hDfill,hMove⟩:=moving_characteristic_cap_frontier hd hn hT one_pos hAB hB1 hAP hBP hY hA hB c₀
  change IsCompact (frontier (D c₀)) at hJ
  have hMv:∀ε>0,∀ᶠ i in l,frontier (D (P i))⊆thickening ε (frontier (D c₀)):=
    fun ε hε=>hP.eventually (hMove ε hε)
  obtain ⟨K,hK,hKV,hKnear⟩:=filled_hull_moving_inside_compact hJ hMv hVo hVb hVf
    ((frontier_subset_closure).trans hDcl)
  have hDnear:∀ᶠ i in l,closure (D (P i))⊆K:=hKnear.mono (fun i hi=>by rw [hDfill (P i)];exact hi)
  have hFr:∀ z∈frontier U,F c₀ z∉V:=by
    intro z hz hzV
    have he:=CutTopology.closure_comp hPre.isClosed_compl (Y c₀)
    rw [compl_compl] at he
    rcases he hz.1 with hu|hu
    · exact hz.2 (hUo.interior_eq.symm ▸ hu)
    · exact hu hzV
  have hFrC:IsCompact (frontier U):=Metric.isCompact_of_isClosed_isBounded isClosed_frontier
    (hUb.closure.subset frontier_subset_closure)
  have hFrNear:∀ᶠ i in l,∀z∈frontier U,F (P i) z∉K:=by
    have hEv:∀ᶠ c:T in 𝓝 c₀,∀z∈frontier U,F c z∉K:=by
      apply hFrC.eventually_forall_of_forall_eventually
      intro z hz
      exact hF.continuousAt.eventually (hK.isClosed.isOpen_compl.mem_nhds
        (fun h=>hFr z hz (hKV h)))
    exact hP.eventually hEv
  have hSnear:∀ᶠ i in l,S (P i)∈U:=
    (hS.continuousAt.tendsto.comp hP).eventually (hUo.mem_nhds hsU)
  have hWnear:∀ᶠ i in l,W (P i)⊆U:=by
    filter_upwards [hFrNear,hDnear,hSnear] with i hfr hD hS'
    have hWdis:W (P i)⊆(frontier U)ᶜ:=by
      intro z hz hFr'
      exact hfr z hFr' (hD (subset_closure (hWF (P i) hz)))
    exact ((hWC (P i)).subset_connectedComponentIn (hsW (P i)) hWdis).trans
      (TauCeti.connectedComponentIn_subset_of_frontier_subset hS' subset_rfl)
  have hzU:z₀∈closure U:=isClosed_closure.mem_of_tendsto hZ
    ((hOrbit.and hWnear).mono (fun i hi=>closure_mono hi.2 hi.1))
  have hFz:Tendsto (fun i=>F (P i) (Z i)) l (𝓝 (F c₀ z₀)):=
    hF.continuousAt.tendsto.comp (hP.prodMk_nhds hZ)
  have hFD:∀ᶠ i in l,F (P i) (Z i)∈closure (D (P i)):=hOrbit.mono (fun i hi=>
    closure_mono (by rintro _ ⟨z,hz,rfl⟩;exact hWF (P i) hz)
      (image_closure_subset_closure_image (return_continuous d (P i) n) ⟨Z i,hi,rfl⟩))
  have hzD:F c₀ z₀∈closure (D c₀):=by
    by_contra hs
    have hnF:F c₀ z₀∉filledHull (frontier (D c₀)):=by rwa [←hDfill c₀]
    obtain ⟨δ,hδ,hDis⟩:=filled_hull_moving_disjoint_neighborhood hJ hMv hnF
    have hNear:=hFz.eventually (ball_mem_nhds _ hδ)
    obtain ⟨i,⟨⟨hdc,hDc⟩,hi⟩⟩:=((hDis.and hFD).and hNear).exists
    exact Set.disjoint_left.1 hdc (hDfill (P i) ▸ hDc) hi
  have hzU':z₀∈U:=by
    have he:=CutTopology.closure_comp hPre.isClosed_compl (Y c₀)
    rw [compl_compl] at he
    exact (he hzU).resolve_right (fun h=>h (hDcl hzD))
  change z₀∈closure (W c₀)
  rw [hCoreEq]
  exact selected_boundary_lift_in_raw_core_closure (return_continuous d c₀ n)
    (iterate_isOpenMap hd c₀ n) hUo hzU' hzD

/-- The entire genuine value-phase narrow return survivor, on an
independent converging parameter/point path, has closed graph. -/
theorem actual_narrow_survivor_closed_graph_independent_path {d n:ℕ}(hd:2≤d)(hn:0<n)
    {T:Set ℂ}(hT:T⊆multibrotSet d){Y:T→ℂ}{A B:ℝ}
    (hAB:A<B)(hB1:B<A+1)
    (hAP:(phaseAngle A)^(d^n)=phaseAngle A)(hBP:(phaseAngle B)^(d^n)=phaseAngle B)
    (hAM:∀ k,0<k→(phaseAngle A)^(d^k)=phaseAngle A→n≤k)
    (hY:∀c:T,PeriodicPointOfPeriod d c (Y c) n∧1<‖cycleMultiplier d c (Y c) n‖)
    (hA:∀c:T,A∈landingAngles d hd c (Y c))(hB:∀c:T,B∈landingAngles d hd c (Y c))
    (c₀:T)(hcU:(c₀:ℂ)∈gapSector hd c₀ (Y c₀) A B)
    (hEx:∀j:ℕ,∀α∈landingAngles d hd c₀ (orbitPoint d c₀ (Y c₀) j),α∉Ioo A B)
    (hAvoid:∀j:ℕ,∀α∈landingAngles d hd c₀ (orbitPoint d c₀ (Y c₀) j),
      Disjoint (actualClosedRay hd c₀ α (orbitPoint d c₀ (Y c₀) j)) (gapSector hd c₀ (Y c₀) A B))
    {ι:Type*}{l:Filter ι}[NeBot l]{P:ι→T}(hP:Tendsto P l (𝓝 c₀))
    {Z:ι→ℂ}{z₀:ℂ}(hZ:Tendsto Z l (𝓝 z₀))
    (hOrbit:∀ᶠ i in l,∀j:ℕ,((criticalIter d (P i))^[n])^[j] (Z i)∈closure (narrowPuzzle hd (P i) n A B)):
    ∀j:ℕ,((criticalIter d c₀)^[n])^[j] z₀∈closure (narrowPuzzle hd c₀ n A B):=by
  intro j
  have hCont:Continuous (fun p:T × ℂ=>((criticalIter d p.1)^[n])^[j] p.2):=by
    simp only [←iterate_mul]
    exact (continuous_orbitPoint_joint d (n*j)).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hLim:Tendsto (fun i=>((criticalIter d (P i))^[n])^[j] (Z i)) l
    (𝓝 (((criticalIter d c₀)^[n])^[j] z₀)):=hCont.continuousAt.tendsto.comp (hP.prodMk_nhds hZ)
  exact actual_narrow_source_closed_graph_independent_path hd hn hT hAB hB1 hAP hBP hAM hY hA hB c₀ hcU hEx hAvoid hP hLim
    (hOrbit.mono fun i hi=>hi j)
end GeneralMultibrot.ActualGRSurvivorClosedGraph

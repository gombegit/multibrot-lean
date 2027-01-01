/-
Private general-degree Multibrot. Adaptation of our verified
ActualCharacteristicOrbitSurvivors to an arbitrary actual marked narrow
component representative a, including points whose critical value is
on the narrow boundary. No regularity or survivor assumption hidden.
Actual characteristic puzzle recurrence retains ALL actual survivors in a genuine marked
unicritical LittleReturn. No already constructed invariant continuum,
straightening, or connectivity of a hypothetical little Julia input.
-/
module
public import GeneralMultibrot.ActualNarrowCopyReturn
public import GeneralMultibrot.ActualRawPhaseCapture
public import GeneralMultibrot.ActualCharacteristicSamples
public import GeneralMultibrot.ActualNarrowPuzzleRegion
@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualCharacteristicTrap
open GeneralMultibrot.ActualLittleSectorIncidence
open GeneralMultibrot.ActualRawReturnGeometry
open GeneralMultibrot.ActualCriticalValuePullZero
open GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualBackwardSectorChain
open GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualReturnDegree
open GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.ActualHybridMarkedAccess
open GeneralMultibrot.ActualRawPhaseCapture GeneralMultibrot.ActualCharacteristicSamples
open GeneralMultibrot.ActualValuePhaseRawCore GeneralMultibrot.ActualNarrowCopyReturn
open GeneralMultibrot.ActualSectorJordanApproach
open GeneralMultibrot.ActualMarkedPreimageIsolation GeneralMultibrot.PolynomialCovering

noncomputable section
namespace GeneralMultibrot.ActualMarkedReturnPhaseSeparation
set_option maxHeartbeats 1800000

/-- Orbit-only actual characteristic renormalization criterion. The
narrow component is the actual component at c of the genuine
characteristic ray/equipotential return preimage. Its marked contact
and orbit recurrence in the closed component suffice: the genuine
critical-zero return, actual critical-value phase, connectedness,
noncut of the physical marker and physical characteristic-side
incidence are conclusions. -/
theorem actual_marked_return_separated_phases {d n : ℕ}
    (hd : 2≤d) (hn : 0<n) {c q a : ℂ} (hc : c∈multibrotSet d)
    {A B H : ℝ} (hAB : A<B) (hB1 : B<A+1) (hH : 0<H)
    (hA : A∈landingAngles d hd c q) (hB : B∈landingAngles d hd c q)
    (hAP : (phaseAngle A)^(d^n)=phaseAngle A)
    (hAM : ∀ k,0<k→(phaseAngle A)^(d^k)=phaseAngle A→n≤k)
    (hFix : orbitPoint d c q n=q) (hRep : 1<‖cycleMultiplier d c q n‖)
    (hcU : c∈connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
      (physicalStrip hd c (1,(A+B)/2)))
    (hEx : ∀ j : ℕ,∀ α∈landingAngles d hd c (orbitPoint d c q j),α∉Ioo A B)
    (hAvoid : ∀ j : ℕ,∀ α∈landingAngles d hd c (orbitPoint d c q j),
      Disjoint (actualClosedRay hd c α (orbitPoint d c q j))
        (connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
          (physicalStrip hd c (1,(A+B)/2))))
    (hContact : q∈closure (connectedComponentIn (((criticalIter d c)^[n]) ⁻¹'
      sectorBelow hd c A B H q) a))
    (hOrbit : ∀ j : ℕ,(((criticalIter d c)^[n])^[j]) c∈
      closure (connectedComponentIn (((criticalIter d c)^[n]) ⁻¹'
        sectorBelow hd c A B H q) a)) :
    ∃ L : LittleReturn d c n,
      L.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L.V) 0 ∧
      IsPreconnected L.V ∧ Bornology.IsBounded L.V ∧ IsPreconnected L.Vᶜ ∧
      (∀ z∈L.U,∀ i : ℕ, 0 < i → i < n → (criticalIter d c)^[i] z≠0) ∧
      (0:ℂ)∈littleFill L ∧
      q∈criticalIter d c '' littleFill L ∧
      c∈criticalIter d c '' littleFill L ∧
      IsPreconnected (criticalIter d c '' littleFill L) ∧
      IsPreconnected ((criticalIter d c '' littleFill L) \ {q}) ∧
      (criticalIter d c '' littleFill L)⊆
        closure (connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
          (physicalStrip hd c (1,(A+B)/2))) ∧
      littleFill L=(criticalIter d c) ⁻¹' (criticalIter d c '' littleFill L) ∧
      (let K:=criticalIter d c '' littleFill L
        let W:=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' sectorBelow hd c A B H q) a
        K={z:ℂ|∀j:ℕ,(((criticalIter d c)^[n])^[j]) z∈closure W}) ∧
      (∀ i : ℕ, 0 < i → i < n → 
        (criticalIter d c '' littleFill L) ∩ ((criticalIter d c)^[i] '' (criticalIter d c '' littleFill L))⊆{q}) ∧
      (∀ z ∈ criticalIter d c '' littleFill L,∀ i : ℕ, 0 < i → i < n → orbitPoint d c z i=z→z=q) := by
  let f := criticalIter d c
  let F := f^[n]
  obtain ⟨V,hVo,hVc,hVb,hVf,hqV,hcV,hRV,hCap,hEarlier,hNest,hTail⟩ :=
    actual_characteristic_raw_return hd hn hc hAB hB1 hH hA hB hAP hAM hFix hRep hcU hEx hAvoid
  have hFq : F q=q := hFix
  obtain ⟨hEq,hOrb,hSurv⟩ := actual_closed_marked_component_traps_survivors hd hVo hqV hFq hRV hNest hContact hOrbit
  have hNestOld:=hNest
  have hTailOld:=hTail
  rw [←hEq] at hNest hTail
  obtain ⟨L,hLV,hLU,hLsub,hLVb,hLVf,h0,hSkip,hLK,hGK,hPhase⟩ :=
    actual_pull_zero_return hd c hn hVo hVc hVb hVf hcV hNest hTail hOrb
  have hLVc : IsPreconnected L.V := by
    rw [hLV]
    exact critical_preimage_connected hd c hVo hVc hcV
  have hK1eq : f '' littleFill L =
      {z:ℂ | ∀j : ℕ,F^[j] z∈connectedComponentIn (F ⁻¹' V) c} := by
    simpa using hPhase 1 one_pos
  have hqK : q∈f '' littleFill L := by
    rw [hK1eq]
    intro j
    have hqj : F^[j] q=q := by
      induction j with
      | zero => rfl
      | succ j ih => rw [iterate_succ_apply' F j q,ih,hFq]
    rw [hqj,hEq]
    change q∈connectedComponentIn (F ⁻¹' V) q
    apply mem_connectedComponentIn
    change F q∈V
    rwa [hFq]
  have h0c : f 0=c := PolynomialCovering.criticalIter_zero (by omega : 0<d) c
  have hcK : c∈f '' littleFill L := ⟨0,h0,h0c⟩
  have hf : Continuous f := by dsimp [f]; unfold criticalIter; fun_prop
  have hCon := (actual_littleFill_connected hd hn L hLsub hLVb hLVf hSkip h0).isPreconnected
  have hC : IsPreconnected (f '' littleFill L) := hCon.image _ hf.continuousOn
  have hNC := actual_marked_phase_noncut_of_actual_return hd hn hc L hLsub hLVc hLVb hLVf hSkip h0 hqK hA hAP
  have hK0 : littleFill L⊆filledJuliaSet d c := by
    intro z hz
    exact littleCycle_subset_filled hn L (mem_littleCycle.2 ⟨0,hn,z,hz,by simp⟩)
  have hK1 : f '' littleFill L⊆filledJuliaSet d c := by
    rintro _ ⟨z,hz,rfl⟩
    have hzK : z∈f ⁻¹' filledJuliaSet d c := by
      change z∈criticalIter d c ⁻¹' filledJuliaSet d c
      rw [preimage_filledJuliaSet hd]
      exact hK0 hz
    exact hzK
  have hAL : Tendsto (fun u=>physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 q) := by
    simp only [physicalStrip_eq_angle_ray]; exact hA
  have hBL : Tendsto (fun u=>physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 q) := by
    simp only [physicalStrip_eq_angle_ray]; exact hB
  have hInc := actual_little_sector_incidence_of_noncut hd hc hAB hB1 hAL hBL hcU hcK hK1 hNC
  have hExact:littleFill L=f ⁻¹' (f '' littleFill L):=by rw [hK1eq];exact hLK
  have hSurvivor (z:ℂ) (hz:∀j:ℕ,F^[j] z∈closure (connectedComponentIn
      (F ⁻¹' sectorBelow hd c A B H q) a)) : z∈f '' littleFill L:=by
    rw [hK1eq]
    exact hSurv z hz
  let K:=f '' littleFill L
  let Q:=actualClosedRay hd c A q∪actualClosedRay hd c B q
  let U:=connectedComponentIn Qᶜ (physicalStrip hd c (1,(A+B)/2))
  let O:=connectedComponentIn Qᶜ (physicalStrip hd c (1,(B+A+1)/2))
  let R:=sectorBelow hd c A B H q
  let W:=connectedComponentIn (F ⁻¹' R) a
  let E:=backwardSource d c n 0 V q
  have hE:E=connectedComponentIn (F ⁻¹' V) q:=by simp [E,backwardSource,F,f]
  have hKsub:K⊆E:=by
    intro z hz
    have hh:∀j:ℕ,F^[j] z∈connectedComponentIn (F ⁻¹' V) c:=by
      change z∈f '' littleFill L at hz
      rw [hK1eq] at hz
      exact hz
    have hz':z∈connectedComponentIn (F ⁻¹' V) c:=by simpa using hh 0
    change z∈backwardSource d c n 0 V q
    rw [←hEq]
    exact hz'
  have hLine:=actual_closed_pair_line hd hc hAL hBL
  obtain ⟨hUo,hOo,hDis,_,_,_⟩:=dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  have hRo:IsOpen R:=actual_truncated_sector_jordan_domain hd hc hH hAB hB1 hAL hBL |>.isOpen
  have hRc:IsPreconnected R:=actual_truncated_left_sector_preconnected hd hc hAB hB1 hH hAL hBL
  have hcR:c∈R:=⟨hcU,by
    change greenPotential d c c<H
    rw [greenPotential_zero_of_mem_filled hd (hK1 hcK)]
    exact hH⟩
  have hKcap:K⊆closure R:=(actual_little_phase_truncated_incidence hd hc hAB hB1 hH hAL hBL hcK hK1 hNC hcR).2
  have hRet:MapsTo F K K:=by
    intro z hz
    have hh:∀ j:ℕ,F^[j] z∈connectedComponentIn (F ⁻¹' V) c:=by
      change z∈f '' littleFill L at hz
      rw [hK1eq] at hz
      exact hz
    change F z∈f '' littleFill L
    rw [hK1eq]
    intro j
    simpa only [←iterate_succ_apply] using hh (j+1)
  have hKimg:∀ i : ℕ,0 < i → i < n → f^[i] '' K⊆closure O:=by
    intro i hi hin
    let Wi:=backwardSource d c n i V q
    have hCore:=backward_raw_core_connected hd c q hVo hVc hVb hVf hFq hqV hin
      (fun j _ hj=>hEarlier j (by omega) hj) hRo hRc hcR hRV
    obtain ⟨w,hw,hwO⟩:=
      (actual_characteristic_backward_samples hd hn hc hAB hB1 hH hA hB hAP hAM hFix hEx hVo hqV).2 i hi hin
    have hSide:Wi∩(f^[n-i]) ⁻¹' R⊆O:=
      raw_core_in_sampled_side hCore (actual_characteristic_cut_avoid hd hc hA hB hAvoid (H:=H) (n-i)) hw hwO
    have hWiOpen:IsOpen Wi:=(hVo.preimage (return_continuous d c (n-i))).connectedComponentIn
    rintro _ ⟨z,hz,rfl⟩
    have hImg:f^[i] '' E=Wi:=by simpa only [E,Wi,Nat.zero_add] using
      (backwardSource_image (n:=n) (k:=0) hd c q hVo hVb hFq hqV i (by omega))
    have hwi:f^[i] z∈Wi:=hImg ▸ mem_image_of_mem _ (hKsub hz)
    have hImage:f^[n-i] (f^[i] z)∈closure R:=by
      rw [←iterate_add_apply,Nat.sub_add_cancel hin.le];exact hKcap (hRet hz)
    exact selected_boundary_lift_in_side (return_continuous d c (n-i)) (iterate_isOpenMap hd c (n-i))
      hWiOpen hSide hwi hImage
  have hKsep:∀ i : ℕ, 0 < i → i < n →  K ∩ (f^[i] '' K)⊆{q}:=by
    intro i hi hin z hz
    have hzK:z∈filledJuliaSet d c:=hK1 hz.1
    have hzU:z∈closure U:=hInc hz.1
    have hzO:z∈closure O:=hKimg i hi hin hz.2
    have hzQ:z∈Q:=by
      rcases CutTopology.closure_comp hLine.1 _ hzU with hzU'|hzQ
      · rcases CutTopology.closure_comp hLine.1 _ hzO with hzO'|hzQ
        · exact (Set.disjoint_left.1 hDis hzU' hzO').elim
        · exact hzQ
      · exact hzQ
    exact hLine.2 ▸ ⟨hzK,hzQ⟩
  have hKper:∀ z∈K,∀ i : ℕ,0 < i → i < n → orbitPoint d c z i=z→z=q:=by
    intro z hz i hi hin he
    exact mem_singleton_iff.1 (hKsep i hi hin ⟨hz,⟨z,hz,he⟩⟩)
  have hWE:W⊆E:=by
    have hIns:insert q W⊆F ⁻¹' V:=by
      intro z hz
      rcases mem_insert_iff.1 hz with he|hz
      · subst z
        change F q∈V;rw [hFq];exact hqV
      · exact hRV (show z∈F ⁻¹' R from connectedComponentIn_subset _ _ hz)
    have hp:IsPreconnected (insert q W):=
      isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (by
        intro z hz;rcases mem_insert_iff.1 hz with rfl|hz
        · exact hContact
        · exact subset_closure hz)
    rw [hE]
    exact (subset_insert _ _).trans (hp.subset_connectedComponentIn (mem_insert _ _) hIns)
  have haW:a∈W:=by
    apply mem_connectedComponentIn
    exact connectedComponentIn_nonempty_iff.1 (by
      by_contra h
      have he:W=∅:=not_nonempty_iff_eq_empty.1 h
      have hh:q∈closure W:=hContact
      rw [he,closure_empty] at hh
      exact hh)
  have hCore:=backward_raw_core_connected hd c q hVo hVc hVb hVf hFq hqV hn hEarlier hRo hRc hcR hRV
  have hWEq:W=E∩F ⁻¹' R:=by
    apply subset_antisymm (fun z hz=>⟨hWE hz,connectedComponentIn_subset _ _ hz⟩)
    exact hCore.subset_connectedComponentIn ⟨hWE haW,connectedComponentIn_subset _ _ haW⟩ inter_subset_right
  have hKclosed:K⊆closure W:=by
    intro z hz
    rw [hWEq]
    have hEo:IsOpen E:=by rw [hE];exact (hVo.preimage (return_continuous d c n)).connectedComponentIn
    exact selected_boundary_lift_in_raw_core_closure (return_continuous d c n)
      (iterate_isOpenMap hd c n) hEo (hKsub hz) (hKcap (hRet hz))
  have hSurvEq:K={z:ℂ|∀ j:ℕ,F^[j] z∈closure W}:=by
    ext z;constructor
    · intro hz j
      exact hKclosed ((hRet.iterate j) hz)
    · exact hSurvivor z
  exact ⟨L,hLsub,hLVc,hLVb,hLVf,hSkip,h0,hqK,hcK,hC,hNC,hInc,hExact,hSurvEq,hKsep,hKper⟩


end GeneralMultibrot.ActualMarkedReturnPhaseSeparation

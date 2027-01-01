/-
Private general-degree Multibrot. A fixed dividing portrait admits a
genuine characteristic-to-critical chain of q−1 univalent sector
maps. If every q-return of the critical VALUE is in the characteristic
sector, the orbit belongs to one actual marked narrow return component.
The weaker zero-gap itinerary alone is deliberately not claimed.
-/
module
public import GeneralMultibrot.ActualFixedSatelliteSurvivors

@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualCharacteristicOrbitReturn
open GeneralMultibrot.ActualCharacteristicOrbitSurvivors
open GeneralMultibrot.ActualCharacteristicValueRecurrence
open GeneralMultibrot.ActualCharacteristicSectorCore
open GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.ActualFixedSatelliteOrbitCriterion
open GeneralMultibrot.ActualFixedSatelliteSurvivors
open GeneralMultibrot.ActualRawReturnGeometry GeneralMultibrot.ActualCriticalValuePullZero
open GeneralMultibrot.ActualBackwardSectorChain GeneralMultibrot.ActualHybridMarkedAccess
open GeneralMultibrot.ActualLittleSectorIncidence GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.ActualReturnDegree
open GeneralMultibrot.ActualFixedCharacteristicSectorDiagram
open GeneralMultibrot.ActualFixedSectorComplements
open GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualReturnDegree
open GeneralMultibrot.ActualRawStripNesting
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.RayPullbackLanding
open GeneralMultibrot.ActualTubeSheetSelection
open GeneralMultibrot.CyclicContiguousFiberInjectivity
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualMarkedPreimageIsolation GeneralMultibrot.ActualOldCriticalGate
noncomputable section

namespace GeneralMultibrot.ActualSatelliteSurvivorsCap
set_option maxHeartbeats 2200000

theorem actual_characteristic_return_from_closed_orbit_with_survivors_cap {d n : ℕ}
    (hd : 2≤d) (hn : 0<n) {c q : ℂ} (hc : c∈multibrotSet d)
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
      sectorBelow hd c A B H q) c))
    (hOrbit : ∀ j : ℕ,(((criticalIter d c)^[n])^[j]) c∈
      closure (connectedComponentIn (((criticalIter d c)^[n]) ⁻¹'
        sectorBelow hd c A B H q) c)) :
    ∃ L : LittleReturn d c n,
      L.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L.V) 0 ∧
      IsPreconnected L.V ∧ Bornology.IsBounded L.V ∧ IsPreconnected L.Vᶜ ∧
      (∀ z∈L.U,∀ i:ℕ, 0 < i → i < n → (criticalIter d c)^[i] z≠0) ∧
      (0:ℂ)∈littleFill L ∧
      q∈criticalIter d c '' littleFill L ∧
      c∈criticalIter d c '' littleFill L ∧
      IsPreconnected (criticalIter d c '' littleFill L) ∧
      IsPreconnected ((criticalIter d c '' littleFill L) \ {q}) ∧
      (criticalIter d c '' littleFill L)⊆
        closure (connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
          (physicalStrip hd c (1,(A+B)/2))) ∧
      littleFill L=(criticalIter d c) ⁻¹' (criticalIter d c '' littleFill L) ∧
      (∀z:ℂ, (∀j:ℕ,(((criticalIter d c)^[n])^[j]) z∈
        closure (connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' sectorBelow hd c A B H q) c)) →
          z∈criticalIter d c '' littleFill L) ∧
      L.V⊆{z:ℂ|greenPotential d c z<H/(d:ℝ)} := by
  let f := criticalIter d c
  let F := f^[n]
  obtain ⟨V,hVo,hVc,hVb,hVf,hqV,hcV,hRV,hCap,hEarlier,hNest,hTail⟩ :=
    actual_characteristic_raw_return hd hn hc hAB hB1 hH hA hB hAP hAM hFix hRep hcU hEx hAvoid
  have hFq : F q=q := hFix
  obtain ⟨hEq,hOrb,hSurv⟩ := actual_closed_narrow_component_traps_survivors hd hVo hqV hFq hRV hNest hContact hOrbit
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
      (F ⁻¹' sectorBelow hd c A B H q) c)) : z∈f '' littleFill L:=by
    rw [hK1eq]
    exact hSurv z hz
  have hLcap:L.V⊆{z:ℂ|greenPotential d c z<H/(d:ℝ)}:=by
    intro z hz
    have hF:criticalIter d c z∈V:=by rwa [hLV] at hz
    have e:=hCap hF
    change greenPotential d c (criticalIter d c z)<H at e
    rw [greenPotential_step d hd c z,mul_comm] at e
    exact (lt_div_iff₀ (by exact_mod_cast (show 0<d by omega):0<(d:ℝ))).2 e
  exact ⟨L,hLsub,hLVc,hLVb,hLVf,hSkip,h0,hqK,hcK,hC,hNC,hInc,hExact,hSurvivor,hLcap⟩


theorem actual_fixed_satellite_return_with_value_survivors_cap {d q:ℕ} (hd:2≤d) (hq:2≤q)
    {c b:ℂ} (hc:c∈multibrotSet d) (hFix:criticalIter d c b=b)
    (hRep:1<‖cycleMultiplier d c b 1‖)
    {A B H:ℝ} (hH:0<H) (hG:NextGap (landingAngles d hd c b) A B)
    (hB1:B<A+1)
    (hAP:(phaseAngle A)^(d^q)=phaseAngle A)
    (hAM:∀ k:ℕ, 0<k→(phaseAngle A)^(d^k)=phaseAngle A→q≤k)
    (hOrb:∀j:ℕ,((criticalIter d c)^[q])^[j] c∈gapSector hd c b A B) :
    ∃ L : LittleReturn d c q,
      L.U=connectedComponentIn (((criticalIter d c)^[q]) ⁻¹' L.V) 0 ∧
      IsPreconnected L.V ∧ Bornology.IsBounded L.V ∧ IsPreconnected L.Vᶜ ∧
      (∀ z∈L.U,∀ i:ℕ, 0 < i → i < q → (criticalIter d c)^[i] z≠0) ∧
      (0:ℂ)∈littleFill L ∧
      b∈criticalIter d c '' littleFill L ∧
      c∈criticalIter d c '' littleFill L ∧
      IsPreconnected (criticalIter d c '' littleFill L) ∧
      IsPreconnected ((criticalIter d c '' littleFill L) \ {b}) ∧
      (criticalIter d c '' littleFill L)⊆closure (gapSector hd c b A B) ∧
      littleFill L=(criticalIter d c) ⁻¹' (criticalIter d c '' littleFill L) ∧
      (∀z∈filledJuliaSet d c, (∀j:ℕ,((criticalIter d c)^[q])^[j] z∈gapSector hd c b A B) →
         z∈criticalIter d c '' littleFill L) ∧
      L.V⊆{z:ℂ|greenPotential d c z<H/(d:ℝ)} := by
  have hcS:c∈gapSector hd c b A B:=by simpa using hOrb 0
  obtain ⟨hbW,hOW⟩:=actual_value_recurrence_in_marked_narrow_component hd hq hc hFix hRep hH hG hB1 hAP hAM hOrb
  have hAll(j:ℕ):orbitPoint d c b j=b:=by
    change (criticalIter d c)^[j] b=b
    exact Function.iterate_fixed hFix j
  have hRepQ:1<‖cycleMultiplier d c b q‖:=by
    have hp:PeriodicPointOfPeriod d c b 1:=⟨one_pos,hAll 1⟩
    have hPow:=cycleMultiplier_multiple hp q
    rw [Nat.one_mul] at hPow
    rw [hPow,norm_pow]
    exact one_lt_pow₀ hRep (by omega:q≠0)
  have hEx (j:ℕ) (θ:ℝ) (hθ:θ∈landingAngles d hd c (orbitPoint d c b j)) : θ∉Ioo A B:=by
    rw [hAll j] at hθ
    exact hG.2.2.2.2 θ hθ
  have hAvoid (j:ℕ) (θ:ℝ) (hθ:θ∈landingAngles d hd c (orbitPoint d c b j)):
      Disjoint (actualClosedRay hd c θ (orbitPoint d c b j)) (gapSector hd c b A B):=by
    rw [hAll j] at hθ ⊢
    exact ray_outside_sector_of_angle_exclusion hd hc hG.2.2.1 hB1 hG.1 hG.2.1 hθ
      (fun k=>hG.2.2.2.2 _ (landingAngles_add_int hθ k))
  obtain ⟨L,hLsub,hLVc,hLVb,hLVf,hSkip,h0,hbK,hcK,hC,hNC,hInc,hExact,hSurv,hLcap⟩:=
    actual_characteristic_return_from_closed_orbit_with_survivors_cap hd (by omega) hc hG.2.2.1 hB1 hH hG.1 hG.2.1
      hAP hAM (hAll q) hRepQ hcS hEx hAvoid hbW (fun j=>subset_closure (hOW j))
  have hW0:=actual_fixed_characteristic_returns_in_same_component hd hq hc hFix hRep hH hG hB1 hAP hAM hOrb
  refine ⟨L,hLsub,hLVc,hLVb,hLVf,hSkip,h0,hbK,hcK,hC,hNC,hInc,hExact,?_,hLcap⟩
  intro z hzK hzS
  let f:=criticalIter d c
  let F:=f^[q]
  have hKmap:MapsTo f (filledJuliaSet d c) (filledJuliaSet d c):=by
    intro w hw
    rw [←preimage_filledJuliaSet hd c] at hw
    exact hw
  have hKj:∀j:ℕ,F^[j] z∈filledJuliaSet d c:=fun j=>((hKmap.iterate q).iterate j) hzK
  apply hSurv z
  intro j
  apply subset_closure
  apply hW0
  refine ⟨hzS j,?_⟩
  change F (F^[j] z)∈sectorBelow hd c A B H b
  rw [←iterate_succ_apply' F j z]
  refine ⟨hzS (j+1),?_⟩
  change greenPotential d c (F^[j+1] z)<H
  rw [greenPotential_zero_of_mem_filled hd (hKj (j+1))]
  exact hH

end GeneralMultibrot.ActualSatelliteSurvivorsCap

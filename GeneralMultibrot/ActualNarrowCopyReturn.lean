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
public import GeneralMultibrot.ActualCharacteristicOrbitSurvivors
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

noncomputable section
namespace GeneralMultibrot.ActualNarrowCopyReturn
set_option maxHeartbeats 1800000

/-- The closure of the actual narrow return component embeds into the
enlarged marked return. Recurrence in that closure implies the entire
orbit lies in the OPEN enlarged return source; in particular it is not
merely trapped on its own boundary. -/
theorem actual_closed_marked_component_traps_survivors {d n : ℕ} {c q a : ℂ}
    (hd:2≤d) {A B H : ℝ} {V : Set ℂ} (hVo : IsOpen V) (hqV : q∈V)
    (hFix : (criticalIter d c)^[n] q=q)
    (hRV : sectorBelow hd c A B H q⊆V)
    (hNest : closure (backwardSource d c n 0 V q)⊆V)
    (hContact : q∈closure (connectedComponentIn (((criticalIter d c)^[n]) ⁻¹'
      sectorBelow hd c A B H q) a))
    (hOrbit : ∀ j : ℕ,(((criticalIter d c)^[n])^[j]) c∈
      closure (connectedComponentIn (((criticalIter d c)^[n]) ⁻¹'
        sectorBelow hd c A B H q) a)) :
    connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) c=backwardSource d c n 0 V q ∧
    (∀j : ℕ, (((criticalIter d c)^[n])^[j]) c∈
      connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) c) ∧
    ∀ z:ℂ, (∀j:ℕ,(((criticalIter d c)^[n])^[j]) z∈
      closure (connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' sectorBelow hd c A B H q) a)) →
      ∀j:ℕ,(((criticalIter d c)^[n])^[j]) z∈
        connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) c := by
  let F := (criticalIter d c)^[n]
  let W := connectedComponentIn (F ⁻¹' sectorBelow hd c A B H q) a
  let U := connectedComponentIn (F ⁻¹' V) q
  have hUeq : backwardSource d c n 0 V q=U := by
    simp only [backwardSource,Nat.sub_zero,iterate_zero,id_eq,F,U]
  have hWsub : W⊆F ⁻¹' V := by
    intro z hz
    exact hRV (show z∈F ⁻¹' sectorBelow hd c A B H q from connectedComponentIn_subset _ _ hz)
  have hIns : insert q W⊆F ⁻¹' V := by
    intro z hz
    rcases mem_insert_iff.1 hz with hzq|hz
    · subst z
      change (criticalIter d c)^[n] q∈V
      rw [hFix]
      exact hqV
    · exact hWsub hz
  have hPre : IsPreconnected (insert q W) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert q W) (by
      intro z hz
      rcases mem_insert_iff.1 hz with rfl|hz
      · exact hContact
      · exact subset_closure hz)
  have hWU : W⊆U :=
    (subset_insert q W).trans (hPre.subset_connectedComponentIn (mem_insert q W) hIns)
  have hCl : closure W⊆closure U := closure_mono hWU
  rw [hUeq] at hNest
  have hO : IsOpen (F ⁻¹' V) := hVo.preimage (return_continuous d c n)
  have hInside (z:ℂ) (hz:∀j:ℕ,F^[j] z∈closure W) : ∀ j : ℕ,F^[j] z∈U := by
    intro j
    have hj := hCl (hz j)
    have hNext : F (F^[j] z)∈V := by
      rw [← iterate_succ_apply' F j z]
      exact hNest (hCl (hz (j+1)))
    have hG : IsClosed (F ⁻¹' V)ᶜ := hO.isClosed_compl
    have hSep := CutTopology.closure_comp hG q
    rw [compl_compl] at hSep
    rcases hSep hj with h|h
    · exact h
    · exact False.elim (h hNext)
  have hcU : c∈U := by simpa using hInside c hOrbit 0
  have hEq : U=connectedComponentIn (F ⁻¹' V) c := connectedComponentIn_eq hcU
  refine ⟨hEq.symm.trans hUeq.symm,?_,?_⟩
  · intro j
    exact hEq ▸ hInside c hOrbit j
  · intro z hz j
    exact hEq ▸ hInside z hz j

/-- Orbit-only actual characteristic renormalization criterion. The
narrow component is the actual component at c of the genuine
characteristic ray/equipotential return preimage. Its marked contact
and orbit recurrence in the closed component suffice: the genuine
critical-zero return, actual critical-value phase, connectedness,
noncut of the physical marker and physical characteristic-side
incidence are conclusions. -/
theorem actual_characteristic_return_from_marked_orbit_with_survivors {d n : ℕ}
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
        closure (connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' sectorBelow hd c A B H q) a)) →
          z∈criticalIter d c '' littleFill L) := by
  let f := criticalIter d c
  let F := f^[n]
  obtain ⟨V,hVo,hVc,hVb,hVf,hqV,hcV,hRV,hCap,hEarlier,hNest,hTail⟩ :=
    actual_characteristic_raw_return hd hn hc hAB hB1 hH hA hB hAP hAM hFix hRep hcU hEx hAvoid
  have hFq : F q=q := hFix
  obtain ⟨hEq,hOrb,hSurv⟩ := actual_closed_marked_component_traps_survivors hd hVo hqV hFq hRV hNest hContact hOrbit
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
  exact ⟨L,hLsub,hLVc,hLVb,hLVf,hSkip,h0,hqK,hcK,hC,hNC,hInc,hExact,hSurvivor⟩

end GeneralMultibrot.ActualNarrowCopyReturn

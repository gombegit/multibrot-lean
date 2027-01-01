/-
Actual characteristic raw return with the EXACT little fill of an
existing genuine marked renormalization. Noncut of its specified
critical-value-phase vertex selects the true characteristic sector.
The raw construction and harmonic/degree comparison then prove that
the new full return restriction has precisely the old filled set.
-/
module
public import GeneralMultibrot.ActualLittleFillCanonicalEquality
public import GeneralMultibrot.ActualCharacteristicTrap
public import GeneralMultibrot.ActualLittleSectorIncidence
@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualLittleFillCanonicalEquality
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
namespace GeneralMultibrot.ActualCharacteristicExactFill
set_option maxHeartbeats 2000000

/-- Every actual marked existing critical return with its specified
noncut critical-value-phase vertex on an actual repelling
characteristic portrait admits the canonical raw restriction with
precisely the original little fill. -/
theorem actual_characteristic_return_preserves_little_fill {d n : ℕ}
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
    (Lold : LittleReturn d c n)
    (hOldU : Lold.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' Lold.V) 0)
    (hOldVc : IsPreconnected Lold.V) (hOldVb : Bornology.IsBounded Lold.V)
    (hOldVf : IsPreconnected Lold.Vᶜ)
    (hOldSkip : ∀ z∈Lold.U,∀ i:ℕ,0 < i → i < n → (criticalIter d c)^[i] z≠0)
    (hOld0 : (0:ℂ)∈littleFill Lold)
    (hqK1 : q∈criticalIter d c '' littleFill Lold)
    (hNoncut : IsPreconnected ((criticalIter d c '' littleFill Lold) \ {q})) :
    ∃ V : Set ℂ,∃ L : LittleReturn d c n,
      L.V=(criticalIter d c) ⁻¹' V ∧
      L.U=(criticalIter d c) ⁻¹' backwardSource d c n 0 V q ∧
      L.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L.V) 0 ∧
      Bornology.IsBounded L.V ∧ IsPreconnected L.V ∧ IsPreconnected L.Vᶜ ∧
      (∀ z∈L.U,∀ i:ℕ,0 < i → i < n → (criticalIter d c)^[i] z≠0) ∧
      littleFill L=littleFill Lold := by
  let f := criticalIter d c
  let F := f^[n]
  let K₀ := littleFill Lold
  let K₁ := f '' K₀
  have hf : Continuous f := by dsimp [f]; unfold criticalIter; fun_prop
  have hK₀c := (actual_littleFill_connected hd hn Lold hOldU hOldVb hOldVf hOldSkip hOld0).isPreconnected
  have hK₁c : IsPreconnected K₁ := hK₀c.image _ hf.continuousOn
  have h0c : f 0=c := PolynomialCovering.criticalIter_zero (by omega : 0<d) c
  have hcK₁ : c∈K₁ := ⟨0,hOld0,h0c⟩
  have hK₀K : K₀⊆filledJuliaSet d c := by
    intro z hz
    exact littleCycle_subset_filled hn Lold
      (mem_littleCycle.2 ⟨0,hn,z,hz,by simp⟩)
  have hK₁K : K₁⊆filledJuliaSet d c := by
    rintro _ ⟨z,hz,rfl⟩
    have hzK : z∈f ⁻¹' filledJuliaSet d c := by
      change z∈criticalIter d c ⁻¹' filledJuliaSet d c
      rw [preimage_filledJuliaSet hd]
      exact hK₀K hz
    exact hzK
  have hInv : MapsTo F K₁ K₁ := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨F z,littleFill_return_invariant Lold hz,?_⟩
    change f (f^[n] z)=f^[n] (f z)
    rw [← iterate_succ_apply' f n z,iterate_succ_apply]
  have hAL : Tendsto (fun u=>physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 q) := by
    simp only [physicalStrip_eq_angle_ray]; exact hA
  have hBL : Tendsto (fun u=>physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 q) := by
    simp only [physicalStrip_eq_angle_ray]; exact hB
  have hKU := actual_little_sector_incidence_of_noncut hd hc hAB hB1 hAL hBL hcU hcK₁ hK₁K hNoncut
  obtain ⟨V,hVo,hVc,hVb,hVf,hqV,hcV,hRV,hCap,hEarlier,hNest,hTail⟩ :=
    actual_characteristic_raw_return hd hn hc hAB hB1 hH hA hB hAP hAM hFix hRep hcU hEx hAvoid
  obtain ⟨hK₁W,hEq,hOrb⟩ := actual_connected_little_sector_trapped hd hc hH hAL hBL
    hK₁c hqK1 hcK₁ hKU hK₁K hInv hqV hRV
  rw [← hEq] at hNest hTail
  obtain ⟨L,hLV,hLU,hLsub,hLVb,hLVf,h0,hSkip,_⟩ :=
    actual_pull_zero_return hd c hn hVo hVc hVb hVf hcV hNest hTail hOrb
  have hLU' : L.U=f ⁻¹' backwardSource d c n 0 V q := by
    rw [hLU,hEq]
  have hOldSub : littleFill Lold⊆L.U := by
    intro z hz
    rw [hLU']
    exact hK₁W ⟨z,hz,rfl⟩
  have hLVc : IsPreconnected L.V := by
    rw [hLV]
    exact critical_preimage_connected hd c hVo hVc hcV
  have hFillEq := actual_little_fill_eq_from_containment hd hn Lold L
    hOldU hLsub hOldVc hLVc hOldVb hLVb hOldVf hLVf hOldSkip hSkip hOld0 hOldSub
  exact ⟨V,L,hLV,hLU',hLsub,hLVb,hLVc,hLVf,hSkip,hFillEq⟩

end GeneralMultibrot.ActualCharacteristicExactFill

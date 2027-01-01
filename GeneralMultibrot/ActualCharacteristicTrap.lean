/-
Actual marked little-set trapping and pullback to critical zero. This
explicitly separates known connected invariant little-set incidence
from raw geometry: no arbitrary characteristic portrait is asserted
to be renormalizable.
-/
module
public import GeneralMultibrot.ActualRawReturnGeometry
public import GeneralMultibrot.ActualCriticalValuePullZero
@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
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
namespace GeneralMultibrot.ActualCharacteristicTrap
set_option maxHeartbeats 1000000

/-- A genuine connected invariant little set on the closed characteristic
sector is contained in the actual critical-value backward source. -/
theorem actual_connected_little_sector_trapped {d n : ℕ} (hd : 2≤d)
    {c q : ℂ} (hc : c∈multibrotSet d) {A B H : ℝ} (hH : 0<H)
    (hlandA : Tendsto (fun u=>physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u=>physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 q))
    {K V : Set ℂ} (hK : IsPreconnected K) (hqK : q∈K) (hcK : c∈K)
    (hKU : K⊆closure (connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
      (physicalStrip hd c (1,(A+B)/2)))) (hKK : K⊆filledJuliaSet d c)
    (hInv : MapsTo ((criticalIter d c)^[n]) K K)
    (hqV : q∈V) (hRV : sectorBelow hd c A B H q⊆V) :
    K⊆backwardSource d c n 0 V q ∧
    connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) c=backwardSource d c n 0 V q ∧
    ∀ j : ℕ,(((criticalIter d c)^[n])^[j]) c∈
      connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) c := by
  let F := (criticalIter d c)^[n]
  let U := connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
      (physicalStrip hd c (1,(A+B)/2))
  have hLine := actual_closed_pair_line hd hc hlandA hlandB
  have hKV : K⊆V := by
    intro z hz
    rcases CutTopology.closure_comp hLine.1 _ (hKU hz) with hzU|hzG
    · apply hRV
      refine ⟨hzU,?_⟩
      change greenPotential d c z<H
      rw [greenPotential_zero_of_mem_filled hd (hKK hz)]
      exact hH
    · have he : z∈({q}:Set ℂ) := hLine.2 ▸ (⟨hKK hz,hzG⟩ : z∈filledJuliaSet d c ∩ (actualClosedRay hd c A q ∪ actualClosedRay hd c B q))
      have he' : z=q := he
      exact he'.symm ▸ hqV
  have hKF : K⊆F ⁻¹' V := fun z hz=>hKV (hInv hz)
  have hKW : K⊆connectedComponentIn (F ⁻¹' V) q := hK.subset_connectedComponentIn hqK hKF
  have hcW := hKW hcK
  have hEq := connectedComponentIn_eq hcW
  have hBwd : backwardSource d c n 0 V q=connectedComponentIn (F ⁻¹' V) q := by
    simp only [backwardSource,Nat.sub_zero,iterate_zero,id_eq,F]
  have hOrbit (j : ℕ) : F^[j] c∈K := (hInv.iterate j) hcK
  rw [hBwd]
  exact ⟨hKW,hEq.symm,fun j=>hEq ▸ hKW (hOrbit j)⟩

/-- Actual polynomial-like critical-zero return if the marked connected
invariant little set incidence is supplied by a renormalization. All
marked raw geometric nesting, actual degree, fullness, and earlier-phase
noncritical conditions are then proved by the existing constructions. -/
theorem actual_characteristic_return_from_connected_little_set {d n : ℕ}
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
    {K : Set ℂ} (hK : IsPreconnected K) (hqK : q∈K) (hcK : c∈K)
    (hKU : K⊆closure (connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
      (physicalStrip hd c (1,(A+B)/2)))) (hKK : K⊆filledJuliaSet d c)
    (hInv : MapsTo ((criticalIter d c)^[n]) K K) :
    ∃ L : LittleReturn d c n,Bornology.IsBounded L.V ∧ IsPreconnected L.Vᶜ ∧
      (0:ℂ)∈littleFill L ∧
      L.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L.V) 0 ∧
      (∀ z∈L.U,∀ i : ℕ,0 < i → i < n → (criticalIter d c)^[i] z≠0) := by
  obtain ⟨V,hVo,hVc,hVb,hVf,hqV,hcV,hRV,hCap,hEarlier,hNest,hTail⟩ :=
    actual_characteristic_raw_return hd hn hc hAB hB1 hH hA hB hAP hAM hFix hRep hcU hEx hAvoid
  have hAL : Tendsto (fun u=>physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 q) := by
    simp only [physicalStrip_eq_angle_ray]; exact hA
  have hBL : Tendsto (fun u=>physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 q) := by
    simp only [physicalStrip_eq_angle_ray]; exact hB
  obtain ⟨hKW,hEq,hOrb⟩ := actual_connected_little_sector_trapped hd hc hH hAL hBL
    hK hqK hcK hKU hKK hInv hqV hRV
  rw [← hEq] at hNest hTail
  obtain ⟨L,_,_,hLsub,hLVb,hLVf,h0,hSkip,_⟩ :=
    actual_pull_zero_return hd c hn hVo hVc hVb hVf hcV hNest hTail hOrb
  exact ⟨L,hLVb,hLVf,h0,hLsub,hSkip⟩

end GeneralMultibrot.ActualCharacteristicTrap

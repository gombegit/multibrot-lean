/-
Private general-degree Multibrot. Genuine satellite return from every
q-return of the critical VALUE remaining in the fixed dividing
portrait's characteristic gap. No invariant little set is assumed.
-/
module
public import GeneralMultibrot.ActualCharacteristicValueRecurrence
public import GeneralMultibrot.ActualCharacteristicSectorCore

@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualCharacteristicOrbitReturn
open GeneralMultibrot.ActualCharacteristicValueRecurrence
open GeneralMultibrot.ActualCharacteristicSectorCore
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
noncomputable section

namespace GeneralMultibrot.ActualFixedSatelliteOrbitCriterion
set_option maxHeartbeats 1400000

theorem actual_fixed_satellite_return_from_value_recurrence {d q:ℕ} (hd:2≤d) (hq:2≤q)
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
      (criticalIter d c '' littleFill L)⊆closure (gapSector hd c b A B) := by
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
  exact actual_characteristic_return_from_closed_orbit hd (by omega) hc hG.2.2.1 hB1 hH hG.1 hG.2.1
    hAP hAM (hAll q) hRepQ hcS hEx hAvoid hbW (fun j=>subset_closure (hOW j))

/-- At the FIRST departure from the characteristic-value itinerary,
the corresponding q-return of zero is still in the critical depth-zero
sector but not in its depth-one critical source. This is the real Z¹
alternative, not failure of the weaker depth-zero recurrence. -/
theorem actual_first_value_escape_in_critical_depth_zero {d q:ℕ} (hd:2≤d) (hq:2≤q)
    {c b:ℂ} (hc:c∈multibrotSet d) (hFix:criticalIter d c b=b)
    (hRep:1<‖cycleMultiplier d c b 1‖)
    {A B H:ℝ} (hH:0<H) (hG:NextGap (landingAngles d hd c b) A B)
    (hB1:B<A+1) (hcS:c∈gapSector hd c b A B)
    (hAP:(phaseAngle A)^(d^q)=phaseAngle A)
    (hAM:∀ k:ℕ, 0<k→(phaseAngle A)^(d^k)=phaseAngle A→q≤k)
    (hNo:¬∀j:ℕ,((criticalIter d c)^[q])^[j] c∈gapSector hd c b A B) :
    ∃ C D:ℝ,NextGap (landingAngles d hd c b) C D ∧ D<C+1 ∧
      (0:ℂ)∈gapSector hd c b C D ∧
      (phaseAngle C)^d=phaseAngle A ∧ (phaseAngle D)^d=phaseAngle B ∧
      ∃ k:ℕ,
        (∀j≤k,((criticalIter d c)^[q])^[j] c∈gapSector hd c b A B) ∧
        ((criticalIter d c)^[q])^[k+1] c∉gapSector hd c b A B ∧
        (criticalIter d c)^[q*(k+1)] 0∈gapSector hd c b C D ∧
        (criticalIter d c)^[q*(k+1)] 0∉
          ((criticalIter d c) ⁻¹' sectorBelow hd c A B H b) := by
  classical
  let f := criticalIter d c
  let F := f^[q]
  let S := gapSector hd c b A B
  have he : ∃ j:ℕ,F^[j] c∉S:=not_forall.mp hNo
  let l:=Nat.find he
  have hFail:F^[l] c∉S:=Nat.find_spec he
  have hEarlier:∀ j<l,F^[j] c∈S:=by
    intro j hj
    by_contra h
    exact (not_le_of_gt hj) (Nat.find_min' he h)
  have hl:0<l:=by
    by_contra! h
    have h0:l=0:=by omega
    have e:=hFail
    rw [h0,iterate_zero,id_eq] at e
    exact e hcS
  let k:=l-1
  have hk:k+1=l:=by dsimp [k];omega
  have hPrev:F^[k] c∈S:=hEarlier k (by omega)
  obtain ⟨C,D,hCrit,hD1,h0,hCP,hDP,hGbij⟩:=
    actual_characteristic_to_critical_bijective hd hq hc hFix hRep hG hB1 hcS hAP hAM
  have hEq:(f^[q-1]) (F^[k] c)=f^[q*(k+1)] 0:=by
    have h0c:f 0=c:=PolynomialCovering.criticalIter_zero (by omega:0<d) c
    rw [←h0c,show F^[k]=f^[q*k] by rw [iterate_mul]]
    rw [←iterate_add_apply,←iterate_succ_apply]
    congr 1
    rw [Nat.mul_succ]; omega
  have hz:f^[q*(k+1)] 0∈gapSector hd c b C D:=hEq ▸ hGbij.mapsTo hPrev
  have hNext:f (f^[q*(k+1)] 0)=F^[k+1] c:=by
    rw [show F^[k+1]=f^[q*(k+1)] by rw [iterate_mul]]
    have h0c:f 0=c:=PolynomialCovering.criticalIter_zero (by omega:0<d) c
    rw [←h0c,←iterate_succ_apply f (q*(k+1)),iterate_succ_apply']
  refine ⟨C,D,hCrit,hD1,h0,hCP,hDP,k,fun j hj=>hEarlier j (by omega),?_,hz,?_⟩
  · rwa [hk]
  · intro h
    change f (f^[q*(k+1)] 0)∈sectorBelow hd c A B H b at h
    rw [hNext,hk] at h
    exact hFail h.1

/-- Exact equivalence with membership of every q-return of zero in
the DEPTH-ONE critical component. The depth-one component is the full
preimage of the actual characteristic-value sector (with its cap). -/
theorem actual_depth_one_critical_membership_iff_value_sector {d q:ℕ} (hd:2≤d)
    {c b:ℂ} (hc:c∈multibrotSet d) {A B H:ℝ} (hH:0<H)
    (hG:NextGap (landingAngles d hd c b) A B) (hB1:B<A+1)
    (hcS:c∈gapSector hd c b A B) (j:ℕ) :
    ((criticalIter d c)^[q*j]) 0∈connectedComponentIn ((criticalIter d c) ⁻¹'
      sectorBelow hd c A B H b) 0 ↔
    ((criticalIter d c)^[q])^[j] c∈gapSector hd c b A B := by
  let f:=criticalIter d c
  let R:=sectorBelow hd c A B H b
  let T:=f ⁻¹' R
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b):=by
    simp only [physicalStrip_eq_angle_ray];exact hG.1
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b):=by
    simp only [physicalStrip_eq_angle_ray];exact hG.2.1
  obtain ⟨hSo,_,_,_,_,_⟩:=dynamical_ray_pair_two_components hd hc hG.2.2.1 hB1 hAL hBL
  have hGreen:Continuous (fun z=>greenPotential d c z):=
    (continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  have hRo:IsOpen R:=hSo.inter (isOpen_lt hGreen continuous_const)
  have hRc:IsPreconnected R:=actual_truncated_left_sector_preconnected hd hc hG.2.2.1 hB1 hH hAL hBL
  have h0c:f 0=c:=PolynomialCovering.criticalIter_zero (by omega:0<d) c
  have hKmap:MapsTo f (filledJuliaSet d c) (filledJuliaSet d c):=by
    intro z hz
    rw [←preimage_filledJuliaSet hd c] at hz
    exact hz
  have hK0:(0:ℂ)∈filledJuliaSet d c:=(mem_multibrotSet_iff_zero_mem_filled d c).mp hc
  have hcK:c∈filledJuliaSet d c:=h0c ▸ hKmap hK0
  have hcR:c∈R:=⟨hcS,by change greenPotential d c c<H;rw [greenPotential_zero_of_mem_filled hd hcK];exact hH⟩
  have hTc:IsPreconnected T:=critical_preimage_connected hd c hRo hRc hcR
  have h0T:(0:ℂ)∈T:=by change f 0∈R;rwa [h0c]
  have hComp:connectedComponentIn T 0=T:=
    subset_antisymm (connectedComponentIn_subset _ _) (hTc.subset_connectedComponentIn h0T subset_rfl)
  have hEq:f (f^[q*j] 0)=(f^[q])^[j] c:=by
    rw [show (f^[q])^[j]=f^[q*j] by rw [iterate_mul],←h0c,←iterate_succ_apply f (q*j),iterate_succ_apply']
  have hK:(f^[q])^[j] c∈filledJuliaSet d c:=((hKmap.iterate q).iterate j) hcK
  change f^[q*j] 0∈connectedComponentIn T 0↔(f^[q])^[j] c∈gapSector hd c b A B
  rw [hComp]
  change f (f^[q*j] 0)∈R↔(f^[q])^[j] c∈gapSector hd c b A B
  rw [hEq]
  constructor
  · exact fun h=>h.1
  · intro h
    exact ⟨h,by change greenPotential d c ((f^[q])^[j] c)<H;rw [greenPotential_zero_of_mem_filled hd hK];exact hH⟩

end GeneralMultibrot.ActualFixedSatelliteOrbitCriterion

/-
Private general-degree Multibrot. A fixed dividing portrait admits a
genuine characteristic-to-critical chain of q−1 univalent sector
maps. If every q-return of the critical VALUE is in the characteristic
sector, the orbit belongs to one actual marked narrow return component.
The weaker zero-gap itinerary alone is deliberately not claimed.
-/
module
public import GeneralMultibrot.ActualFixedSatelliteOrbitCriterion
public import GeneralMultibrot.ActualCharacteristicOrbitSurvivors

@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualCharacteristicOrbitReturn
open GeneralMultibrot.ActualCharacteristicOrbitSurvivors
open GeneralMultibrot.ActualCharacteristicValueRecurrence
open GeneralMultibrot.ActualCharacteristicSectorCore
open GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.ActualFixedSatelliteOrbitCriterion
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

namespace GeneralMultibrot.ActualFixedSatelliteSurvivors
set_option maxHeartbeats 2200000

theorem actual_fixed_characteristic_returns_in_same_component {d q:ℕ} (hd:2≤d) (hq:2≤q)
    {c b:ℂ} (hc:c∈multibrotSet d) (hFix:criticalIter d c b=b)
    (hRep:1<‖cycleMultiplier d c b 1‖)
    {A B H:ℝ} (hH:0<H) (hG:NextGap (landingAngles d hd c b) A B)
    (hB1:B<A+1)
    (hAP:(phaseAngle A)^(d^q)=phaseAngle A)
    (hAM:∀ k:ℕ, 0<k→(phaseAngle A)^(d^k)=phaseAngle A→q≤k)
    (hOrb:∀j:ℕ,((criticalIter d c)^[q])^[j] c∈gapSector hd c b A B) :
    let W:=connectedComponentIn (((criticalIter d c)^[q]) ⁻¹' sectorBelow hd c A B H b) c
    gapSector hd c b A B ∩ (((criticalIter d c)^[q]) ⁻¹' sectorBelow hd c A B H b)⊆W := by
  let f:=criticalIter d c
  let F:=f^[q]
  let G:=f^[q-1]
  let S:=gapSector hd c b A B
  let R:=sectorBelow hd c A B H b
  let T:=f ⁻¹' R
  let W0:=S∩F ⁻¹' R
  let W:=connectedComponentIn (F ⁻¹' R) c
  have hcS:c∈S:=by simpa using hOrb 0
  obtain ⟨C,D,hCrit,hD1,h0,hCP,hDP,hGbij⟩:=
    actual_characteristic_to_critical_bijective hd hq hc hFix hRep hG hB1 hcS hAP hAM
  obtain ⟨hTc,hTsub⟩:=actual_narrow_value_preimage_in_critical hd hc hFix hH hG hB1 hcS hCrit hD1 h0 hCP hDP
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 b):=by
    simp only [physicalStrip_eq_angle_ray];exact hG.1
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 b):=by
    simp only [physicalStrip_eq_angle_ray];exact hG.2.1
  obtain ⟨hSo,_,_,_,hES,_⟩:=dynamical_ray_pair_two_components hd hc hG.2.2.1 hB1 hAL hBL
  let g:S→ℂ:=G ∘ Subtype.val
  have hgi:Injective g:=fun x y h=>Subtype.ext (hGbij.injOn x.2 y.2 h)
  have hgo:IsOpenMap g:=(iterate_isOpenMap hd c (q-1)).comp hSo.isOpenMap_subtype_val
  have hRg:T⊆range g:=by
    intro y hy
    obtain ⟨x,hx,he⟩:=hGbij.surjOn (hTsub hy)
    exact ⟨⟨x,hx⟩,he⟩
  have hComp (z:ℂ):f (G z)=F z:=by
    change f (f^[q-1] z)=f^[q] z
    rw [←iterate_succ_apply' f (q-1) z,show (q-1).succ=q by omega]
  have hIm:(Subtype.val : S→ℂ) '' (g ⁻¹' T)=W0:=by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨x.2,?_⟩
      change F x∈R
      rw [←hComp]
      exact hx
    · rintro ⟨hz,hzF⟩
      refine ⟨⟨z,hz⟩,?_,rfl⟩
      change f (G z)∈R
      rw [hComp]
      exact hzF
  have hWc:IsPreconnected W0:=hIm ▸ ((hTc.preimage_of_isOpenMap hgi hgo hRg).image _ continuous_subtype_val.continuousOn)
  have hKmap:MapsTo f (filledJuliaSet d c) (filledJuliaSet d c):=by
    intro z hz
    rw [←preimage_filledJuliaSet hd c] at hz
    exact hz
  have hK0:(0:ℂ)∈filledJuliaSet d c:=(mem_multibrotSet_iff_zero_mem_filled d c).mp hc
  have hcK:c∈filledJuliaSet d c:=by
    have e:=hKmap hK0
    change criticalIter d c 0∈filledJuliaSet d c at e
    rwa [PolynomialCovering.criticalIter_zero (by omega:0<d)] at e
  have hK:∀j:ℕ,F^[j] c∈filledJuliaSet d c:=fun j=>((hKmap.iterate q).iterate j) hcK
  have hOrbW0:∀j:ℕ,F^[j] c∈W0:=by
    intro j
    refine ⟨hOrb j,?_⟩
    change F (F^[j] c)∈R
    rw [←iterate_succ_apply' F j c]
    exact ⟨hOrb (j+1),by change greenPotential d c (F^[j+1] c)<H;rw [greenPotential_zero_of_mem_filled hd (hK (j+1))];exact hH⟩
  have hcW0:c∈W0:=by simpa using hOrbW0 0
  have hW:W0⊆W:=hWc.subset_connectedComponentIn hcW0 inter_subset_right
  exact hW

theorem actual_fixed_satellite_return_with_value_survivors {d q:ℕ} (hd:2≤d) (hq:2≤q)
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
         z∈criticalIter d c '' littleFill L) := by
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
  obtain ⟨L,hLsub,hLVc,hLVb,hLVf,hSkip,h0,hbK,hcK,hC,hNC,hInc,hExact,hSurv⟩:=
    actual_characteristic_return_from_closed_orbit_with_survivors hd (by omega) hc hG.2.2.1 hB1 hH hG.1 hG.2.1
      hAP hAM (hAll q) hRepQ hcS hEx hAvoid hbW (fun j=>subset_closure (hOW j))
  have hW0:=actual_fixed_characteristic_returns_in_same_component hd hq hc hFix hRep hH hG hB1 hAP hAM hOrb
  refine ⟨L,hLsub,hLVc,hLVb,hLVf,hSkip,h0,hbK,hcK,hC,hNC,hInc,hExact,?_⟩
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

end GeneralMultibrot.ActualFixedSatelliteSurvivors

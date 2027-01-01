/-
Private general-degree Multibrot. Actual global characteristic mark
and complete raw strip family for EVERY residue of any genuine
satellite LittleReturn at a repelling infinite-orbit parameter.
The global characteristic vertex necessarily belongs the true
critical-value little phase: otherwise this connected phase, which
contains c and a dividing orbit point, would be wholly inside the
characteristic sector, contrary to exact orbit-ray exclusion.
-/
module
public import GeneralMultibrot.ActualCompleteRawStrip
public import GeneralMultibrot.ActualHybridMarkedAccess
public import GeneralMultibrot.ActualCharacteristicSector
public import GeneralMultibrot.RepellingLandingMotion

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualCompleteRawStrip GeneralMultibrot.ActualHybridMarkedAccess
open GeneralMultibrot.ActualCharacteristicSector GeneralMultibrot.ActualLittleSectorIncidence
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualLittleConnected GeneralMultibrot.ActualRawSectorTarget
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualCFreeGapPullback
noncomputable section
namespace GeneralMultibrot.ActualRepellingInfiniteRawSatelliteMarks
set_option maxHeartbeats 2200000

/-- Any global characteristic pair on the same true satellite dividing
orbit has its marked vertex in the actual critical-value little phase,
provided that the pair's characteristic sector contains the critical
value and excludes the entire dividing orbit. No symbolic tuning. -/
theorem actual_global_characteristic_mark_in_little_value_phase {d p N:ℕ} (hd:2≤d)
    {c b:ℂ} (hc:c∈multibrotSet d) (hPer:ExactPeriodicPoint d c b p) (hN:0<N)
    (L:LittleReturn d c N)
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[N]) ⁻¹' L.V) 0)
    (hVb:Bornology.IsBounded L.V) (hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀z∈L.U,∀i:ℕ, 0 < i → i < N →(criticalIter d c)^[i] z≠0)
    (h0:(0:ℂ)∈littleFill L) (hb:b∈littleFill L)
    {j:ℕ} (hj:j<p) {A B:ℝ}
    (hA:A∈landingAngles d hd c (orbitPoint d c b j))
    (hB:B∈landingAngles d hd c (orbitPoint d c b j))
    (hcS:c∈gapSector hd c (orbitPoint d c b j) A B)
    (hNo:∀k:ℕ,orbitPoint d c (orbitPoint d c b j) k∉gapSector hd c (orbitPoint d c b j) A B) :
    orbitPoint d c b j∈criticalIter d c '' littleFill L := by
  let f:=criticalIter d c
  let y:=orbitPoint d c b j
  let K:=littleFill L
  let K1:=f '' K
  let G:=actualClosedRay hd c A y∪actualClosedRay hd c B y
  let S:=gapSector hd c y A B
  have hKc:= (actual_littleFill_connected hd hN L hU hVb hVf hSkip h0).isPreconnected
  have hf:Continuous f:=return_continuous d c 1
  have hK1c:IsPreconnected K1:=hKc.image _ hf.continuousOn
  have hK:K⊆filledJuliaSet d c:=by
    intro z hz
    exact littleCycle_subset_filled hN L (mem_littleCycle.2 ⟨0,hN,z,hz,rfl⟩)
  have hK1:K1⊆filledJuliaSet d c:=by
    rintro _ ⟨z,hz,rfl⟩
    have e:=hK hz
    rw [←preimage_filledJuliaSet hd c] at e
    exact e
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 y):=by
    simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 y):=by
    simp only [physicalStrip_eq_angle_ray];exact hB
  have hLine:=actual_closed_pair_line hd hc hAL hBL
  have h0c:f 0=c:=criticalIter_zero (by omega:0<d) c
  have hcK1:c∈K1:=⟨0,h0,h0c⟩
  have hfbK1:f b∈K1:=mem_image_of_mem f hb
  have hShift:orbitPoint d c y (p+1-j)=f b:=by
    change f^[p+1-j] (f^[j] b)=f b
    rw [←iterate_add_apply,show p+1-j+j=p+1 by omega,iterate_succ_apply']
    rw [show f^[p] b=b from hPer.periodic.2]
  change y∈K1
  by_contra h
  have hSub:K1⊆Gᶜ:=by
    intro z hz hzG
    have he:z∈({y}:Set ℂ):=hLine.2 ▸ (⟨hK1 hz,hzG⟩:z∈filledJuliaSet d c∩G)
    exact h ((mem_singleton_iff.1 he) ▸ hz)
  have hS:K1⊆S:=by
    have e:=hK1c.subset_connectedComponentIn hcK1 hSub
    have he:S=connectedComponentIn Gᶜ c:=connectedComponentIn_eq hcS
    exact he.symm ▸ e
  exact hNo (p+1-j) (hShift.symm ▸ hS hfbK1)

/-- Complete actual global marked strip family at a genuine satellite
child of period p*q, using only the true actual dividing orbit and
its actual exact phase period. All raw source basepoints are specified
actual critical orbit iterates; marked noncut, target recurrence and
regularity are proved. -/
theorem actual_repelling_infinite_satellite_raw_strips {d p q:ℕ} (hd:2≤d) (hq:2≤q)
    {c b:ℂ} (hc:c∈RepellingInfinite d) (hPer:ExactPeriodicPoint d c b p)
    (hRep:1<‖cycleMultiplier d c b p‖)
    (L:LittleReturn d c (p*q))
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[p*q]) ⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V) (hVb:Bornology.IsBounded L.V) (hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀z∈L.U,∀i:ℕ, 0 < i → i < p*q →(criticalIter d c)^[i] z≠0)
    (h0:(0:ℂ)∈littleFill L) (hb:b∈littleFill L)
    {θ θ':ℝ} (hθ:θ∈landingAngles d hd c b) (hθ':θ'∈landingAngles d hd c b)
    (hNe:phaseAngle θ≠phaseAngle θ')
    (hθP:(phaseAngle θ)^(d^(p*q))=phaseAngle θ)
    (hθM:∀k:ℕ,0<k→(phaseAngle θ)^(d^k)=phaseAngle θ→p*q≤k) :
    ∃ j<p,∃ A B:ℝ,A<B∧B<A+1∧
    let y:=orbitPoint d c b j
    A∈landingAngles d hd c y∧B∈landingAngles d hd c y∧
      (phaseAngle A)^(d^(p*q))=phaseAngle A∧(phaseAngle B)^(d^(p*q))=phaseAngle B∧
      (∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→p*q≤k)∧
      y∈criticalIter d c '' littleFill L∧
      c∈gapSector hd c y A B∧
      (∀k:ℕ,∀s∈landingAngles d hd c (orbitPoint d c y k),s∉Ioo A B∧
        Disjoint (actualClosedRay hd c s (orbitPoint d c y k)) (gapSector hd c y A B))∧
      ∀ H>0,∀i<p*q,
        let z:=(criticalIter d c)^[i+1] 0
        let C:=(criticalIter d c)^[i+1] '' littleFill L
        let W:=connectedComponentIn (((criticalIter d c)^[p*q-i]) ⁻¹'
          (sectorBelow hd c A B H y)) z
        ∃ M:MarkedStrip hd c (p*q-i) y A B H C W,
          ∃ r:Fin d,M.x r=(criticalIter d c)^[i] y := by
  have hN:0<p*q:=Nat.mul_pos hPer.1 (by omega)
  obtain ⟨j,hj,A,B,_,_,hAB,hB1,hA,hB,hAP,hBP,hAM,hFix,hRepN,hcS,hMin,hAvoid,hNo⟩:=
    actual_repelling_characteristic_sector hd hc.1 hPer hRep hN hθ hθ' hNe hθP hθM
  let y:=orbitPoint d c b j
  let f:=criticalIter d c
  let K:=littleFill L
  let K1:=f '' K
  have hy:y∈K1:=actual_global_characteristic_mark_in_little_value_phase hd hc.1 hPer hN
    L hU hVb hVf hSkip h0 hb hj hA hB hcS hNo
  have hNC:=actual_marked_phase_noncut_of_actual_return hd hN hc.1 L hU hVc hVb hVf hSkip h0 hy hA hAP
  have h0c:f 0=c:=criticalIter_zero (by omega:0<d) c
  have hcK1:c∈K1:=⟨0,h0,h0c⟩
  have hK:K⊆filledJuliaSet d c:=by
    intro z hz
    exact littleCycle_subset_filled hN L (mem_littleCycle.2 ⟨0,hN,z,hz,rfl⟩)
  have hK1:K1⊆filledJuliaSet d c:=by
    rintro _ ⟨z,hz,rfl⟩
    have e:=hK hz
    rw [←preimage_filledJuliaSet hd c] at e
    exact e
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 y):=by
    simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 y):=by
    simp only [physicalStrip_eq_angle_ray];exact hB
  have hCut:=actual_closed_pair_line hd hc.1 hAL hBL
  have hK1Cl:=actual_little_sector_incidence_of_noncut hd hc.1 hAB hB1 hAL hBL hcS hcK1 hK1 hNC
  have hOpenIn {z:ℂ} (hz:z∈K1) (hzy:z≠y):z∈gapSector hd c y A B:=by
    rcases CutTopology.closure_comp hCut.1 _ (hK1Cl hz) with h|h
    · exact h
    · have e:z∈({y}:Set ℂ):=hCut.2 ▸ (show z∈filledJuliaSet d c∩(actualClosedRay hd c A y∪actualClosedRay hd c B y) from ⟨hK1 hz,h⟩)
      exact (hzy e).elim
  have hNoCrit:∀k:ℕ,criticalOrbit d c k≠y:=critical_orbit_cannot_meet_preperiodic hc (m:=0) hN
    (by simpa only [y,orbitPoint,iterate_zero,id_eq] using hFix)
  have hNext:(f^[p*q+1]) 0∈K1:=by
    rw [iterate_succ_apply']
    exact mem_image_of_mem f (littleFill_return_invariant L h0)
  have hNextNe:f^[p*q+1] 0≠y:=hNoCrit (p*q+1)
  refine ⟨j,hj,A,B,hAB,hB1,hA,hB,hAP,hBP,hAM,hy,hcS,hAvoid,?_⟩
  intro H hH i hi
  have hcV:c∈sectorBelow hd c A B H y:=⟨hcS,by
    change greenPotential d c c<H
    rw [greenPotential_zero_of_mem_filled hd (hK1 hcK1)];exact hH⟩
  have hReg:y∉criticalValueSet d c (p*q-i):=
    not_mem_criticalValueSet_iff.2 (fun k _ _=>(hNoCrit k).symm)
  have haC:f^[i+1] 0∈f^[i+1] '' K:=mem_image_of_mem _ h0
  have ha:f^[p*q-i] (f^[i+1] 0)∈sectorBelow hd c A B H y:=by
    rw [←iterate_add_apply,show p*q-i+(i+1)=p*q+1 by omega]
    refine ⟨hOpenIn hNext hNextNe,?_⟩
    change greenPotential d c (f^[p*q+1] 0)<H
    rw [greenPotential_zero_of_mem_filled hd (hK1 hNext)]
    exact hH
  exact actual_complete_child_raw_strip hd hN hi hc.1 L hU hVc hVb hVf hSkip h0 hy hNC
    hAB hB1 hH hA hB hAP hAM hFix hRepN (fun k t ht=>(hAvoid k t ht).1) (fun k t ht=>(hAvoid k t ht).2)
    hReg hcV haC ha

end GeneralMultibrot.ActualRepellingInfiniteRawSatelliteMarks

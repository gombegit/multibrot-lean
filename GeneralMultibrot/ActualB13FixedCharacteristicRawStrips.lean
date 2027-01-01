/- Preserve the already chosen ORIGINAL Stage characteristic pair
when constructing the complete physical raw strips. The earlier
raw satellite existence theorem could rechoose its characteristic
pair; here all source components and rank vertices use the SAME
A,B,y, actual tracked child fill and original critical sample. -/
module
public import GeneralMultibrot.ActualRepellingInfiniteRawSatelliteMarks
public import GeneralMultibrot.ActualPairedSatelliteState
public import GeneralMultibrot.ActualPhaseANestedRefinement
@[expose] public section
noncomputable section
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
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualPhaseANestedRefinement
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2800000

theorem actual_fixed_characteristic_raw_strips {d n:ℕ}(hd:2≤d)(hn:0<n)
    {c y:ℂ}(hc:c∈RepellingInfinite d)(T:TrackedReturn d hd c n)
    (hFix:orbitPoint d c y n=y)(hyK:y∈criticalIter d c ''littleFill T.L)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hA:A∈landingAngles d hd c y)(hB:B∈landingAngles d hd c y)
    (hAP:(phaseAngle A)^(d^n)=phaseAngle A)
    (hAM:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→n≤k)
    (hChar:c∈gapSector hd c y A B)
    (hEx:∀k:ℕ,∀s∈landingAngles d hd c (orbitPoint d c y k),s∉Ioo A B)
    (hAvoid:∀k:ℕ,∀s∈landingAngles d hd c (orbitPoint d c y k),
      Disjoint (actualClosedRay hd c s (orbitPoint d c y k)) (gapSector hd c y A B))
    (H:ℝ)(hH:0<H)(i:ℕ)(hi:i<n):
    ∃M:MarkedStrip hd c (n-i) y A B H ((criticalIter d c)^[i+1] ''littleFill T.L)
      (rawSource hd c y A B H n i),∃r:Fin d,M.x r=(criticalIter d c)^[i] y:=by
  let f:=criticalIter d c
  let K:=littleFill T.L
  let K1:=f '' K
  have hNC:=actual_marked_phase_noncut_of_actual_return hd hn hc.1 T.L T.hU T.hVc T.hVb T.hVf T.hSkip T.h0 hyK hA hAP
  have h0c:f 0=c:=criticalIter_zero (by omega:0<d) c
  have hcK1:c∈K1:=⟨0,T.h0,h0c⟩
  have hK:K⊆filledJuliaSet d c:=by
    intro z hz
    exact littleCycle_subset_filled hn T.L (mem_littleCycle.2 ⟨0,hn,z,hz,rfl⟩)
  have hK1:K1⊆filledJuliaSet d c:=by
    rintro _ ⟨z,hz,rfl⟩
    have e:=hK hz
    rw[←preimage_filledJuliaSet hd c] at e
    exact e
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>]0) (𝓝 y):=by
    simp only[physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>]0) (𝓝 y):=by
    simp only[physicalStrip_eq_angle_ray];exact hB
  have hLine:=actual_closed_pair_line hd hc.1 hAL hBL
  have hK1Cl:=actual_little_sector_incidence_of_noncut hd hc.1 hAB hB1 hAL hBL hChar hcK1 hK1 hNC
  have hOpenIn {z:ℂ}(hz:z∈K1)(hzy:z≠y):z∈gapSector hd c y A B:=by
    rcases CutTopology.closure_comp hLine.1 _ (hK1Cl hz) with h|h
    · exact h
    · have e:z∈({y}:Set ℂ):=hLine.2 ▸ (show z∈filledJuliaSet d c∩(actualClosedRay hd c A y∪actualClosedRay hd c B y) from ⟨hK1 hz,h⟩)
      exact (hzy e).elim
  have hNoCrit:∀k:ℕ,criticalOrbit d c k≠y:=
    critical_orbit_cannot_meet_preperiodic hc (m:=0) hn (by simpa only[orbitPoint,iterate_zero,id_eq] using hFix)
  have hNext:f^[n+1] 0∈K1:=by
    rw[iterate_succ_apply']
    exact mem_image_of_mem f (littleFill_return_invariant T.L T.h0)
  have hNextNe:f^[n+1] 0≠y:=hNoCrit (n+1)
  have hcV:c∈sectorBelow hd c A B H y:=⟨hChar,by
    change greenPotential d c c<H
    rw[greenPotential_zero_of_mem_filled hd (hK1 hcK1)];exact hH⟩
  have hReg:y∉criticalValueSet d c (n-i):=
    not_mem_criticalValueSet_iff.2 (fun k _ _=>(hNoCrit k).symm)
  have haC:f^[i+1] 0∈f^[i+1] '' K:=mem_image_of_mem _ T.h0
  have ha:f^[n-i] (f^[i+1] 0)∈sectorBelow hd c A B H y:=by
    rw[←iterate_add_apply,show n-i+(i+1)=n+1 by omega]
    refine ⟨hOpenIn hNext hNextNe,?_⟩
    change greenPotential d c (f^[n+1] 0)<H
    rw[greenPotential_zero_of_mem_filled hd (hK1 hNext)]
    exact hH
  simpa only[rawSource] using actual_complete_child_raw_strip hd hn hi hc.1 T.L
    T.hU T.hVc T.hVb T.hVf T.hSkip T.h0 hyK hNC hAB hB1 hH hA hB hAP hAM
    hFix (hc.2.1 y n ⟨hn,hFix⟩) hEx hAvoid hReg hcV haC ha

end GeneralMultibrot.ActualNormalizedFilledEnd

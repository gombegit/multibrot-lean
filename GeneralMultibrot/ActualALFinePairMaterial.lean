/- Actual occupied material on BOTH sides of every arbitrary
pair of global rays at a marked point of an actual complete
fine inverse island. This strengthens the existential
companion statement, as required to compare all global rays
under the SAME hybrid chart. -/
module
public import GeneralMultibrot.ActualFineIslandCompanionPairs
@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualFineIslandCompanionPairs
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualExactPreimageRayPhase
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPositivePhaseAttachment GeneralMultibrot.ActualLandingPhasePeriod
noncomputable section
namespace GeneralMultibrot.ActualALFinePairMaterial
set_option maxHeartbeats 2000000

theorem actual_fine_any_pair_material {d t p:ℕ}(hd:2≤d){c z y:ℂ}
    (hc:c∈RepellingInfinite d)(hPer:ExactPeriodicPoint d c y p)
    {K:Set ℂ}(hK:IsCompact K)(hConn:IsPreconnected K)(hKF:K⊆filledJuliaSet d c)
    (hyK:y∈K)(hz:(criticalIter d c)^[t] z=y)
    (hPair:∀A B:ℝ,A<B→B<A+1→A∈landingAngles d hd c y→B∈landingAngles d hd c y→
      y∈closure (K∩inside hd c y A B)∧y∈closure (K∩outside hd c y A B))
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)(hA:A∈landingAngles d hd c z)(hB:B∈landingAngles d hd c z):
    let C:=connectedComponentIn (((criticalIter d c)^[t])⁻¹' K) z
    z∈closure (C∩inside hd c z A B)∧z∈closure (C∩outside hd c z A B):=by
  let D:ℝ:=(d:ℝ)^t
  have hNo:∀k:ℕ,criticalOrbit d c k≠y:=critical_orbit_cannot_meet_preperiodic hc (m:=0) hPer.1
    (by simpa [orbitPoint] using hPer.periodic.2)
  have hReg:deriv ((criticalIter d c)^[t]) z≠0:=by
    apply iterate_deriv_ne_zero hd c t
    rw[hz];exact not_mem_criticalValueSet_iff.2 (fun k _ _=>(hNo k).symm)
  have hMul:cycleMultiplier d c z t≠0:=by
    intro he
    obtain ⟨i,hi,hei⟩:=(cycleMultiplier_eq_zero_iff hd _ _ _).1 he
    have hpre:orbitPoint d c (orbitPoint d c z t) p=orbitPoint d c z t:=by
      rw[show orbitPoint d c z t=y from hz];exact hPer.periodic.2
    exact preperiodic_orbit_misses_critical hc hPer.1 hpre i hei
  have hA':D*A∈landingAngles d hd c y:=by
    have h:=actual_shifted_angle_lands (k:=t) hd hc.1 hA
    rwa[hz] at h
  have hB':D*B∈landingAngles d hd c y:=by
    have h:=actual_shifted_angle_lands (k:=t) hd hc.1 hB
    rwa[hz] at h
  have hDiff:phaseAngle (D*A)≠phaseAngle (D*B):=by
    intro he
    apply phaseAngle_ne_of_strict_turn hAB hB1
    apply landing_power_injective hd (globalChart d hd) hc.1 hMul (norm_phaseAngle A) (norm_phaseAngle B) hA hB
    rw[←show phaseAngle (D*A)=(phaseAngle A)^(d^t) from by simpa[D,Nat.cast_pow] using phaseAngle_pow A (d^t),
      ←show phaseAngle (D*B)=(phaseAngle B)^(d^t) from by simpa[D,Nat.cast_pow] using phaseAngle_pow B (d^t)]
    exact he
  obtain ⟨k,hk,hk1⟩:=normalize_angle_interval (D*A) (D*B)
  let R:=D*B+(k:ℝ)
  have hR:D*A<R:=lt_of_le_of_ne hk (fun he=>hDiff ((congrArg phaseAngle he).trans (phaseAngle_add_int (D*B) k)))
  have hR':R∈landingAngles d hd c y:=landingAngles_add_int hB' k
  obtain ⟨hU,hW⟩:=hPair (D*A) R hR hk1 hA' hR'
  exact actual_fine_island_pair_two_sided hd hc.1 hK hConn hKF hyK hz hReg hAB hB1 hR hk1
    (phaseAngle_add_int (D*B) k).symm hA hB hA' hR' hU hW

end GeneralMultibrot.ActualALFinePairMaterial

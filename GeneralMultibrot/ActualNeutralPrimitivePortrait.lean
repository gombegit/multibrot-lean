/- Primitive (ray period equals point period) complete portrait.
   General-d version of Mukherjee, Rational Parameter Rays of the
   Multibrot Sets, arXiv:1410.6729 Lemma 2.7. Reuses the exact checked
   physical characteristic-neighbor proof of our satellite theorem;
   a third angle forces the two fixed endpoint phases into one orbit,
   which is impossible. -/
module
public import GeneralMultibrot.ActualPrimitivePortraitTwoPhases
public import GeneralMultibrot.UnboundedNeutralCharacteristic
public import GeneralMultibrot.ActualSatelliteAllPhaseCard
public import GeneralMultibrot.ActualSatellitePortraitTransitive
public import GeneralMultibrot.ActualFullWakeNarrowReturn
public import GeneralMultibrot.ActualNarrowConnectivityChain
public import GeneralMultibrot.ActualCharacteristicParameterWakeGeneral
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.CyclicAdjacentTransitivity
open GeneralMultibrot.ActualCharacteristicAdjacentTransfer GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.DegreeOneCyclicPeriod GeneralMultibrot.ExpandingLiftFiniteFibers
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualCharacteristicSector
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.UnbrokenPeriodicProfile
noncomputable section
open GeneralMultibrot.ActualSatellitePortraitTransitive
open GeneralMultibrot.ActualSatelliteAllPhaseCard GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualCharacteristicGapWidth
open GeneralMultibrot.ActualPrimitivePortraitTwoPhases GeneralMultibrot.UnboundedNeutralCharacteristic
namespace GeneralMultibrot.ActualNeutralPrimitivePortrait
set_option maxHeartbeats 2000000
theorem actual_nonzero_primitive_orbit_phase_count {d p:ℕ}(hd:2 ≤ d)
    {c x:ℂ}(hc:c∈multibrotSet d)(hp:ExactPeriodicPoint d c x p)
    (hμ0:cycleMultiplier d c x p≠0){A B:ℝ}
    (hA:A∈landingAngles d hd c x)(hB:B∈landingAngles d hd c x)(hAB:phaseAngle A≠phaseAngle B)
    (hAP:(phaseAngle A)^(d^p)=phaseAngle A)
    (hAM:∀k:ℕ,0 < k→(phaseAngle A)^(d^k)=phaseAngle A→p ≤ k):
    ∀j:ℕ,Nat.card (actualLandedPhases d hd c (orbitPoint d c x j))=2:=by
  obtain ⟨i,hi,a,b,_,_,haB,hb1,hA',hB',hAper,hBper,hAmin,hfix,hcU,hMin,hEx,hAvoid⟩:=
    actual_nonzero_characteristic_sector hd hc hp hμ0 hp.1 hA hB hAB hAP hAM
  let y:=orbitPoint d c x i
  have hy:=exact_periodic_shift hp i
  have hμy:cycleMultiplier d c y p≠0:=by dsimp [y];rwa [cycleMultiplier_periodic_shift hp.periodic]
  have hCardY:=actual_primitive_characteristic_phase_count hd hc hy hμy hA' hB' haB hb1 hAper hAmin hcU hMin
    (fun j t ht=>(hEx j t ht).1) (fun j t ht=>(hEx j t ht).2)
  obtain ⟨e,_⟩:=actual_landed_phases_equiv_for_orbit hd hp.1 hc hp hμ0 hA hAP hAM hi.le
  have hCardX:=(Nat.card_congr e).trans hCardY
  intro j
  have hj:j%p < p:=Nat.mod_lt _ hp.1
  obtain ⟨e',_⟩:=actual_landed_phases_equiv_for_orbit hd hp.1 hc hp hμ0 hA hAP hAM hj.le
  rw [orbitPoint_mod_period hp.periodic j]
  exact (Nat.card_congr e').symm.trans hCardX

end GeneralMultibrot.ActualNeutralPrimitivePortrait

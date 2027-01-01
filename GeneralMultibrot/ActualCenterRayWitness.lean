/- Actual periodic-ray extra preimage at at least one multiplier-one
boundary parameter of every non-main center, in every unicritical
degree. Primitive and contact centers are both covered. -/
module
public import GeneralMultibrot.PrimitiveCharacteristicWitness
public import GeneralMultibrot.CenterBoundaryMarkRadialPath
public import GeneralMultibrot.SatelliteCenterBoundaryRays
public import GeneralMultibrot.ActualContactRadialAttachment
public import GeneralMultibrot.CenterContactDichotomy
public import GeneralMultibrot.PeriodicRayCensusReduction

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.UnramifiedRaySwitch
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.PrimitiveCharacteristicWitness GeneralMultibrot.CenterBoundaryMarkRadialPath
open GeneralMultibrot.SatelliteCenterBoundaryRays GeneralMultibrot.ActualContactRadialAttachment
open GeneralMultibrot.CenterContactDichotomy GeneralMultibrot.CenterContactDynamics
open GeneralMultibrot.PeriodicRayCensusReduction GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRepellingColandingLocus
namespace GeneralMultibrot.ActualCenterRayWitness
set_option maxHeartbeats 1400000

/-- Contact (satellite) center: an actual shared boundary divider is
deformed along its own hyperbolic component until its return becomes
neutral. The common characteristic parameter-ray landing is precisely
that endpoint, even if its angular period initially divides p. -/
theorem actual_contact_center_characteristic_witness {d p:ℕ} (hd:2≤d)
    (E:ExteriorData d) (hE:∀ c,E.chart c=parameterPhi d hd c)
    {c:ℂ} (hc:IsCenter d c p) (hp:2≤p)
    (hContact:(phaseContacts d c p 0).Nonempty) :
    ∃ r∈closure (connectedComponentIn (hyperbolicLocus d) c),
      (∃ b,PeriodicPointOfPeriod d r b p ∧ cycleMultiplier d r b p=1) ∧
      ∃ u v,u≠v ∧ PeriodicLanded E r u ∧ PeriodicLanded E r v := by
  obtain ⟨q₀,hq₀⟩ := hContact
  let q := criticalIter d c q₀
  have hq : q∈phaseContacts d c p 1 :=
    (phase_contacts_step_bijective hd hc 0).mapsTo hq₀
  obtain ⟨hqFr,hqFix,hqRep,α,β,hAB,hB1,hA,hB,hne,hAP,hBP⟩ :=
    actual_shared_center_boundary_rays hd hc hp hq
  obtain ⟨r,hrClosure,hrP,C,z,hC0,hz0,hC,hz,hH,hZP,hEnd,hCne,hμ⟩ :=
    actual_center_boundary_mark_radial_path hd hc hp hqFr hqFix hqRep
  have hRep : 1<‖cycleMultiplier d (C 0) (z 0) p‖ := by rw [hC0,hz0];exact hqRep
  have hα : α∈landingAngles d hd (C 0) (z 0) := by rw [hC0,hz0];exact hA
  have hβ : β∈landingAngles d hd (C 0) (z 0) := by rw [hC0,hz0];exact hB
  obtain ⟨hPar,u,v,huv,hu,hv⟩ :=
    neutral_contact_radial_limit_has_two_periodic_rays hd E hE hC hz hH hZP (by omega:0<p)
      hRep hα hβ hne hAP hEnd hCne hμ
  exact ⟨r,hrClosure,hPar,u,v,huv,hu,hv⟩

/-- Unconditional actual witness of the exact shape required by finite
periodic-ray census, for ALL d≥2 and ALL non-main centers. -/
theorem actual_all_center_characteristic_witness {d:ℕ} (hd:2≤d)
    (E:ExteriorData d) (hE:∀ c,E.chart c=parameterPhi d hd c) :
    ∀ (a:ℂ) (p:ℕ),IsCenter d a p→1<p→
      ∃ c∈closure (connectedComponentIn (hyperbolicLocus d) a),
        (∃ z,PeriodicPointOfPeriod d c z p ∧ cycleMultiplier d c z p=1) ∧
        ∃ u v,u≠v ∧ PeriodicLanded E c u ∧ PeriodicLanded E c v := by
  intro a p ha hp
  rcases center_phase_dichotomy hd ha with hDisj | hContact
  · obtain ⟨r,hr,hP,A,B,hAB,hB1,hne,hAP,hBP,hAL,hBL⟩ :=
      actual_primitive_center_characteristic_witness hd E hE ha (by omega) hDisj
    exact ⟨r,hr,hP,phaseAngle A,phaseAngle B,hne,
      ⟨norm_phaseAngle A,⟨p,by omega,hAP⟩,hAL⟩,⟨norm_phaseAngle B,⟨p,by omega,hBP⟩,hBL⟩⟩
  · exact actual_contact_center_characteristic_witness hd E hE ha (by omega) hContact

/-- No actual multiplier-one parabolic parameter has more than two
periodic landed parameter rays, now unconditionally in every degree. -/
theorem actual_periodic_ray_fibers_at_most_two {d n:ℕ} (hd:2≤d) (hn:0<n)
    (E:ExteriorData d) (hE:∀ c,E.chart c=parameterPhi d hd c) :
    ∀ c:ℂ,(∃ z,PeriodicPointOfPeriod d c z n ∧ cycleMultiplier d c z n=1)→
      ∃ u v:ℂ,∀ w:ℂ,PeriodicLanded E c w→w=u∨w=v :=
  actual_periodic_ray_fibers_at_most_two_of_center_witness hd hn E hE
    (actual_all_center_characteristic_witness hd E hE)

end GeneralMultibrot.ActualCenterRayWitness

/- Private GeneralMultibrot research development.
The actual satellite center lies on the characteristic side of its
true attachment pair: no assumed choice of sector or ordering. -/
module
public import GeneralMultibrot.UnboundedActualCharacteristicMinWakeFull
public import GeneralMultibrot.ActualSatelliteCenterWakeRecord
public import GeneralMultibrot.ActualSatelliteContactMarkMatching
public import GeneralMultibrot.ActualSatelliteNoSecondChildLimit
public import GeneralMultibrot.ActualSatelliteParRecord
public import GeneralMultibrot.ParamRayCharacteristicOrder
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualWakeHyperbolicSupport
open GeneralMultibrot.SatelliteCenterBoundaryRays GeneralMultibrot.SatelliteTwoParameterRays
open GeneralMultibrot.CenterContactClassification GeneralMultibrot.CenterContactDynamics
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.CenterBoundaryMarkRadialPath GeneralMultibrot.ActualContactCharacteristicWake
open GeneralMultibrot.ActualRootDoubleRayUnique GeneralMultibrot.ActualSatelliteNoSecondChildLimit
open GeneralMultibrot.ActualWakeHyperbolicSupport
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.UnramifiedRaySwitch
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualParameterSectorSeparation GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ActualDynamicalSectorSeparation (extendLanding)
open GeneralMultibrot.UnbrokenPeriodicProfile
open GeneralMultibrot.ActualParamRayProfileBridge GeneralMultibrot.ActualSatelliteParRecord
open GeneralMultibrot.ActualParamRayExterior GeneralMultibrot.ParamRays
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
namespace GeneralMultibrot.UnboundedActualSatelliteMinWakeFull
set_option maxHeartbeats 1500000
set_option linter.concreteInstances false

theorem actual_satellite_center_characteristic_full_wake {d p k:ℕ} (hd:2≤d) (hk:2≤k)
    (E:ExteriorData d) (hE:∀ c,E.chart c=parameterPhi d hd c)
    {c r b:ℂ} (hc:IsCenter d c (p*k))
    (hr:r∈closure (connectedComponentIn (hyperbolicLocus d) c))
    (hb:ExactPeriodicPoint d r b p)
    (hPrim:IsPrimitiveRoot (cycleMultiplier d r b p) k) :
    ∃ A B:ℝ,A<B ∧ B<A+1 ∧
      (phaseAngle A)^(d^(p*k))=phaseAngle A ∧ (phaseAngle B)^(d^(p*k))=phaseAngle B ∧
      Tendsto (ParameterRaysCore.rayPt E (phaseAngle A)) (𝓝[>] 0) (𝓝 r) ∧
      Tendsto (ParameterRaysCore.rayPt E (phaseAngle B)) (𝓝[>] 0) (𝓝 r) ∧
      c∈connectedComponentIn (actualClosedParameterRay E A r∪actualClosedParameterRay E B r)ᶜ
        (parameterStrip E (1,(A+B)/2)) ∧
      ∃ y:ℂ,ExactPeriodicPoint d c y p ∧ A∈landingAngles d hd c y ∧ B∈landingAngles d hd c y ∧
        (∀j:ℕ,∀s t:ℝ,s∈landingAngles d hd c (orbitPoint d c y j)→
          t∈landingAngles d hd c (orbitPoint d c y j)→s<t→t<s+1→B-A≤t-s) ∧
        (∃ v∈phaseContacts d c (p*k) 1,∃ i:ℕ,y=orbitPoint d c v i) ∧
        c∈connectedComponentIn (ActualDynamicalSectorSeparation.actualClosedRay hd c A y∪ActualDynamicalSectorSeparation.actualClosedRay hd c B y)ᶜ
          (ActualRayStripPullback.physicalStrip hd c (1,(A+B)/2)) ∧
        (∀j:ℕ,orbitPoint d c y j∉connectedComponentIn
          (ActualDynamicalSectorSeparation.actualClosedRay hd c A y∪ActualDynamicalSectorSeparation.actualClosedRay hd c B y)ᶜ
          (ActualRayStripPullback.physicalStrip hd c (1,(A+B)/2))) := by
  have hp := hb.1
  have hN : 2≤p*k := by nlinarith
  have hContact:=actual_satellite_center_has_contact hd hk E hE hc hr hb hPrim
  obtain ⟨y,hy,hyExact,_⟩:=ActualSatelliteContactMarkMatching.actual_satellite_center_physical_parent_match hd hk E hE hc hContact hr hb hPrim
  obtain ⟨hyFr,hyFix,hyRep,α,β,hAB,hB1,hA,hB,hne,hAP,hBP⟩ :=
    actual_shared_center_boundary_rays hd hc hN hy
  obtain ⟨r',hr'Closure,hr'P,C,z,hC0,hz0,hC,hz,hH,hZP,hEnd,hCne,hμ⟩ :=
    actual_center_boundary_mark_radial_path hd hc hN hyFr hyFix hyRep
  have hRep : 1<‖cycleMultiplier d (C 0) (z 0) (p*k)‖ := by rw [hC0,hz0];exact hyRep
  have hα : α∈landingAngles d hd (C 0) (z 0):=by rw [hC0,hz0];exact hA
  have hβ : β∈landingAngles d hd (C 0) (z 0):=by rw [hC0,hz0];exact hB
  obtain ⟨hPar,n,hn,hndiv,A,B,hAB',hB1',hABph,hAP',hBP',_,hLA,hLB,hWake,zMin,hzMin,hAMin,hBMin,hMin,hShift,hSector,hOut⟩ :=
    UnboundedActualCharacteristicMinWakeFull.neutral_contact_radial_limit_has_characteristic_full_wake hd E hE hC hz hH hZP (by omega:0<p*k)
      hRep hα hβ hne hAP hEnd hCne hμ
  have hbN : PeriodicPointOfPeriod d r b (p*k) := ⟨by omega,
    (show IsPeriodicPt (criticalIter d r) p b from hb.periodic.2).mul_const k⟩
  have hbμ : cycleMultiplier d r b (p*k)=1 := by rw [cycleMultiplier_multiple hb.periodic,hPrim.pow_eq_one]
  have hrR := satellite_parabolic_has_two_parameter_rays hd hk E hE hb hPrim
  have he : r'=r := actual_two_ray_boundary_unique hd (by omega:0<p*k) E hE hc (by omega:1<p*k)
    hr'Closure hr hPar ⟨b,hbN,hbμ⟩
      ⟨phaseAngle A,phaseAngle B,hABph,⟨norm_phaseAngle A,⟨n,hn,hAP'⟩,hLA⟩,
        ⟨norm_phaseAngle B,⟨n,hn,hBP'⟩,hLB⟩⟩ hrR
  have hPhaseP (u : ℂ) (hU : u^(d^n)=u) : u^(d^(p*k))=u := by
    rw [periodic_phase_mod hd hU (p*k),Nat.mod_eq_zero_of_dvd hndiv,pow_zero,pow_one]
  rw [hC0,he] at hWake
  have hzExact:ExactPeriodicPoint d c zMin p:=by
    rw [hC0,hz0,hyExact.2] at hzMin
    exact hzMin
  rw [hC0] at hAMin hBMin hMin hSector hOut
  rw [hC0,hz0] at hShift
  exact ⟨A,B,hAB',hB1',hPhaseP _ hAP',hPhaseP _ hBP',he ▸ hLA,he ▸ hLB,hWake,zMin,hzExact,hAMin,hBMin,hMin,⟨y,hy,hShift⟩,hSector,hOut⟩


end GeneralMultibrot.UnboundedActualSatelliteMinWakeFull

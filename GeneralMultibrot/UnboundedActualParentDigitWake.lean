/- The exact old characteristic slit and literal digits are now tied
to the genuine named old satellite attachment, not merely a separate
shortest dynamic sector. -/
module
public import GeneralMultibrot.UnboundedActualSatelliteMinWakeFull
public import GeneralMultibrot.UnboundedActualCenterCharacteristicDigits
public import GeneralMultibrot.UnboundedActualSiblingAllBins
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualParentDigitWake
open UnboundedActualSatelliteMinWakeFull UnboundedActualSiblingDigitSystem UnboundedActualSiblingDigitOrientation
open CenterPhaseDynamics CenterContactDynamics CenterContactClassification
open UnboundedActualMarkedContactFamily UnboundedSatelliteCapIncidence SatelliteCenterBoundaryRays
open ActualDynamicalRayOrder ActualDynamicalRaySectors ActualRayReturnOrder ActualOrbitPortraitUnlink
open ActualDynamicalSectorSeparation ActualRayStripPullback ActualCoLandingPeriod ActualShortestPortraitSector
open ActualDynamicalBoettcher ActualParameterBoettcher ExteriorCovering ParameterRaysCore
open ActualParameterSectorSeparation ActualParameterRaySectors ActualParameterShiftedModel UnboundedActualCenterWind
set_option maxHeartbeats 3000000

theorem actual_parent_digit_wake {d p k:ℕ} (hd:2≤d) (hk:2≤k)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {c r b:ℂ}(hc:IsCenter d c (p*k))
    (hr:r∈closure (connectedComponentIn (hyperbolicLocus d) c))
    (hb:ExactPeriodicPoint d r b p)(hPrim:IsPrimitiveRoot (cycleMultiplier d r b p) k):
    ∃ A B:ℝ,A<B∧B<A+1 ∧ B-A≤1/2∧
      (phaseAngle A)^(d^(p*k))=phaseAngle A∧(phaseAngle B)^(d^(p*k))=phaseAngle B∧
      Tendsto (ParameterRaysCore.rayPt E (phaseAngle A)) (𝓝[>]0) (𝓝 r)∧
      Tendsto (ParameterRaysCore.rayPt E (phaseAngle B)) (𝓝[>]0) (𝓝 r)∧
      c∈connectedComponentIn (actualClosedParameterRay E A r∪actualClosedParameterRay E B r)ᶜ
        (parameterStrip E (1,(A+B)/2))∧
      ∃ G:MarkedPhaseFamily d (p*k) c,
        Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>]0) (𝓝 (G.H 1 1))∧
        Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>]0) (𝓝 (G.H 1 1))∧
        G.H 1 1∈phaseContacts d c (p*k) 1∧
        cycleMultiplier d c (G.H 1 1) (p*k)≠0∧
        (∀ z∈centerMarks d c,z∈connectedComponentIn
          (actualClosedRay hd c A (G.H 1 1)∪actualClosedRay hd c B (G.H 1 1))ᶜ
          (physicalStrip hd c (1,(A+B)/2))→z=c)∧
        ∃ D:Digits d (p*k) hd c G A B,
          (D.a ⟨0,by omega⟩:ℝ)/((d:ℝ)^(p*k)-1)=A∧
          (D.a ⟨d-1,by omega⟩:ℝ)/((d:ℝ)^(p*k)-1)=B∧StrictMono D.a:=by
  have hp:=hb.1
  have hN:2≤p*k:=by nlinarith
  obtain ⟨A,B,hAB,hB1,hAP,hBP,hPAR,hPBR,hWake,y,hyP,hA,hB,hMin,⟨v,hv,i,hi⟩,hSector,hOut⟩:=
    actual_satellite_center_characteristic_full_wake hd hk E hE hc hr hb hPrim
  have hRev:A+1∈landingAngles d hd c y:=by simpa only [Int.cast_one] using landingAngles_add_int hA 1
  have hHalf:B-A≤1/2:=by
    have hh:=hMin 0 B (A+1) (by simpa only [orbitPoint_zero] using hB) (by simpa only [orbitPoint_zero] using hRev) hB1 (by linarith)
    linarith
  have hContact:=ActualSatelliteNoSecondChildLimit.actual_satellite_center_has_contact hd hk E hE hc hr hb hPrim
  obtain ⟨q₀,g,hq₀,hgn,hgd,hRep,hQ,_⟩:=actual_center_contact_classification hd hc hContact
  have hvEq:v=orbitPoint d c q₀ 1:=by rw [hQ 1] at hv;exact hv
  have hqN:PeriodicPointOfPeriod d c q₀ (p*k):=⟨hc.1,by
    obtain ⟨m,hm⟩:=hgd
    rw [hm]
    exact (show IsPeriodicPt (criticalIter d c) g q₀ from hq₀.periodic.2).mul_const m⟩
  let j:ℕ:=(1+i)%(p*k)
  have hj:j<p*k:=Nat.mod_lt _ hc.1
  have hY:y=orbitPoint d c q₀ j:=by rw [hi,hvEq,←orbitPoint_add,orbitPoint_mod_period hqN,add_comm i 1]
  have hNo:∀θ∈Ioo A B,θ∉landingAngles d hd c y:=by
    intro θ hθ hL
    have hh:=hMin 0 A θ (by simpa only [orbitPoint_zero] using hA) (by simpa only [orbitPoint_zero] using hL) hθ.1 (hθ.2.trans hB1)
    linarith [hθ.2]
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>]0) (𝓝 y):=by simpa only [physicalStrip_eq_angle_ray,landingAngles,Set.mem_ofPred_eq] using hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>]0) (𝓝 y):=by simpa only [physicalStrip_eq_angle_ray,landingAngles,Set.mem_ofPred_eq] using hB
  let U:=connectedComponentIn (actualClosedRay hd c A y∪actualClosedRay hd c B y)ᶜ (physicalStrip hd c (1,(A+B)/2))
  have hOut':∀ l,orbitPoint d c q₀ l∉U:=by
    intro l
    let t:=p*k-j+l
    have he:orbitPoint d c y t=orbitPoint d c q₀ l:=by
      rw [hY,←orbitPoint_add,show t+j=l+p*k by dsimp [t];omega,orbitPoint_add,hqN.2]
    rw [←he];exact hOut t
  obtain ⟨hy1,hF,hOnly,_⟩:=actual_satellite_sector_incidence hd hc hN hj hY hQ hAB hB1 hAL hBL hNo hSector hOut'
  have hq0mem:q₀∈phaseContacts d c (p*k) 0:=by rw [hQ 0];simp
  obtain ⟨G,hG⟩:=actual_contact_marked_phase_family hd hc hq0mem
  have hGq:G.H 1 1=y:=(hG 1 (by omega)).trans hy1.symm
  have hMark:G.H 1 1∈phaseContacts d c (p*k) 1:=by rw [hGq,hy1,hQ 1];exact mem_singleton _
  obtain ⟨_,_,hRepN,_⟩:=actual_shared_center_boundary_rays hd hc hN hMark
  have hμ:cycleMultiplier d c (G.H 1 1) (p*k)≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans hRepN).ne')
  rw [←hGq] at hAL hBL hF hOnly
  have hNo':∀θ∈Ioo A B,¬Tendsto (fun t=>physicalStrip hd c (t,θ)) (𝓝[>]0) (𝓝 (G.H 1 1)):=by
    intro θ hθ hL
    apply hNo θ hθ
    simpa only [landingAngles,Set.mem_ofPred_eq,←hGq,physicalStrip_eq_angle_ray] using hL
  obtain ⟨D⟩:=actual_slit_digits hd hN hc G hAB hB1 hAL hBL hAP hBP hF hOnly
  obtain ⟨hD0,hDlast⟩:=actual_endpoint_digit_orientation hN hAB hB1 hc D hAL hNo'
  exact ⟨A,B,hAB,hB1,hHalf,hAP,hBP,hPAR,hPBR,hWake,G,hAL,hBL,hMark,hμ,hOnly,D,hD0,hDlast,
    UnboundedActualSiblingAllBins.actual_digit_strictMono hN hAB hB1 hc D hAL hNo'⟩

end GeneralMultibrot.UnboundedActualParentDigitWake

/-
Private actual characteristic portrait -> physical satellite edge.
The source repelling point's minimal period is compared to the
independently realized center's true radial mark on the connected
actual characteristic wake (minus a finite parabolic set).
This proves the single-stage true parameter Link and closed-limb
membership; no assertion that the entire nested renormalizable
parameter copy is constructed, nor that arbitrary wakes suffice.
-/
module
public import GeneralMultibrot.ActualSatellitePortraitWakeRoot
public import GeneralMultibrot.ActualWakeFullMarkBranch
public import GeneralMultibrot.ActualShortWakeCenterMatching
public import GeneralMultibrot.UnboundedSiblingChildChart
public import GeneralMultibrot.UnboundedActualDelayChain
public import GeneralMultibrot.ActualSatelliteClosedLimb

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualCharacteristicCenterRealization GeneralMultibrot.ActualShortWakeCenterMatching
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.UnramifiedRaySwitch
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ActualCharacteristicParameterWake GeneralMultibrot.ActualCharacteristicParameterWakeGeneral
open GeneralMultibrot.ActualParameterSectorSeparation GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualRepellingColandingLocus GeneralMultibrot.ActualWakeRepellingGap
open GeneralMultibrot.ActualWakeHyperbolicSupport GeneralMultibrot.ActualSatelliteContactMarkMatching
open GeneralMultibrot.ActualSatelliteClosedLimb GeneralMultibrot.UnboundedSiblingChildChart
open GeneralMultibrot.UnboundedActualDelayChain GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.RepellingLandingMotion
noncomputable section
open GeneralMultibrot.ActualSatellitePortraitWakeRoot GeneralMultibrot.ActualWakeFullMarkBranch
namespace GeneralMultibrot.ActualNoDecorationSatelliteAttribution
set_option maxHeartbeats 2200000

theorem actual_satellite_portrait_parameter_link_all_connected {d p q:ℕ}(hd:2≤d)(hq:2≤q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {c r y:ℂ}(hc:c∈multibrotSet d)(hy:ExactPeriodicPoint d c y p)
    {A B:ℝ}(hAB:A<B)(hShort:B-A<1/2)
    (hA:A∈landingAngles d hd c y)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hAM:∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→p*q≤j)
    (hPar:r∈parabolicReturnParameters d (p*q))
    (hAL:PeriodicLanded E r (phaseAngle A))(hBL:PeriodicLanded E r (phaseAngle B))
    (hInside:c∈Wake E A B r (parameterStrip E (1,(A+B)/2)))
    (hW:let G:=actualClosedParameterRay E A r∪actualClosedParameterRay E B r
      let U:=connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
      U\parabolicReturnParameters d (p*q)⊆repellingColandingLocus d hd (p*q) (phaseAngle A) (phaseAngle B)):
    ∃ a b z:ℂ,Link d p q a b∧ExactPeriodicPoint d r z p∧IsPrimitiveRoot (cycleMultiplier d r z p) q∧
      r∈closure (connectedComponentIn (hyperbolicLocus d) a)∧r∈closure (connectedComponentIn (hyperbolicLocus d) b)∧
      b∈Wake E A B r (parameterStrip E (1,(A+B)/2))∧
      c∈Limb E A B r (parameterStrip E (1,(A+B)/2))∧
      ∃ D:CenterWakeData hd E b (p*q),D.r=r∧D.g=p∧
        phaseAngle D.A=phaseAngle A∧phaseAngle D.B=phaseAngle B := by
  have hn:0<p*q:=Nat.mul_pos hy.1 (by omega)
  have hn2:2≤p*q:=by have:=hy.1;nlinarith
  obtain ⟨s,l,hs,hl,hN,z,hz,hPrim⟩:=actual_typed_ray_root hd hn E hE hPar hAL hAP hAM
  obtain ⟨b,hb,hrb⟩:=actual_center_at_typed_ray_root hd hl hz hPrim
  rw [hN] at hb
  obtain ⟨D,hDr,hDA,hDB,hDbA,hDbB,hbInside⟩:=actual_supplied_short_wake_center hd hn2 E hE hb hrb hPar hAB hShort hAL hBL
  let G:=actualClosedParameterRay E A r∪actualClosedParameterRay E B r
  let U:=connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
  have hLine:CutTopology.Line (multibrotSet d) G r:=actual_parameter_closed_pair_line hd E
    (parameterStrip_lands_phase hd E hAL.2.2) (parameterStrip_lands_phase hd E hBL.2.2)
  have hUo:IsOpen U:=hLine.1.isOpen_compl.connectedComponentIn
  have hL:Tendsto (actualPeriodicRay d (fun v=>globalChi d hd v.1 v.2) c (phaseAngle A) (p*q))
    (𝓝[>]0) (𝓝 y):=by
    rw[show actualPeriodicRay d (fun v=>globalChi d hd v.1 v.2) c (phaseAngle A) (p*q)=
      rayPt (fun v=>globalChi d hd v.1 v.2) c (phaseAngle A) from by funext t;rw[actualPeriodicRay,dite_eq_left hc]]
    exact hA
  obtain ⟨Y,hYa,hYc,hYs⟩:=actual_wake_full_mark_period_consistent hd E hE (norm_phaseAngle A) hn hAP
    hUo isPreconnected_connectedComponentIn hW hInside hy hL
  have hbM:b∈multibrotSet d:=attracting_mem_multibrotSet hd (hb.hasAttractingCycle hd)
  have hEqY:Y b=D.y:=by
    have hh:=(hYs b hbInside).2.2
    rw[show actualPeriodicRay d (fun v=>globalChi d hd v.1 v.2) b (phaseAngle A) (p*q)=
      rayPt (fun v=>globalChi d hd v.1 v.2) b (phaseAngle A) from by funext t;rw[actualPeriodicRay,dite_eq_left hbM]] at hh
    exact tendsto_nhds_unique hh hDbA
  have hDG:p=D.g:=by
    have hh:=(hYs b hbInside).1
    rw[hEqY] at hh
    exact hh.2.symm.trans D.hy.2
  have hgN:D.g<p*q:=by rw [←hDG];have:=hy.1;nlinarith
  obtain ⟨hgS,hl2⟩:=actual_radial_smaller_period_parent hd hn hl hz hPrim hN D.hC D.hZ D.hHyp D.hFix D.hZ0 hgN (hDr ▸ D.hEnd) D.hNorm
  have hsP:s=p:=hgS.symm.trans hDG.symm
  rw [hsP] at hz hPrim hN
  have hlQ:l=q:=Nat.eq_of_mul_eq_mul_left hy.1 hN
  rw [hlQ] at hPrim
  have hμN:‖cycleMultiplier d r z p‖=1:=Complex.norm_eq_one_of_pow_eq_one hPrim.pow_eq_one (by omega)
  obtain ⟨a₀,ha₀,hra₀⟩:=nonrepelling_exact_in_same_period_component_closure hd hz hμN.le
  obtain ⟨P⟩:=hyperbolicComponent_biholomorphic_multiplier_chart hd ha₀
  have hra:r∈closure (connectedComponentIn (hyperbolicLocus d) P.center):=by rwa [←connectedComponentIn_eq P.center_mem]
  have hLink:=actual_link_from_attached_centers hd hq P.center_exact hb hra hrb hz hPrim
  exact ⟨P.center,b,z,hLink,hz,hPrim,hra,hrb,hbInside,⟨hc,Or.inl hInside⟩,D,hDr,hDG.symm,hDA,hDB⟩

end GeneralMultibrot.ActualNoDecorationSatelliteAttribution

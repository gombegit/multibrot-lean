/- Construct the actual global positive-phase marked context
directly from a genuine consecutive satellite child Level.
The entire intrinsic marked phase anchor is derived by true
hybrid onto at the actual shifted physical divider, not
assumed as a new normalized boundary marking. -/
module
public import GeneralMultibrot.ActualDLModelWindowChain
public import GeneralMultibrot.ActualDLRelativeModelLevel
public import GeneralMultibrot.ActualHybridPhaseOnto
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Bornology
open GeneralMultibrot.ActualDLModelWindowChain GeneralMultibrot.ActualDLPhysicalMarkContext
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualHybridPhaseOnto GeneralMultibrot.ActualHybridPhaseEquivariance
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRawPhaseCapture GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualRawStripNesting
open GeneralMultibrot.ActualCharacteristicSectorCore GeneralMultibrot.DynamicalRays
namespace GeneralMultibrot.ActualDLContextFromChildLevel
set_option maxHeartbeats 2300000

theorem actual_physical_mark_context_from_child_level {d p q:ℕ}(hd:2≤d)(hp:0<p)(hq:2≤q)
    {c a y:ℂ}(hc:c∈RepellingInfinite d)(ha:a∈RepellingInfinite d)
    (P:MarkedReturnData d p c)(N:MarkedReturnData d (p*q) c)
    (hSub:littleFill N.L⊆littleFill P.L)
    (J:ℂ≃ₜℂ)(hJ0:J 0=0)
    (hConj:∀z∈P.L.U,J ((criticalIter d c)^[p] z)=criticalIter d a (J z))
    (hImg:J ''littleFill P.L=filledJuliaSet d a)
    {A B:ℝ}(G:Level (n:=p*q) hd c y A B (criticalIter d c ''littleFill N.L))
    (hyPer:ExactPeriodicPoint d c y p)
    (hAP:(phaseAngle A)^(d^(p*q))=phaseAngle A)
    (hAM:∀k:ℕ,0<k→(phaseAngle A)^(d^k)=phaseAngle A→p*q≤k)
    {α:ℂ}(hα:α≠0)(hSlope:Tendsto (fun z:ℂ=>J z/z) (cobounded ℂ) (𝓝 α))
    (i:Fin p):
    ∃C:Context d p q hd c a,C.P=P∧C.J=J∧C.b=(criticalIter d c)^[p-1] y∧C.i=i:=by
  let f:=criticalIter d c
  let v:=p-1
  let b:=f^[v] y
  have hbF:f b=y:=by
    change f (f^[v] y)=y
    rw[←iterate_succ_apply' f v y,show v.succ=p by dsimp[v];omega]
    exact hyPer.periodic.2
  have hbN:b∈littleFill N.L:=by
    have hFull:=actual_first_phase_fill_full_preimage hd G.pos N.L N.component N.zero
    apply hFull ▸ (show b∈f⁻¹'(f ''littleFill N.L) from by change f b∈f ''littleFill N.L;rw[hbF];exact G.oldPoint)
  have hbK:b∈littleFill P.L:=hSub hbN
  have hbP:ExactPeriodicPoint d c b p:=exact_periodic_shift hyPer v
  have hbFix:f^[p] b=b:=hbP.periodic.2
  have hyMu:cycleMultiplier d c y p≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans (hc.2.1 y p hyPer.periodic)).ne')
  let A0:ℝ:=(d:ℝ)^v*A
  have hA0:A0∈landingAngles d hd c b:=actual_ray_shift_lands hd hc.1 G.gap.1
  have hA0P:(phaseAngle A0)^(d^(p*q))=phaseAngle A0:=
    (actual_orbit_angle_exact_period hd hc.1 hyPer hyMu G.pos G.gap.1 hAP hAM v hA0).1
  have hAvoid:∀j:ℕ,0<j→f^[j] 0≠b:=fun j _=>
    critical_orbit_cannot_meet_preperiodic hc (m:=0) hp (by rw[orbitPoint_zero];exact hbFix) j
  obtain ⟨H,hH,hOnto⟩:=actual_marked_phase_onto hd hp (by omega:0<q) hc.1 ha.1 P.L J.continuous.continuousOn
    J.injective.injOn P.L.Uopen (littleFill_subset_U P.L) (subset_refl _) hConj hImg hbK hbFix
    (show phaseAngle A0∈markedPhases d p q hd c b from ⟨norm_phaseAngle _,hA0P,hA0⟩)
  have hAnchor:∀w:ℂ,‖w‖=1→
      Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a w) (𝓝[>] 0) (𝓝 (J b))→
      ∃u:ℂ,‖u‖=1∧u^(d^(p*q))=u∧
        Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 b)∧
        Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t))) (𝓝[>] 0) (𝓝 w):=by
    intro w hw hW
    obtain ⟨u,hu,hEu⟩:=hOnto w hw hW
    exact ⟨u,hu.1,hu.2.1,hu.2.2,hEu ▸ (hH u hu).2.2.1⟩
  exact actual_physical_mark_context_exists hd hp (by omega) hc.1 ha.1 P J hJ0 hConj hImg hbK hAvoid hAnchor hα hSlope i

end GeneralMultibrot.ActualDLContextFromChildLevel

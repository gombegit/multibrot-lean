/- True consecutive satellite Stage records supply all geometric inputs
to the ordinary PLY clamp, conditional only on target copy connectedness
(and its actual named rotation). Exact parent survivor equality is
used to place the younger canonical vertex in the SAME separated fill. -/
module
public import GeneralMultibrot.ActualStageOldMarkBundle
public import GeneralMultibrot.ActualSatelliteCenterNarrowMembership
public import GeneralMultibrot.ActualSatelliteCopyNestingStrong
public import GeneralMultibrot.ActualNestedNarrowValueSurvivors
public import GeneralMultibrot.UnboundedActualCenterPortraitRotation
public import GeneralMultibrot.UnboundedPLYActualRays
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualSatelliteCopyNestingStrong
open GeneralMultibrot.ActualNestedNarrowValueSurvivors
open GeneralMultibrot.ActualStageOldMarkBundle GeneralMultibrot.ActualSatelliteCenterNarrowMembership
open GeneralMultibrot.ActualFullWakeSeparatedReturn GeneralMultibrot.ActualWakeHyperbolicSupport
open GeneralMultibrot.ActualNarrowCopyLocus GeneralMultibrot.ActualNarrowPuzzleRegion
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.DynamicalRays GeneralMultibrot.UnramifiedRaySwitch
open GeneralMultibrot.ActualParameterRaySectors GeneralMultibrot.ActualCharacteristicParameterWake
open GeneralMultibrot.ActualRepellingColandingLocus GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.UnboundedActualCenterPortraitRotation GeneralMultibrot.UnboundedPLYActualRays
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.CenterContactDynamics
namespace GeneralMultibrot.ActualMixedStagePLYGeometry
set_option maxHeartbeats 2300000

/-- The younger Stage's canonical mark and previous Stage's canonical
old contact both lie in each literal separated old return fill. -/
theorem actual_mixed_stage_ply_geometry {d p k s q ν:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a:ℂ}(P:Stage hd E a p k)(C:Stage hd E a (p*k) s)(D:Stage hd E a ((p*k)*s) q)
    (hC:IsConnected C.copy)(hD:IsConnected D.copy)
    (A:HyperbolicMultiplierChart d (p*k) P.center)
    {z:ℂ}(hz:z∈phaseContacts d P.center (p*k) 1)
    (hXi:cycleMultiplier d D.r D.rootPoint ((p*k)*s)=phaseAngle ((ν:ℝ)/q))
    {ν':ℤ}(hInv:(q:ℤ)∣(ν:ℤ)*ν'-1):
    ∃Y W:ℂ→ℂ,ContinuousOn Y D.copy∧
     (∀x∈D.copy,ExactPeriodicPoint d x (Y x) ((p*k)*s))∧
     cycleMultiplier d D.r (Y D.r) ((p*k)*s)=cycleMultiplier d D.r D.rootPoint ((p*k)*s)∧
     (∀x∈D.copy,x≠D.r→1<‖cycleMultiplier d x (Y x) ((p*k)*s)‖)∧
     D.copy⊆P.wake∧AnalyticOnNhd ℂ W P.wake∧W P.center=z∧
     (∀x∈P.wake,ExactPeriodicPoint d x (W x) p)∧
     (∀x∈P.wake,1<‖cycleMultiplier d x (W x) p‖)∧
     ∀x∈D.copy,x≠D.r→∃ L:LittleReturn d x (p*k),
       L.U=connectedComponentIn (((criticalIter d x)^[p*k])⁻¹' L.V) 0∧
       IsPreconnected L.V∧Bornology.IsBounded L.V∧IsPreconnected L.Vᶜ∧
       (∀z∈L.U,∀i:ℕ,0 < i → i < p*k → (criticalIter d x)^[i] z≠0)∧
       (0:ℂ)∈littleFill L∧Y x∈criticalIter d x '' littleFill L∧W x∈criticalIter d x '' littleFill L∧
       (∀i:ℕ,0 < i → i < p*k → (criticalIter d x '' littleFill L)∩
        ((criticalIter d x)^[i] '' (criticalIter d x '' littleFill L))⊆{W x})∧
       ∃θ:ℤ→ℝ,Angles d ((p*k)*s) q (ν:ℤ) θ∧∀j,θ j∈landingAngles d hd x (Y x):=by
  obtain ⟨hIncPC,hWakePC,_,_,_,_⟩:=actual_consecutive_satellite_copies_nested_strong hd E hE P C hC
  obtain ⟨hIncCD,hWakeCD,Y,hY,hYr,hYP⟩:=actual_triple_satellite_anchor_in_older_value_survivors hd E hE P C D hC hD
  have hInc:D.copy⊆P.copy:=hIncCD.trans hIncPC
  have hWake:D.copy⊆P.wake:=hIncCD.trans hWakePC
  obtain ⟨hCenter,y,hy,hA,hB⟩:=actual_stage_center_mark hd E hE P
  have hPar:P.r∈parabolicReturnParameters d (p*k):=by
    refine ⟨P.rootPoint,⟨P.pos,(show IsPeriodicPt (criticalIter d P.r) p P.rootPoint from P.rootExact.periodic.2).mul_const k⟩,?_⟩
    rw [cycleMultiplier_multiple P.rootExact.periodic,P.rootPrimitive.pow_eq_one]
  have hCenterNe:P.center≠P.r:=by
    intro he
    have hh:P.center∈hyperbolicLocus d:=⟨p*k,0,P.centerExact.periodic,by rw [P.centerExact.multiplier_zero hd,norm_zero];norm_num⟩
    exact (hyperbolic_not_parabolicReturn hd (he ▸ hh)) hPar
  have hCenterWake:P.center∈P.wake:=by
    rcases (P.copy_in_wake_or_root hCenter).2 with h|h
    · exact h
    · exact False.elim (hCenterNe h)
  obtain ⟨W,hWa,hW,hW0,hWP,hWR,hWL⟩:=actual_stage_old_mark_bundle hd E hE P (N:=P.wake) subset_rfl A hCenterWake hz hy hA
  have hNM:D.copy⊆multibrotSet d:=fun x hx=>(D.copy_in_wake_or_root hx).1
  have hYoung (x:ℂ)(hx:x∈D.copy)(hne:x≠D.r):1<‖cycleMultiplier d x (Y x) ((p*k)*s)‖∧
      landingAngles d hd a D.x=landingAngles d hd x (Y x):=by
    have hCW:x∈D.wake:=by
      rcases (D.copy_in_wake_or_root hx).2 with h|h
      · exact h
      · exact False.elim (hne h)
    obtain ⟨v,_,hvR,hvA,_,hEq,_,_,_⟩:=D.mark hE (hNM hx) hCW
    have he:Y x=v:=tendsto_nhds_unique ((hYP x hx).2.2.2 hne).1 hvA
    exact ⟨he.symm ▸ hvR,by rw [he];simpa only [orbitPoint_zero] using hEq 0⟩
  obtain ⟨θ,hθm,hθp,hθr,hθland⟩:=actual_common_satellite_anchor_rotation hd D.q_ge E hE D.aM D.xExact
    D.rootExact D.rootPrimitive hXi hInv D.aLeft D.AP D.leftRay.2.2 0
  have hAngles:Angles d ((p*k)*s) q (ν:ℤ) θ:=⟨hθp,hθm,fun i=>by obtain ⟨j,hj⟩:=hθr i;rw [hj];exact phaseAngle_add_int _ _⟩
  refine ⟨Y,W,hY,(fun x hx=>(hYP x hx).1),hYr,(fun x hx hne=>(hYoung x hx hne).1),hWake,hWa,hW0,(fun x hx=>hWP x (Or.inl hx)),(fun x hx=>hWR x (Or.inl hx)),?_⟩
  intro x hx hne
  have hxNe:x≠P.r:=fun he=>P.root_not_wake (he ▸ hWake hx)
  obtain ⟨v,hv,hvR,hvA,hvB,hEq,hSec,L,hLU,hVc,hVb,hVf,hSkip,h0,hvK,hcK,hKC,hKCC,hKSide,hExact,hSep,hUnique⟩:=
    actual_wake_narrow_copy_separated_returns hd P.q_ge E hE P.aM P.xExact P.xRep P.AB P.B1 P.aLeft P.aRight
      P.AP P.BP P.AM P.shortest P.excluded P.leftRay P.rightRay P.aWake P.wakeColand x (hInc hx) hxNe
  have hWV:W x=v:=tendsto_nhds_unique (hWL x ⟨hWake hx,hNM hx⟩) hvA
  have hYfill:Y x∈criticalIter d x '' littleFill L:=by
    rw [hExact]
    intro j
    exact subset_closure ((hYP x hx).2.2.1 j)
  refine ⟨L,hLU,hVc,hVb,hVf,hSkip,h0,hYfill,hWV.symm ▸ hvK,?_,θ,hAngles,?_⟩
  · rw [hWV];exact hSep
  · intro j;rw [←(hYoung x hx hne).2];simpa only [orbitPoint_zero] using hθland j
end GeneralMultibrot.ActualMixedStagePLYGeometry

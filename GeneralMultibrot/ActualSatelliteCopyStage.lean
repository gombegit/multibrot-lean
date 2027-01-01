/-
Finite actual satellite-copy stage record: all fields are genuine
parameter/dynamical marks from the verified one-stage Link construction.
No copy connectedness, shrinkage or global MLC is part of the record.
-/
module
public import GeneralMultibrot.ActualNarrowCopyCompact
public import GeneralMultibrot.ActualNestedCharacteristicAnchors
public import GeneralMultibrot.ActualCanonicalDividerRootLimit

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualNarrowCopyLocus GeneralMultibrot.ActualNarrowPuzzleRegion
open GeneralMultibrot.ActualNarrowCopyCompact GeneralMultibrot.ActualFullWakeSeparatedReturn
open GeneralMultibrot.ActualFullWakeNarrowReturn GeneralMultibrot.ActualWakeFullMarkBranch
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualSatelliteClosedLimb GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ActualParameterRaySectors GeneralMultibrot.ActualParameterSectorSeparation
open GeneralMultibrot.ActualCharacteristicParameterWake GeneralMultibrot.ActualRepellingColandingLocus
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.UnramifiedRaySwitch
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualCanonicalDividerRootLimit GeneralMultibrot.DynamicalRays
namespace GeneralMultibrot.ActualSatelliteCopyStage
set_option maxHeartbeats 2200000

structure Stage {d:ℕ}(hd:2≤d)(E:ExteriorData d)(a:ℂ)(p q:ℕ) where
  x:ℂ
  A:ℝ
  B:ℝ
  r:ℂ
  rootPoint:ℂ
  center:ℂ
  q_ge:2≤q
  aM:a∈multibrotSet d
  xExact:ExactPeriodicPoint d a x p
  xRep:1<‖cycleMultiplier d a x p‖
  AB:A<B
  short:B-A<1/2
  aLeft:A∈landingAngles d hd a x
  aRight:B∈landingAngles d hd a x
  AP:(phaseAngle A)^(d^(p*q))=phaseAngle A
  BP:(phaseAngle B)^(d^(p*q))=phaseAngle B
  AM:∀j:ℕ,0<j→(phaseAngle A)^(d^j)=phaseAngle A→p*q≤j
  shortest:∀j:ℕ,∀α β,α∈landingAngles d hd a (orbitPoint d a x j)→
    β∈landingAngles d hd a (orbitPoint d a x j)→α<β→β<α+1→B-A≤β-α
  excluded:∀j:ℕ,∀α∈landingAngles d hd a (orbitPoint d a x j),α∉Ioo A B
  leftRay:PeriodicLanded E r (phaseAngle A)
  rightRay:PeriodicLanded E r (phaseAngle B)
  aWake:a∈Wake E A B r (parameterStrip E (1,(A+B)/2))
  wakeColand:Wake E A B r (parameterStrip E (1,(A+B)/2))\parabolicReturnParameters d (p*q)
    ⊆repellingColandingLocus d hd (p*q) (phaseAngle A) (phaseAngle B)
  rootExact:ExactPeriodicPoint d r rootPoint p
  rootPrimitive:IsPrimitiveRoot (cycleMultiplier d r rootPoint p) q
  centerExact:IsCenter d center (p*q)
  rootInCenterClosure:r∈closure (connectedComponentIn (hyperbolicLocus d) center)
  aInCopy:a∈actualNarrowCopy hd E (p*q) A B r

namespace Stage
variable {d:ℕ}{hd:2≤d}{E:ExteriorData d}{a:ℂ}{p q:ℕ}
def copy (S:Stage hd E a p q):Set ℂ:=actualNarrowCopy hd E (p*q) S.A S.B S.r
def wake (S:Stage hd E a p q):Set ℂ:=Wake E S.A S.B S.r (parameterStrip E (1,(S.A+S.B)/2))
def cut (S:Stage hd E a p q):Set ℂ:=Cut E S.A S.B S.r

theorem pos (S:Stage hd E a p q):0<p*q:=Nat.mul_pos S.xExact.1 (by have:=S.q_ge;omega)
theorem B1 (S:Stage hd E a p q):S.B<S.A+1:=by linarith [S.short]
theorem line (S:Stage hd E a p q):CutTopology.Line (multibrotSet d) S.cut S.r:=
  actual_parameter_closed_pair_line hd E
    (parameterStrip_lands_phase hd E S.leftRay.2.2) (parameterStrip_lands_phase hd E S.rightRay.2.2)
theorem wake_open (S:Stage hd E a p q):IsOpen S.wake:=S.line.1.isOpen_compl.connectedComponentIn
theorem wake_preconnected (S:Stage hd E a p q):IsPreconnected S.wake:=isPreconnected_connectedComponentIn
theorem root_not_wake (S:Stage hd E a p q):S.r∉S.wake:=by
  have hh:S.r∈multibrotSet d∩S.cut:=S.line.2.symm ▸ mem_singleton _
  exact fun h=>connectedComponentIn_subset _ _ h hh.2
theorem a_ne_root (S:Stage hd E a p q):a≠S.r:=fun h=>S.root_not_wake (h ▸ S.aWake)

theorem compact_root (S:Stage hd E a p q)(hE:∀c,E.chart c=parameterPhi d hd c):
    IsCompact S.copy∧S.r∈S.copy:=
  actual_satellite_narrow_copy_compact hd S.q_ge E hE S.aM S.xExact S.xRep S.AB S.B1 S.aLeft S.aRight
    S.AP S.BP S.AM S.shortest S.excluded S.leftRay S.rightRay S.aWake S.wakeColand

theorem copy_in_wake_or_root (S:Stage hd E a p q):S.copy⊆multibrotSet d∩(S.wake∪{S.r}):=by
  intro c hc
  refine ⟨hc.1,?_⟩
  rcases hc.2 with h|h
  · exact Or.inr (mem_singleton_iff.2 h)
  · exact Or.inl h.1

theorem mark (S:Stage hd E a p q)(hE:∀c,E.chart c=parameterPhi d hd c)
    {c:ℂ}(hc:c∈multibrotSet d)(hw:c∈S.wake):
    ∃ y:ℂ,ExactPeriodicPoint d c y p∧1<‖cycleMultiplier d c y p‖∧
      S.A∈landingAngles d hd c y∧S.B∈landingAngles d hd c y∧
      (∀j:ℕ,landingAngles d hd a (orbitPoint d a S.x j)=landingAngles d hd c (orbitPoint d c y j))∧
      c∈gapSector hd c y S.A S.B∧
      (∀j:ℕ,∀α∈landingAngles d hd c (orbitPoint d c y j),α∉Ioo S.A S.B)∧
      (∀j:ℕ,∀α∈landingAngles d hd c (orbitPoint d c y j),
        Disjoint (actualClosedRay hd c α (orbitPoint d c y j)) (gapSector hd c y S.A S.B)):=
  actual_wake_satellite_characteristic_full hd S.q_ge E hE S.aM S.xExact S.xRep S.AB S.B1 S.aLeft S.aRight
    S.AP S.BP S.AM S.shortest S.excluded S.leftRay S.rightRay S.aWake S.wakeColand hc hw

theorem phase (S:Stage hd E a p q)(hE:∀c,E.chart c=parameterPhi d hd c)
    {c:ℂ}(hc:c∈S.copy)(hne:c≠S.r):
    ∃ y:ℂ,ExactPeriodicPoint d c y p∧1<‖cycleMultiplier d c y p‖∧
      S.A∈landingAngles d hd c y∧S.B∈landingAngles d hd c y∧
      c∈gapSector hd c y S.A S.B∧
      ∃ L:LittleReturn d c (p*q),
        L.U=connectedComponentIn (((criticalIter d c)^[p*q])⁻¹' L.V) 0∧
        IsPreconnected L.V∧Bornology.IsBounded L.V∧IsPreconnected L.Vᶜ∧
        (∀ z∈L.U,∀ i:ℕ,0 < i→i<p*q→(criticalIter d c)^[i] z≠0)∧
        (0:ℂ)∈littleFill L∧
        (let K:=criticalIter d c '' littleFill L
         y∈K∧ c∈K∧IsPreconnected K∧K⊆filledJuliaSet d c∧
         K={z:ℂ|∀ j:ℕ,((criticalIter d c)^[p*q])^[j] z∈closure (narrowPuzzle hd c (p*q) S.A S.B)}∧
         MapsTo ((criticalIter d c)^[p*q]) K K∧
         ∀ z∈K,∀i:ℕ,0 < i → i < p*q → orbitPoint d c z i=z→z=y):=by
  obtain ⟨y,hy,hyR,hyA,hyB,_,hcS,L,hLU,hVc,hVb,hVf,hSkip,h0,hyK,hcK,hKC,_,_,hExact,_,hLower⟩:=
    actual_wake_narrow_copy_separated_returns hd S.q_ge E hE S.aM S.xExact S.xRep S.AB S.B1 S.aLeft S.aRight
      S.AP S.BP S.AM S.shortest S.excluded S.leftRay S.rightRay S.aWake S.wakeColand c hc hne
  let K:=criticalIter d c '' littleFill L
  have hK0:littleFill L⊆filledJuliaSet d c:=fun z hz=>
    littleCycle_subset_filled S.pos L (mem_littleCycle.2 ⟨0,S.pos,z,hz,by simp⟩)
  have hKK:K⊆filledJuliaSet d c:=by
    rintro _ ⟨z,hz,rfl⟩
    change z∈criticalIter d c ⁻¹' filledJuliaSet d c
    rw [preimage_filledJuliaSet hd];exact hK0 hz
  have hRet:MapsTo ((criticalIter d c)^[p*q]) K K:=by
    rintro _ ⟨z,hz,rfl⟩
    rw [show (criticalIter d c)^[p*q] (criticalIter d c z)=criticalIter d c ((criticalIter d c)^[p*q] z) from by
      rw [←iterate_succ_apply,iterate_succ_apply']]
    exact mem_image_of_mem _ (littleFill_return_invariant L hz)
  exact ⟨y,hy,hyR,hyA,hyB,hcS,L,hLU,hVc,hVb,hVf,hSkip,h0,hyK,hcK,hKC,hKK,hExact,hRet,hLower⟩

theorem canonical (S:Stage hd E a p q)(hE:∀c,E.chart c=parameterPhi d hd c):
    ∃ Y:ℂ→ℂ,AnalyticOnNhd ℂ Y S.wake∧
      (∀c∈S.wake,ExactPeriodicPoint d c (Y c) p∧1<‖cycleMultiplier d c (Y c) (p*q)‖∧
        Tendsto (actualPeriodicRay d (fun v=>globalChi d hd v.1 v.2) c (phaseAngle S.A) (p*q))
          (𝓝[>] 0) (𝓝 (Y c)))∧
      ∃ z:ℂ,ExactPeriodicPoint d S.r z p∧Tendsto Y (𝓝[S.wake] S.r) (𝓝 z):=by
  have hAL:Tendsto (actualPeriodicRay d (fun v=>globalChi d hd v.1 v.2) a (phaseAngle S.A) (p*q))
      (𝓝[>] 0) (𝓝 S.x):=by
    have h:=S.aLeft
    change Tendsto (DynamicalRays.rayPt (fun v=>globalChi d hd v.1 v.2) a (phaseAngle S.A)) (𝓝[>] 0) (𝓝 S.x) at h
    exact h.congr' (Eventually.of_forall fun t=>by rw [actualPeriodicRay,dite_eq_left S.aM])
  obtain ⟨Y,hYa,_,hY⟩:=actual_wake_full_mark_period_consistent hd E hE (norm_phaseAngle S.A) S.pos S.AP
    S.wake_open S.wake_preconnected S.wakeColand S.aWake S.xExact hAL
  obtain ⟨z,hz,_,hYL,_⟩:=actual_canonical_divider_root_limit hd S.q_ge E hE S.centerExact S.rootInCenterClosure
    S.rootExact S.rootPrimitive S.AB S.short S.leftRay S.rightRay S.AP
      (hYa.continuousOn.mono sdiff_subset) (fun c hc=>⟨S.pos,(show IsPeriodicPt (criticalIter d c) p (Y c)
        from (hY c hc.1).1.periodic.2).mul_const q⟩) (fun c hc=>(hY c hc.1).2.2)
  exact ⟨Y,hYa,hY,z,hz,hYL⟩

end Stage
end GeneralMultibrot.ActualSatelliteCopyStage

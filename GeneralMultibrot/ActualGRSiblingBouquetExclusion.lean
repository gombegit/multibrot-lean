/- Actual older little fill avoids every second-stage phase of distinct
residue, including at the third root. Uses complete value-phase
intersection theorem and exact lower-period-point exclusion, not the
center-only petal model or an assumed positive separation. -/
module
public import GeneralMultibrot.ActualGRStageSemicontinuity
public import GeneralMultibrot.ActualNestedNarrowValueSurvivors
public import GeneralMultibrot.ActualFullWakeSeparatedReturn
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualGRStageSemicontinuity GeneralMultibrot.ActualSatelliteCopyStage
open GeneralMultibrot.ActualConsecutiveSatelliteChainFull GeneralMultibrot.ActualNestedNarrowValueSurvivors
open GeneralMultibrot.ActualFullWakeSeparatedReturn GeneralMultibrot.ActualRawPhaseCapture
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.ActualShortestPortraitSector
namespace GeneralMultibrot.ActualGRSiblingBouquetExclusion
set_option maxHeartbeats 1700000

/-- At any nonroot parameter of the younger genuine copy, the old
critical-zero little set is disjoint from all true younger phases in
nonzero old residues. The only possible old phase intersection is at
an old lower-period divider, and the new survivor excludes its whole
orbit. This gives the physical reference collar separation. -/
theorem actual_older_fill_excludes_sibling_younger_phase {d:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a:ℂ}{p q s:ℕ}(P:Stage hd E a p q)(C:Stage hd E a (p*q) s)
    {c:ℂ}(hc:c∈C.copy)(hne:c≠C.r){j:ℕ}(hj:j<(p*q)*s)(hmod:j%(p*q)≠0):
    Disjoint (stageZeroSurvivor P c) ((criticalIter d c)^[j] '' stageZeroSurvivor C c):=by
  let f:=criticalIter d c
  let n:=p*q
  let m:=n*s
  have hp:0<p:=P.xExact.1
  have hn:0<n:=P.pos
  have hpn:p<n:=by dsimp [n];nlinarith[P.q_ge]
  have hnm:n<m:=by dsimp [m];nlinarith[C.q_ge]
  obtain ⟨hInc,hWake,_⟩:=actual_consecutive_satellite_copies_nested_full hd E hE P C
  have hnP:c≠P.r:=fun he=>P.root_not_wake (he ▸ hWake hc)
  obtain ⟨y,hy,hyR,hyA,hyB,hSame,hcS,Lp,hUp,hVcp,hVbp,hVfp,hSkipp,h0p,
    hyK,hcK,hKCon,hKP,hSide,hEqP,hSepP,hLowerP⟩:=
    actual_wake_narrow_copy_separated_returns hd P.q_ge E hE P.aM P.xExact P.xRep P.AB P.B1 P.aLeft P.aRight
      P.AP P.BP P.AM P.shortest P.excluded P.leftRay P.rightRay P.aWake P.wakeColand c (hInc hc) hnP
  obtain ⟨w,hw,hwR,hwA,hwB,hcS',Lc,hUc,hVcc,hVbc,hVfc,hSkipc,h0c,
    hwK,hcK',hKCon',hKGl,hEqC,hRetC,hLowerC⟩:=C.phase hE hc hne
  let Kp:=f '' littleFill Lp
  let Kc:=f '' littleFill Lc
  have hZeroP:stageZeroSurvivor P c=littleFill Lp:=by
    unfold stageZeroSurvivor stageValueSurvivor
    rw [←hEqP]
    exact actual_first_phase_fill_full_preimage hd hn Lp hUp h0p
  have hZeroC:stageZeroSurvivor C c=littleFill Lc:=by
    unfold stageZeroSurvivor stageValueSurvivor
    rw [←hEqC]
    exact actual_first_phase_fill_full_preimage hd C.pos Lc hUc h0c
  have hVsub:Kc⊆Kp:=by
    intro z hz
    change z∈f '' littleFill Lp
    rw [hEqP]
    intro i
    have hcz:∀l:ℕ,(f^[m])^[l] z∈closure (ActualNarrowPuzzleRegion.narrowPuzzle hd c m C.A C.B):=by
      exact (Set.ext_iff.1 hEqC z).mp hz
    exact subset_closure (actual_nested_narrow_value_survivors hd E hE P C (C.connected hE) hc hne hcz i)
  have hRetP:MapsTo (f^[n]) Kp Kp:=by
    rintro _ ⟨z,hz,rfl⟩
    rw [show (f^[n]) (f z)=f ((f^[n]) z) from by rw [←iterate_succ_apply,iterate_succ_apply']]
    exact mem_image_of_mem _ (littleFill_return_invariant Lp hz)
  have hYavoid:y∉(f^[j]) '' Kc:=by
    rintro ⟨z,hz,hzy⟩
    let u:=orbitPoint d c y (m-j)
    have hUeq:u=(f^[m]) z:=by
      change (f^[m-j]) y=(f^[m]) z
      rw [←hzy,←iterate_add_apply,show m-j+j=m by dsimp[m,n] at hj ⊢;omega]
    have hu: u∈Kc:=hUeq.symm ▸ hRetC hz
    have huP:ExactPeriodicPoint d c u p:=exact_periodic_shift hy (m-j)
    have huW:u=w:=hLowerC u hu p hp (hpn.trans hnm) huP.periodic.2
    have he:=huP.2
    rw [huW,hw.2] at he
    omega
  have hImage:(f^[j]) '' Kc⊆(f^[j%n]) '' Kp:=by
    rintro _ ⟨z,hz,rfl⟩
    have he:j%n+n*(j/n)=j:=Nat.mod_add_div j n
    have hF:(f^[j]) z=(f^[j%n]) ((f^[n])^[j/n] z):=by
      conv_lhs => rw [←he,iterate_add_apply,iterate_mul]
    rw [hF]
    exact mem_image_of_mem _ ((hRetP.iterate (j/n)) (hVsub hz))
  rw [hZeroP,hZeroC]
  apply disjoint_left.2
  intro z hzP hzC
  obtain ⟨u,hu,he⟩:=hzC
  have h1:f z∈Kp:=mem_image_of_mem _ hzP
  have h2:f z∈(f^[j]) '' Kc:=by
    refine ⟨f u,mem_image_of_mem _ hu,?_⟩
    rw [←he,←iterate_succ_apply,iterate_succ_apply']
  have h3:f z∈(f^[j%n]) '' Kp:=hImage h2
  have hmodpos:0<j%n:=Nat.pos_of_ne_zero hmod
  have hmodlt:j%n<n:=Nat.mod_lt _ hn
  have heq:f z=y:=mem_singleton_iff.1 (hSepP (j%n) hmodpos hmodlt ⟨h1,h3⟩)
  exact hYavoid (heq ▸ h2)
end GeneralMultibrot.ActualGRSiblingBouquetExclusion

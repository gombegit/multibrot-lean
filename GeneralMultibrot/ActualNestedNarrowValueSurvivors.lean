/-
Exact physical value-little-fill inclusion for consecutive genuine
satellite returns. This is strictly stronger than parameter-copy
nesting or a single divider-anchor inclusion: EVERY survivor of
the younger return lies in the older OPEN value puzzle on EVERY
older return iterate. Thus any actual separated LittleReturn
having the verified survivor equality has its younger actual
value fill in the actual older value fill.
-/
module
public import GeneralMultibrot.ActualSatelliteCopyNestingStrong

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualSatelliteCopyNestingStrong
open GeneralMultibrot.ActualNarrowChildAnchor GeneralMultibrot.ActualNarrowPuzzleRegion
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualNestedNarrowValueSurvivors
set_option maxHeartbeats 1800000

theorem actual_nested_narrow_value_survivors {d p q s:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a:ℂ}(P:Stage hd E a p q)(C:Stage hd E a (p*q) s)
    (hConn:IsConnected C.copy){c z:ℂ}(hc:c∈C.copy)(hne:c≠C.r)
    (hz:∀j:ℕ,((criticalIter d c)^[(p*q)*s])^[j] z∈closure (narrowPuzzle hd c ((p*q)*s) C.A C.B)):
    ∀ j:ℕ,((criticalIter d c)^[p*q])^[j] z∈narrowPuzzle hd c (p*q) P.A P.B:=by
  let n:=p*q
  let m:=n*s
  have hp:0<p:=P.xExact.1
  have hpn:p<n:=by dsimp [n];nlinarith [P.q_ge]
  have hnm:n<m:=by dsimp [m];nlinarith [C.q_ge,P.pos]
  obtain ⟨hInc,hNest,X,hXc,_,hX⟩:=actual_consecutive_satellite_copies_nested_strong hd E hE P C hConn
  have hcM:c∈multibrotSet d:=hc.1
  obtain ⟨y,hy,hyRep,hyA,hyB,_,_,_,_⟩:=P.mark hE hcM (hNest hc)
  obtain ⟨w,hw,hwRep,hwA,hwB,_,L,_,_,_,_,_,_,hwK,hcK,hKCon,hKGl,hKEq,hKRet,hKLower⟩:=
    C.phase hE hc hne
  have hx:X c=w:=tendsto_nhds_unique ((hX c hc).2.2 hne).1 hwA
  have hyw:y≠w:=by
    intro he
    have hh:=hw.2
    rw [←he,hy.2] at hh
    omega
  let K:=criticalIter d c '' littleFill L
  have hyNot:y∉K:=by
    intro hyK
    exact hyw (hKLower y hyK p hp (hpn.trans hnm) hy.periodic.2)
  have hyN:orbitPoint d c y n=y:=(show IsPeriodicPt (criticalIter d c) p y from hy.periodic.2).mul_const q
  have hwW:w∈narrowPuzzle hd c n P.A P.B:=hx ▸ (hX c hc).2.1
  have hAll:=actual_narrow_child_anchor_traps_all_old_returns hd (by have:=C.q_ge;omega:0<s) hcM
    P.AB P.B1 hyA hyB P.AP hyN hw.periodic.2 hKCon hKGl hcK hwK hyNot hwW hKRet
  have hzK:z∈K:=by
    change z∈criticalIter d c '' littleFill L
    rw [hKEq]
    exact hz
  exact fun j=>hAll j (mem_image_of_mem _ hzK)

theorem actual_triple_satellite_anchor_in_older_value_survivors {d p q s t:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a:ℂ}(P:Stage hd E a p q)(C:Stage hd E a (p*q) s)(D:Stage hd E a ((p*q)*s) t)
    (hC:IsConnected C.copy)(hD:IsConnected D.copy):
    D.copy⊆C.copy ∧ D.copy⊆C.wake ∧
      ∃ X:ℂ→ℂ,ContinuousOn X D.copy∧
        cycleMultiplier d D.r (X D.r) ((p*q)*s)=cycleMultiplier d D.r D.rootPoint ((p*q)*s)∧
        ∀ c∈D.copy,ExactPeriodicPoint d c (X c) ((p*q)*s)∧
          X c∈narrowPuzzle hd c ((p*q)*s) C.A C.B∧
          (∀ j:ℕ,((criticalIter d c)^[p*q])^[j] (X c)∈narrowPuzzle hd c (p*q) P.A P.B)∧
          (c≠D.r→D.A∈landingAngles d hd c (X c)∧D.B∈landingAngles d hd c (X c)):=by
  obtain ⟨hInc,hNest,X,hXc,hRoot,hX⟩:=actual_consecutive_satellite_copies_nested_strong hd E hE C D hD
  refine ⟨hInc,hNest,X,hXc,hRoot,?_⟩
  intro c hc
  have hcC:c∈C.copy:=hInc hc
  have hne:c≠C.r:=fun he=>C.root_not_wake (he ▸ hNest hc)
  have hPer:ExactPeriodicPoint d c (X c) ((p*q)*s):=(hX c hc).1
  have hFix:IsFixedPt ((criticalIter d c)^[(p*q)*s]) (X c):=hPer.periodic.2
  have hz:∀j:ℕ,((criticalIter d c)^[(p*q)*s])^[j] (X c)∈closure (narrowPuzzle hd c ((p*q)*s) C.A C.B):=by
    intro j
    rw [hFix.iterate j]
    exact subset_closure (hX c hc).2.1
  exact ⟨hPer,(hX c hc).2.1,actual_nested_narrow_value_survivors hd E hE P C hC hcC hne hz,(hX c hc).2.2⟩

end GeneralMultibrot.ActualNestedNarrowValueSurvivors

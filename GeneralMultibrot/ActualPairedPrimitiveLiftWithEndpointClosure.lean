/-
Simultaneous trapped primitive returns in the SAME two normalized
charts preserve the genuine global higher-eventual-mark invariant.
The proof tests membership along every iterate of each physical
future mark in a common actual normalized pulled-ray puzzle graph.
No common model angle normalization, symbolic tuning, or MLC.
-/
module
public import GeneralMultibrot.ActualPrimitiveSmallCap

public import GeneralMultibrot.ActualPairedPrimitiveLift
public import GeneralMultibrot.ActualPeriodicLandingClosureInvariant

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPrimitiveLiftTrackedReturn
open GeneralMultibrot.ActualPrimitiveSmallCap GeneralMultibrot.ActualPairedPrimitiveNest
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualEventualMarkedSurvivorTransfer
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualEventualPreimageCutSide
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualPairedPrimitiveLift
open GeneralMultibrot.ActualPeriodicLandingClosureInvariant
open GeneralMultibrot.ActualPrimitiveStepPeriodicEndpoint
namespace GeneralMultibrot.ActualPairedPrimitiveLiftWithEndpointClosure
set_option maxHeartbeats 4000000

/-- A genuine trapped central primitive principal stage produces a new
strong paired actual global return, of strictly larger common physical
period n*s, retaining the original higher eventual mark invariants. -/
theorem actual_paired_trapped_primitive_lift_with_endpoint_closure {d n D s:ℕ} (hd:2≤d) (hs:2≤s)
    {a b:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
    {S:StrongPairedReturn d hd a b n} (C:SharedRelativeCharts S)
    {R R':ℝ} (hR:0 < R) (hR':0 < R')
    (hShieldA:Disjoint (closure (centralPiece hd C.Ca.a (C.Ca.J C.x) R (D+1)))
      (completeRaySet hd C.Ca.a (pulledPhases d D (actualLandedPhases d hd C.Ca.a (C.Ca.J C.x)))))
    (hShieldB:Disjoint (closure (centralPiece hd C.Cb.a (C.Cb.J C.y) R' (D+1)))
      (completeRaySet hd C.Cb.a (pulledPhases d D (actualLandedPhases d hd C.Cb.a (C.Cb.J C.y)))))
    (hRet:criticalOrbit d C.Ca.a s∈centralPiece hd C.Ca.a (C.Ca.J C.x) R (D+1))
    (hFirst:∀i:ℕ,0 < i→i < s→criticalOrbit d C.Ca.a i∉centralPiece hd C.Ca.a (C.Ca.J C.x) R (D+1))
    (hTrap:∀j:ℕ,criticalOrbit d C.Ca.a (s*j)∈centralPiece hd C.Ca.a (C.Ca.J C.x) R (D+1+s))
    (hOldA:PeriodicLandingClosed hd a (littleFill S.base.left.L))
    (hOldB:PeriodicLandingClosed hd b (littleFill S.base.right.L)):
    ∃Snew:StrongPairedReturn d hd a b (n*s),
      littleFill Snew.base.left.L⊆littleFill S.base.left.L∧littleFill Snew.base.right.L⊆littleFill S.base.right.L∧
      ∃Na:LittleReturn d C.Ca.a s,∃Nb:LittleReturn d C.Cb.a s,
        (0:ℂ)∈littleFill Na∧(0:ℂ)∈littleFill Nb∧C.Ca.J '' littleFill Snew.base.left.L=littleFill Na∧
        C.Cb.J '' littleFill Snew.base.right.L=littleFill Nb∧
        (∀i < s,∀j < s,i≠j→Disjoint ((criticalIter d C.Ca.a)^[i] '' littleFill Na)
          ((criticalIter d C.Ca.a)^[j] '' littleFill Na))∧
        (∀i < s,∀j < s,i≠j→Disjoint ((criticalIter d C.Cb.a)^[i] '' littleFill Nb)
          ((criticalIter d C.Cb.a)^[j] '' littleFill Nb))∧
      PeriodicLandingClosed hd a (littleFill Snew.base.left.L)∧
      PeriodicLandingClosed hd b (littleFill Snew.base.right.L):=by
  have hTab(m j:ℕ):criticalOrbit d C.Ca.a j∈centralPiece hd C.Ca.a (C.Ca.J C.x) R m↔
      criticalOrbit d C.Cb.a j∈centralPiece hd C.Cb.a (C.Cb.J C.y) R' m:=by
    simpa only [centralPiece,criticalOrbit_zero] using actual_shared_relative_chart_tableau hd ha hb hCut C m 0 j
      (show 0 < R/(d:ℝ)^m by positivity) (show 0 < R'/(d:ℝ)^m by positivity)
  have hRetB:=(hTab (D+1) s).1 hRet
  have hFirstB(i:ℕ)(hi:0 < i)(his:i < s):criticalOrbit d C.Cb.a i∉centralPiece hd C.Cb.a (C.Cb.J C.y) R' (D+1):=
    fun e=>hFirst i hi his ((hTab (D+1) i).2 e)
  have hTrapB(j:ℕ):=(hTab (D+1+s) (s*j)).1 (hTrap j)
  obtain ⟨Ra,hRa,hRaLe,Na,hVa,hUa,hEqA,h0A,hCA,hBA,hFA,hSkipA,hCapA,hPrimA⟩:=
    actual_trapped_primitive_branch_small_cap hd (show 0 < s by omega) C.Ca C.hxMod hR hShieldA hRet hFirst hTrap
  obtain ⟨Rb,hRb,hRbLe,Nb,hVb,hUb,hEqB,h0B,hCB,hBB,hFB,hSkipB,hCapB,hPrimB⟩:=
    actual_trapped_primitive_branch_small_cap hd (show 0 < s by omega) C.Cb C.hyMod hR' hShieldB hRetB hFirstB hTrapB
  obtain ⟨Ta,hNestA,hImgA,_,_⟩:=actual_lift_primitive_tracked_return hd S.base.hn (show 0 < s by omega)
    S.base.left C.Ca Na hEqA h0A hCA hBA hFA hSkipA hCapA hPrimA
  obtain ⟨Tb,hNestB,hImgB,_,_⟩:=actual_lift_primitive_tracked_return hd S.base.hn (show 0 < s by omega)
    S.base.right C.Cb Nb hEqB h0B hCB hBB hFB hSkipB hCapB hPrimB
  have hlt:n < n*s:=by have h:=Nat.mul_le_mul_left n hs;have hn:=S.base.hn;omega
  have haV:littleFill S.base.left.L⊆S.base.left.L.V:=
    (littleFill_subset_U S.base.left.L).trans (subset_closure.trans S.base.left.L.closureIn)
  have hbV:littleFill S.base.right.L⊆S.base.right.L.V:=
    (littleFill_subset_U S.base.right.L).trans (subset_closure.trans S.base.right.L.closureIn)
  have hA(z:ℂ)(hz:z∈littleFill S.base.left.L):z∈littleFill Ta.L↔C.Ca.J z∈littleFill Na:=by
    constructor
    · intro h;exact hImgA ▸ mem_image_of_mem C.Ca.J h
    · intro h
      obtain ⟨w,hw,he⟩:(C.Ca.J z)∈C.Ca.J '' littleFill Ta.L:=hImgA.symm ▸ h
      exact C.Ca.Ji (haV (hNestA hw)) (haV hz) he ▸ hw
  have hB(w:ℂ)(hw:w∈littleFill S.base.right.L):w∈littleFill Tb.L↔C.Cb.J w∈littleFill Nb:=by
    constructor
    · intro h;exact hImgB ▸ mem_image_of_mem C.Cb.J h
    · intro h
      obtain ⟨z,hz,he⟩:(C.Cb.J w)∈C.Cb.J '' littleFill Tb.L:=hImgB.symm ▸ h
      exact C.Cb.Ji (hbV (hNestB hz)) (hbV hw) he ▸ hz
  have hForward:EventualMarkTransfer (n:=n*s) hd a b (littleFill Ta.L) (littleFill Tb.L):=by
    intro m r k p hr hmk hnp u z w hu hzP hzL hwL hz
    have hzOld:=hNestA hz
    have hwOld:=S.forward hr hmk ((hlt.trans_le hnp).le) hu hzP hzL hwL hzOld
    exact (hB w hwOld).2 ((actual_primitive_model_survivor_membership hd hr ha hb hCut C Na Nb hRa hRb
      hUa hUb hu hzP (hlt.trans_le hnp) hzOld hwOld hzL hwL).1 ((hA z hzOld).1 hz))
  have hBackward:EventualMarkTransfer (n:=n*s) hd b a (littleFill Tb.L) (littleFill Ta.L):=by
    intro m r k p hr hmk hnp u w z hu hwP hwL hzL hw
    have hwOld:=hNestB hw
    have hzOld:=S.backward hr hmk ((hlt.trans_le hnp).le) hu hwP hwL hzL hwOld
    have hzP:=actual_common_eventual_cycle_period hd hr hb ha (indistinguishable_symm hCut) hu hmk hwP hwL hzL
    exact (hA z hzOld).2 ((actual_primitive_model_survivor_membership hd hr ha hb hCut C Na Nb hRa hRb
      hUa hUb hu hzP (hlt.trans_le hnp) hzOld hwOld hzL hwL).2 ((hB w hwOld).1 hw))
  let B:PairedReturn d hd a b (n*s):=⟨Nat.mul_pos S.base.hn (by omega),Ta,Tb,eventualMarkTransfer_periodic hForward⟩
  let Tnew:StrongPairedReturn d hd a b (n*s):=⟨B,hForward,hBackward⟩
  obtain ⟨M,hM⟩:=actual_shared_relative_puzzle_marking hd ha hb hCut C (D+1+s)
  have hShieldA':Disjoint (closure (centralPiece hd C.Ca.a (C.Ca.J C.x) Ra (D+1)))
      (completeRaySet hd C.Ca.a (pulledPhases d D (actualLandedPhases d hd C.Ca.a (C.Ca.J C.x)))):=
    hShieldA.mono_left (closure_mono (actual_central_piece_mono_height hd hRaLe))
  have hShieldB':Disjoint (closure (centralPiece hd C.Cb.a (C.Cb.J C.y) Rb (D+1)))
      (completeRaySet hd C.Cb.a (pulledPhases d D (actualLandedPhases d hd C.Cb.a (C.Cb.J C.y)))):=
    hShieldB.mono_left (closure_mono (actual_central_piece_mono_height hd hRbLe))
  have hNewA:PeriodicLandingClosed hd a (littleFill Ta.L):=by
    intro p w u hp hw E hE hEK hu hLand
    have hwOld:=hOldA hp hw hE (fun v hv=>by
      obtain ⟨z,hz,hzL⟩:=hEK v hv
      exact ⟨z,hNestA hz,hzL⟩) hu hLand
    exact actual_shielded_primitive_step_periodic_angle_landing hd (show 0<s by omega) hp ha
      M C.hxMod hRa hShieldA' Na hUa Ta hNestA hImgA hwOld hw hE hEK hu hLand
  have hNewB:PeriodicLandingClosed hd b (littleFill Tb.L):=by
    intro p w u hp hw E hE hEK hu hLand
    have hwOld:=hOldB hp hw hE (fun v hv=>by
      obtain ⟨z,hz,hzL⟩:=hEK v hv
      exact ⟨z,hNestB hz,hzL⟩) hu hLand
    exact actual_shielded_primitive_step_periodic_angle_landing hd (show 0<s by omega) hp hb
      (reverseMarking M) C.hyMod hRb hShieldB' Nb hUb Tb hNestB hImgB hwOld hw hE hEK hu hLand
  exact ⟨Tnew,hNestA,hNestB,Na,Nb,h0A,h0B,hImgA,hImgB,hPrimA,hPrimB,hNewA,hNewB⟩

end GeneralMultibrot.ActualPairedPrimitiveLiftWithEndpointClosure

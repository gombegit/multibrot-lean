/-
Simultaneous trapped primitive returns in the SAME two normalized
charts preserve the genuine global higher-eventual-mark invariant.
The proof tests membership along every iterate of each physical
future mark in a common actual normalized pulled-ray puzzle graph.
No common model angle normalization, symbolic tuning, or MLC.
-/
module
public import GeneralMultibrot.ActualPrimitiveSmallCap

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
namespace GeneralMultibrot.ActualPairedPrimitiveLift
set_option maxHeartbeats 4000000

/-- Every higher-period eventual marked point in an old little Julia
set has every physical product-return iterate tested by the SAME
relative central-puzzle incidence. Hence actual new model fills agree
in membership, at any positive independent cap heights. -/
theorem actual_primitive_model_survivor_membership {d n s m h r k p:ℕ} (hd:2≤d) (hr:0 < r)
    {a b z w u:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
    {S:StrongPairedReturn d hd a b n} (C:SharedRelativeCharts S)
    (Na:LittleReturn d C.Ca.a s) (Nb:LittleReturn d C.Cb.a s)
    {R R':ℝ} (hR:0 < R) (hR':0 < R')
    (hUa:Na.U=centralPiece hd C.Ca.a (C.Ca.J C.x) R m)
    (hUb:Nb.U=centralPiece hd C.Cb.a (C.Cb.J C.y) R' m)
    (hu:u∈eventualPhaseSet d h r) (hzP:ExactPeriodicPoint d a (orbitPoint d a z k) p) (hnp:n < p)
    (hz:z∈littleFill S.base.left.L) (hw:w∈littleFill S.base.right.L)
    (hzL:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) a u) (𝓝[>] 0) (𝓝 z))
    (hwL:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) b u) (𝓝[>] 0) (𝓝 w)):
    C.Ca.J z∈littleFill Na↔C.Cb.J w∈littleFill Nb:=by
  have equiv(j:ℕ):
      ((criticalIter d C.Ca.a)^[s])^[j] (C.Ca.J z)∈Na.U↔
      ((criticalIter d C.Cb.a)^[s])^[j] (C.Cb.J w)∈Nb.U:=by
    let l:=n*(s*j)
    let za:=orbitPoint d a z l
    let wb:=orbitPoint d b w l
    have hK(ξ:ℂ)(v:ℂ)(L:LittleReturn d ξ n)(hv:v∈littleFill L)(i:ℕ):
        ((criticalIter d ξ)^[n])^[i] v∈littleFill L:=by
      induction i with
      | zero=>exact hv
      | succ i ih=>rw [iterate_succ_apply'];exact littleFill_return_invariant L ih
    have hzaK:za∈littleFill S.base.left.L:=by
      dsimp [za,l,orbitPoint];rw [iterate_mul]
      exact hK a z S.base.left.L hz (s*j)
    have hwbK:wb∈littleFill S.base.right.L:=by
      dsimp [wb,l,orbitPoint];rw [iterate_mul]
      exact hK b w S.base.right.L hw (s*j)
    have hzaP:ExactPeriodicPoint d a (orbitPoint d a za k) p:=by
      dsimp [za];rw [←orbitPoint_add]
      exact exact_eventual_period_later hzP (Nat.le_add_right _ _)
    have hzaL:=image_ray_lands hd (globalChart d hd) ha.1 hu.1 l hzL
    have hwbL:=image_ray_lands hd (globalChart d hd) hb.1 hu.1 l hwL
    have haJ:C.Ca.J za=((criticalIter d C.Ca.a)^[s])^[j] (C.Ca.J z):=by
      dsimp [za,l,orbitPoint]
      simpa only [←iterate_mul] using actual_old_fill_iterate_conjugacy C.Ca hz (s*j)
    have hbJ:C.Cb.J wb=((criticalIter d C.Cb.a)^[s])^[j] (C.Cb.J w):=by
      dsimp [wb,l,orbitPoint]
      simpa only [←iterate_mul] using actual_old_fill_iterate_conjugacy C.Cb hw (s*j)
    have e:=actual_shared_relative_chart_protected_mark hd hr ha hb hCut C
      (eventualPhaseSet_pow_forward hu l) hzaP hnp hzaK hwbK hzaL hwbL m
        (show 0 < R/(d:ℝ)^m by positivity) (show 0 < R'/(d:ℝ)^m by positivity)
    rw [←haJ,←hbJ,hUa,hUb]
    exact e
  change (∀j:ℕ,((criticalIter d C.Ca.a)^[s])^[j] (C.Ca.J z)∈Na.U)↔
    (∀j:ℕ,((criticalIter d C.Cb.a)^[s])^[j] (C.Cb.J w)∈Nb.U)
  exact ⟨fun h j=>(equiv j).1 (h j),fun h j=>(equiv j).2 (h j)⟩

/-- A genuine trapped central primitive principal stage produces a new
strong paired actual global return, of strictly larger common physical
period n*s, retaining the original higher eventual mark invariants. -/
theorem actual_paired_trapped_primitive_lift {d n D s:ℕ} (hd:2≤d) (hs:2≤s)
    {a b:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
    {S:StrongPairedReturn d hd a b n} (C:SharedRelativeCharts S)
    {R R':ℝ} (hR:0 < R) (hR':0 < R')
    (hShieldA:Disjoint (closure (centralPiece hd C.Ca.a (C.Ca.J C.x) R (D+1)))
      (completeRaySet hd C.Ca.a (pulledPhases d D (actualLandedPhases d hd C.Ca.a (C.Ca.J C.x)))))
    (hShieldB:Disjoint (closure (centralPiece hd C.Cb.a (C.Cb.J C.y) R' (D+1)))
      (completeRaySet hd C.Cb.a (pulledPhases d D (actualLandedPhases d hd C.Cb.a (C.Cb.J C.y)))))
    (hRet:criticalOrbit d C.Ca.a s∈centralPiece hd C.Ca.a (C.Ca.J C.x) R (D+1))
    (hFirst:∀i:ℕ,0 < i→i < s→criticalOrbit d C.Ca.a i∉centralPiece hd C.Ca.a (C.Ca.J C.x) R (D+1))
    (hTrap:∀j:ℕ,criticalOrbit d C.Ca.a (s*j)∈centralPiece hd C.Ca.a (C.Ca.J C.x) R (D+1+s)):
    ∃Snew:StrongPairedReturn d hd a b (n*s),
      littleFill Snew.base.left.L⊆littleFill S.base.left.L∧littleFill Snew.base.right.L⊆littleFill S.base.right.L∧
      ∃Na:LittleReturn d C.Ca.a s,∃Nb:LittleReturn d C.Cb.a s,
        (0:ℂ)∈littleFill Na∧(0:ℂ)∈littleFill Nb∧C.Ca.J '' littleFill Snew.base.left.L=littleFill Na∧
        C.Cb.J '' littleFill Snew.base.right.L=littleFill Nb∧
        (∀i < s,∀j < s,i≠j→Disjoint ((criticalIter d C.Ca.a)^[i] '' littleFill Na)
          ((criticalIter d C.Ca.a)^[j] '' littleFill Na))∧
        (∀i < s,∀j < s,i≠j→Disjoint ((criticalIter d C.Cb.a)^[i] '' littleFill Nb)
          ((criticalIter d C.Cb.a)^[j] '' littleFill Nb)):=by
  have hTab(m j:ℕ):criticalOrbit d C.Ca.a j∈centralPiece hd C.Ca.a (C.Ca.J C.x) R m↔
      criticalOrbit d C.Cb.a j∈centralPiece hd C.Cb.a (C.Cb.J C.y) R' m:=by
    simpa only [centralPiece,criticalOrbit_zero] using actual_shared_relative_chart_tableau hd ha hb hCut C m 0 j
      (show 0 < R/(d:ℝ)^m by positivity) (show 0 < R'/(d:ℝ)^m by positivity)
  have hRetB:=(hTab (D+1) s).1 hRet
  have hFirstB(i:ℕ)(hi:0 < i)(his:i < s):criticalOrbit d C.Cb.a i∉centralPiece hd C.Cb.a (C.Cb.J C.y) R' (D+1):=
    fun e=>hFirst i hi his ((hTab (D+1) i).2 e)
  have hTrapB(j:ℕ):=(hTab (D+1+s) (s*j)).1 (hTrap j)
  obtain ⟨Ra,hRa,_,Na,hVa,hUa,hEqA,h0A,hCA,hBA,hFA,hSkipA,hCapA,hPrimA⟩:=
    actual_trapped_primitive_branch_small_cap hd (show 0 < s by omega) C.Ca C.hxMod hR hShieldA hRet hFirst hTrap
  obtain ⟨Rb,hRb,_,Nb,hVb,hUb,hEqB,h0B,hCB,hBB,hFB,hSkipB,hCapB,hPrimB⟩:=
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
  exact ⟨Tnew,hNestA,hNestB,Na,Nb,h0A,h0B,hImgA,hImgB,hPrimA,hPrimB⟩

end GeneralMultibrot.ActualPairedPrimitiveLift

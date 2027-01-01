/- All actual global rays at the ORIGINAL selected d-rank
fiber correspond to all actual model rays in the SAME fixed
prefix chart. The remaining absolute return is first promoted
to the literal full return by the checked critical-free value
phase shift. Its periodic target is the already selected
relative old orbit mark. Singleton full match and exact true
preperiodic inverse access then exhaust every rank ray. -/
module
public import GeneralMultibrot.ActualB13RelativePreperiodicFullMatch
public import GeneralMultibrot.ActualB13OriginalRawFiberRayCensus
public import GeneralMultibrot.ActualRawStripRelativeFiber
public import GeneralMultibrot.ActualB13RelativeStageExactModelOldMarks
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualCompleteRawStrip GeneralMultibrot.ActualRawStripRelativeFiber
open GeneralMultibrot.ActualALHybridCompleteMarks GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualFiniteLandingPortrait GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3400000

theorem actual_global_mark_match_restrict_singleton {d:ℕ}(hd:2≤d)
    {a b:ℂ}{J:ℂ→ℂ}{X M:Set ℂ}(hJi:InjOn J X)
    (h:TrueGlobalMarkMatch hd a b J X M){w:ℂ}(hw:w∈X)(hJw:J w∈M):
    TrueGlobalMarkMatch hd a b J {w} {J w}:=by
  constructor
  · rintro ⟨u,z⟩ ⟨hu,hz,hL⟩
    have he:z=w:=mem_singleton_iff.1 hz
    subst z
    obtain ⟨v,hv,hEq,hLim⟩:=h.1 (u,w) ⟨hu,hw,hL⟩
    exact ⟨v,⟨hv.1,mem_singleton_iff.2 hEq,hv.2.2⟩,hEq,hLim⟩
  · rintro ⟨v,z⟩ ⟨hv,hz,hL⟩
    have he:z=J w:=mem_singleton_iff.1 hz
    subst z
    obtain ⟨u,hu,hEq,hLim⟩:=h.2 (v,J w) ⟨hv,hJw,hL⟩
    have huW:u.2=w:=hJi hu.2.1 hw hEq.symm
    exact ⟨u,⟨hu.1,mem_singleton_iff.2 huW,hu.2.2⟩,hEq,hLim⟩

theorem actual_original_raw_fiber_full_match {d N n t p:ℕ}(hd:2≤d)
    (hN:0<N)(hn:0<n)(ht:t<N*n)
    {a y:ℂ}(ha:a∈RepellingInfinite d)
    (T:TrackedReturn d hd a N)(Ca:ModelChart T)
    (P:MarkedReturnData d (N*n) a)
    (hy:ExactPeriodicPoint d a y p)(hYPer:(criticalIter d a)^[N*n] y=y)
    (hyK:y∈criticalIter d a '' littleFill P.L)
    {A B H:ℝ}{W:Set ℂ}(R:MarkedStrip hd a (N*n-t) y A B H ((criticalIter d a)^[t+1] '' littleFill P.L) W)
    (hA:A∈landingAngles d hd a y)(hFix:(phaseAngle A)^(d^(N*n))=phaseAngle A)
    (hCsub:(criticalIter d a)^[t+1] '' littleFill P.L⊆littleFill T.L)
    {V V':Set ℂ}(hV:V⊆littleFill T.L)
    (hMatch:TrueGlobalMarkMatch hd a Ca.a Ca.J V V')
    (hwV:(criticalIter d a)^[t] y∈V)(hwV':Ca.J ((criticalIter d a)^[t] y)∈V'):
    TrueGlobalMarkMatch hd a Ca.a Ca.J (range R.x) (Ca.J '' range R.x):=by
  let f:=criticalIter d a
  let w:=f^[t] y
  let K:=f^[t+1] '' littleFill P.L
  have hAbs:0<N*n:=Nat.mul_pos hN hn
  have hFiber:range R.x={z∈K|f^[N*n] z=w}:=
    R.filled_fiber.trans (actual_value_phase_relative_fiber_eq hd hAbs ht P.L P.component P.connected
      P.bounded P.full P.skip P.zero hyK)
  have hwT:w∈littleFill T.L:=hV hwV
  have hwPer:orbitPoint d a w (N*n)=w:=by
    change f^[N*n] (f^[t] y)=f^[t] y
    rw[←iterate_add_apply,Nat.add_comm,iterate_add_apply,hYPer]
  have hwExact:ExactPeriodicPoint d a w p:=exact_periodic_shift hy t
  have hwμ:cycleMultiplier d a w p≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans (ha.2.1 _ _ hwExact.periodic)).ne')
  let u:ℂ:=(phaseAngle A)^(d^t)
  have hu:‖u‖=1:=by simp[u,norm_phaseAngle]
  have huFix:u^(d^(N*n))=u:=by dsimp[u];rw[←pow_mul,Nat.mul_comm,pow_mul,hFix]
  have huLand:Tendsto (rayPt (fun z=>globalChi d hd z.1 z.2) a u) (𝓝[>]0) (𝓝 w):=
    image_ray_lands hd (globalChart d hd) ha.1 (norm_phaseAngle A) t hA
  have hPhase:∀v:ℂ,‖v‖=1→Tendsto (rayPt (fun z=>globalChi d hd z.1 z.2) a v) (𝓝[>]0) (𝓝 w)→
      v^(d^(N*n))=v:=fun v hv hvL=>periodic_anchor_forces_every_landing_phase hd ha.1 hwExact hwμ hAbs hu hv huLand hvL huFix
  have hSub:littleFill T.L⊆T.L.V:=(littleFill_subset_U _).trans (subset_closure.trans T.L.closureIn)
  have hJi:InjOn Ca.J V:=Ca.Ji.mono (hV.trans hSub)
  have hMark:TrueGlobalMarkMatch hd a Ca.a Ca.J {w} {Ca.J w}:=
    actual_global_mark_match_restrict_singleton hd hJi hMatch hwV hwV'
  let X:=range R.x
  have hSingleton(i:Fin d):TrueGlobalMarkMatch hd a Ca.a Ca.J {R.x i} {Ca.J (R.x i)}:=by
    have hz: R.x i∈K∧f^[N*n] (R.x i)=w:=hFiber.subset (mem_range_self i)
    have hZ:R.x i∈littleFill T.L:=hCsub hz.1
    have hF:((f^[N])^[n]) (R.x i)=w:=by rw[←Function.iterate_mul];exact hz.2
    exact actual_relative_preperiodic_single_mark_full_match hd hN hn hn ha T Ca hZ hwT hF hwPer hPhase hMark
  have hX:X=⋃i:Fin d,({R.x i}:Set ℂ):=by ext z;simp[X,eq_comm]
  have hModel:Ca.J '' X=⋃i:Fin d,({Ca.J (R.x i)}:Set ℂ):=by rw[hX,image_iUnion];simp
  change TrueGlobalMarkMatch hd a Ca.a Ca.J X (Ca.J '' X)
  rw[hModel,hX]
  exact actual_global_mark_match_iUnion hd (fun i:Fin d=>{R.x i}) (fun i:Fin d=>{Ca.J (R.x i)}) hSingleton

end GeneralMultibrot.ActualNormalizedFilledEnd

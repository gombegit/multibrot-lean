/- Assign the actual fiber multiplicity from raw local scalar
charts, not as an additional independent global weight. Exact
cross-chart unit identities identify all choices. Shrink each
closed disk by 1/2 so EVERY nearby counted root lies in the
interior of its original genuine local analytic chart. -/
module
public import GeneralMultibrot.ActualPrimitiveCompactLocalMultiplicity
public import GeneralMultibrot.ActualPrimitiveCrossChartScalarUnit

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualPrimitiveCompactLocalMultiplicity
namespace GeneralMultibrot.ActualPrimitiveRawResidualMultiplicity
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {Y:Type*}[TopologicalSpace Y][T2Space Y]

/-- Raw scalar chart contains no multiplicity convention; its model
neighborhood and physical disc are literal. -/
structure RawResidual (G:Set (Y × ℂ))(y:Y)(z:ℂ) where
  r:ℝ
  rpos:0<r
  N:Set Y
  nbh:N∈𝓝 y
  F:Y→ℂ→ℂ
  root:F y z=0
  sole:∀w∈closedBall z r,F y w=0→w=z
  valid:∀u∈N,AnalyticOnNhd ℂ (F u) (closedBall z r)∧
    ∀w∈closedBall z r,F u w=0↔w∈Fiber G u
  conv:∀s,0<s→s≤r→TendstoUniformlyOn F (F y) (𝓝 y) (sphere z s)

/-- Literal analytic unit on the common eligible root fixes the
intersection order, including possible infinite order (not needed
once isolation is established). -/
theorem actual_overlap_unit_order {f g:ℂ→ℂ}{z:ℂ}(hf:AnalyticAt ℂ f z)
    {u:ℂ→ℂ}(hu:AnalyticAt ℂ u z)(hu0:u z≠0)
    (he:g=ᶠ[𝓝 z]fun w=>u w*f w):
    analyticOrderNatAt g z=analyticOrderNatAt f z:=by
  have h : analyticOrderAt g z = analyticOrderAt (u * f) z := analyticOrderAt_congr he
  rw[analyticOrderAt_mul hu hf,hu.analyticOrderAt_eq_zero.2 hu0,zero_add] at h
  exact congrArg ENat.toNat h

/-- Actual local scalars, together with their proven overlap units,
automatically induce one globally consistent positive root weight
usable in compact Rouché conservation. Arbitrary chart choices no
longer occur as an independent hypothesis in the global weight. -/
theorem actual_raw_residual_multiplicity {G:Set (Y × ℂ)}
    (Good:∀y z,RawResidual G y z→Prop)
    (hLocal:∀y z,z∈Fiber G y→∃A:RawResidual G y z,Good y z A)
    (hOverlap:∀{y y':Y}{z z':ℂ}(A:RawResidual G y z)(B:RawResidual G y' z'),
      Good y z A→Good y' z' B→
      ∀(u:Y)(w:ℂ),u∈A.N→u∈B.N→w∈ball z A.r→w∈ball z' B.r→w∈Fiber G u→
        ∃v:ℂ→ℂ,AnalyticAt ℂ v w∧v w≠0∧B.F u=ᶠ[𝓝 w]fun t=>v t*A.F u t):
    ∃m:Y→ℂ→ℕ,∀y z,z∈Fiber G y→∀A:RawResidual G y z,Good y z A→
      ∃B:LocalResidual G m y z,B.F=A.F:=by
  classical
  let raw:=fun y z (h:z∈Fiber G y)=>Classical.choose (hLocal y z h)
  have hGood(y:Y)(z:ℂ)(hz:z∈Fiber G y):Good y z (raw y z hz):=Classical.choose_spec (hLocal y z hz)
  let m:Y→ℂ→ℕ:=fun y z=>if hz:z∈Fiber G y then analyticOrderNatAt ((raw y z hz).F y) z else 0
  refine ⟨m,?_⟩
  intro y z hz A hA
  let r:=A.r/2
  have hr:0<r:=half_pos A.rpos
  have hrA:r<A.r:=half_lt_self A.rpos
  have hSub:closedBall z r⊆ball z A.r:=closedBall_subset_ball hrA
  have hOrder(u:Y)(hu:u∈A.N)(w:ℂ)(hw:w∈closedBall z r)(hΓ:w∈Fiber G u):
      analyticOrderNatAt (A.F u) w=m u w:=by
    let B:=raw u w hΓ
    have hBN:u∈B.N:=mem_of_mem_nhds B.nbh
    obtain ⟨v,hv,hv0,hEq⟩:=hOverlap A B hA (hGood u w hΓ) u w hu hBN (hSub hw) (mem_ball_self B.rpos) hΓ
    have hAa:AnalyticAt ℂ (A.F u) w:=(A.valid u hu).1 w (ball_subset_closedBall (hSub hw))
    have h:=actual_overlap_unit_order hAa hv hv0 hEq
    dsimp[m];rw[dif_pos hΓ]
    exact h.symm
  have hy:y∈A.N:=mem_of_mem_nhds A.nbh
  have hzBall:z∈closedBall z r:=mem_closedBall_self hr.le
  have hModel:=A.valid y hy
  have hNear:∀ᶠ u in 𝓝 y,AnalyticOnNhd ℂ (A.F u) (closedBall z r)∧
      (∀w∈closedBall z r,A.F u w=0↔w∈Fiber G u)∧
      ∀w∈closedBall z r,w∈Fiber G u→analyticOrderNatAt (A.F u) w=m u w:=by
    filter_upwards[A.nbh] with u hu
    have hV:=A.valid u hu
    refine ⟨hV.1.mono (hSub.trans ball_subset_closedBall),
      fun w hw=>hV.2 w (ball_subset_closedBall (hSub hw)),hOrder u hu⟩
  refine ⟨{
    r:=r,rpos:=hr,F:=A.F,ana:=hModel.1.mono (hSub.trans ball_subset_closedBall),root:=A.root
    sole:=fun w hw hz=>A.sole w (ball_subset_closedBall (hSub hw)) hz
    modelOrder:=hOrder y hy z hzBall hz,nearby:=hNear
    modelZero:=fun w hw=>hModel.2 w (ball_subset_closedBall (hSub hw))
    conv:=fun s hs hsr=>A.conv s hs (hsr.trans hrA.le)},rfl⟩

end GeneralMultibrot.ActualPrimitiveRawResidualMultiplicity

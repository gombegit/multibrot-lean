/- Weight assignment from actual fixed-label scalar germs only.
There is no requirement to choose one analytic residual coherently
for every nearby model; the genuine moved family is handled by a
separate sequential Rouché argument. -/
module
public import GeneralMultibrot.ActualPrimitiveRawResidualMultiplicity
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open GeneralMultibrot.ActualPrimitiveCompactLocalMultiplicity
open GeneralMultibrot.ActualPrimitiveRawResidualMultiplicity
namespace GeneralMultibrot.ActualPrimitiveFixedLabelMultiplicity
set_option autoImplicit false
variable {Y:Type*}[TopologicalSpace Y][T2Space Y]

structure FixedResidual (G:Set (Y × ℂ))(y:Y)(z:ℂ) where
  r:ℝ
  rpos:0<r
  F:ℂ→ℂ
  ana:AnalyticOnNhd ℂ F (closedBall z r)
  root:F z=0
  sole:∀w∈closedBall z r,F w=0→w=z
  valid:∀w∈closedBall z r,F w=0↔w∈Fiber G y

theorem actual_fixed_residual_weight_positive {G:Set (Y × ℂ)}{y:Y}{z:ℂ}
    (A:FixedResidual G y z):0<analyticOrderNatAt A.F z:=by
  have hAn:AnalyticAt ℂ A.F z:=A.ana _ (mem_closedBall_self A.rpos.le)
  have hOrd:analyticOrderAt A.F z≠0:=hAn.analyticOrderAt_ne_zero.2 A.root
  have hFin:analyticOrderAt A.F z≠⊤:=
    TauCeti.analyticOrderAt_ne_top_of_forall_ne_zero A.rpos
      (fun w hw hne he=>hne (A.sole w (ball_subset_closedBall hw) he))
  change 0<(analyticOrderAt A.F z).toNat
  exact ENat.toNat_pos hOrd hFin

/-- Given exact analytic unit comparison at the SAME actual pair
(model,physical), every fixed-label chart gives the identical weight. -/
theorem actual_fixed_label_multiplicity {G:Set (Y × ℂ)}
    (Good:∀y z,FixedResidual G y z→Prop)
    (hLocal:∀y z,z∈Fiber G y→∃A:FixedResidual G y z,Good y z A)
    (hUnit:∀y z,z∈Fiber G y→∀A B:FixedResidual G y z,
      Good y z A→Good y z B→∃v:ℂ→ℂ,AnalyticAt ℂ v z∧v z≠0∧
        B.F=ᶠ[𝓝 z]fun t=>v t*A.F t):
    ∃m:Y→ℂ→ℕ,
      (∀y z,z∈Fiber G y→0<m y z)∧
      ∀y z,z∈Fiber G y→∀A:FixedResidual G y z,Good y z A→
        analyticOrderNatAt A.F z=m y z:=by
  classical
  let A:=fun y z (hz:z∈Fiber G y)=>Classical.choose (hLocal y z hz)
  have hA(y:Y)(z:ℂ)(hz:z∈Fiber G y):Good y z (A y z hz):=
    Classical.choose_spec (hLocal y z hz)
  let m:Y→ℂ→ℕ:=fun y z=>if hz:z∈Fiber G y then analyticOrderNatAt (A y z hz).F z else 0
  refine ⟨m,?_,?_⟩
  · intro y z hz
    simpa[m,hz] using actual_fixed_residual_weight_positive (A y z hz)
  · intro y z hz B hB
    obtain ⟨v,hv,hv0,hEq⟩:=hUnit y z hz (A y z hz) B (hA y z hz) hB
    have h:=actual_overlap_unit_order ((A y z hz).ana _ (mem_closedBall_self (A y z hz).rpos.le)) hv hv0 hEq
    simpa[m,hz] using h
end GeneralMultibrot.ActualPrimitiveFixedLabelMultiplicity

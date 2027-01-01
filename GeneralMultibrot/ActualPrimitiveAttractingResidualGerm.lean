/- Attracting scalar germs on the actual heterogeneous graph.
Their physical and model branches are literal attracting periodic
points, so independent charts have identical parameter residual
germs, including the center of order d−1. -/
module
public import GeneralMultibrot.ActualPrimitiveHeterogeneousAttractingScalarAll
public import GeneralMultibrot.ActualPrimitiveFixedLabelMultiplicity
public import GeneralMultibrot.ActualPrimitiveAttractingScalarMovingContinuity
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveHyperbolicGraphMultiplier
open GeneralMultibrot.ActualPrimitiveCompactLocalMultiplicity
open GeneralMultibrot.ActualPrimitiveRawResidualMultiplicity
open GeneralMultibrot.ActualPrimitiveFixedLabelMultiplicity
namespace GeneralMultibrot.ActualPrimitiveAttractingResidualGerm
set_option maxHeartbeats 3000000

structure AttractingResidual (d p:ℕ)(y c:ℂ)(f:ℂ→ℂ) where
  M:ℂ→ℂ
  «λ»:ℂ→ℂ
  x:ℂ→ℂ
  ζ:ℂ→ℂ
  phys:∀ᶠ t in 𝓝 c,PeriodicPointOfPeriod d t (x t) p∧
    M t=cycleMultiplier d t (x t) p∧‖M t‖<1
  model:PeriodicPointOfPeriod d y (ζ y) 1∧«λ» y=cycleMultiplier d y (ζ y) 1∧‖«λ» y‖<1
  residual:f=ᶠ[𝓝 c]fun t=>M t-«λ» y

theorem actual_attracting_residual_germs_equal {d p:ℕ}(hd:2≤d){y c:ℂ}
    {f g:ℂ→ℂ}(A:AttractingResidual d p y c f)(B:AttractingResidual d p y c g):
    f=ᶠ[𝓝 c]g:=by
  have hModel:A.«λ» y=B.«λ» y:=by
    rw[A.model.2.1,B.model.2.1]
    exact actual_attracting_return_multiplier_unique hd A.model.1 B.model.1
      (A.model.2.1 ▸ A.model.2.2) (B.model.2.1 ▸ B.model.2.2)
  filter_upwards[A.phys,B.phys,A.residual,B.residual] with t ht hs he hg
  have hPhys:A.M t=B.M t:=by
    rw[ht.2.1,hs.2.1]
    exact actual_attracting_return_multiplier_unique hd ht.1 hs.1 (ht.2.1 ▸ ht.2.2) (hs.2.1 ▸ hs.2.2)
  rw[he,hg,hPhys,hModel]

theorem actual_attracting_residual_unit {d p:ℕ}(hd:2≤d){y c:ℂ}
    {f g:ℂ→ℂ}(A:AttractingResidual d p y c f)(B:AttractingResidual d p y c g):
    ∃u:ℂ→ℂ,AnalyticAt ℂ u c∧u c≠0∧g=ᶠ[𝓝 c]fun t=>u t*f t:=by
  exact ⟨fun _=>1,analyticAt_const,one_ne_zero,
    (actual_attracting_residual_germs_equal hd A B).symm.mono (fun t ht=>by simpa using ht)⟩

/-- Genuine analytic residual germ plus full local fiber equivalence
produces a FixedResidual with a closed ball, not just a local zero
candidate. -/
theorem actual_fixed_residual_of_attracting_germ {Y:Type*}[TopologicalSpace Y][T2Space Y]
    {G:Set (Y × ℂ)}{y:Y}{c:ℂ}{f:ℂ→ℂ}
    (hF:AnalyticAt ℂ f c)(hZero:f c=0)
    (hNon:¬∀ᶠ z in 𝓝 c,f z=0)
    (hClass:∀ᶠ z in 𝓝 c,f z=0↔z∈Fiber G y):
    ∃A:FixedResidual G y c,A.F=f:=by
  have hIso:∀ᶠ z in 𝓝[≠]c,f z≠0:=
    hF.eventually_eq_zero_or_eventually_ne_zero.resolve_left hNon
  have hIso':∀ᶠ z in 𝓝 c,f z=0→z=c:=by
    rw[eventually_nhdsWithin_iff] at hIso
    exact hIso.mono (fun z hz he=>by by_contra hn;exact hz hn he)
  obtain ⟨r,hr,hAll⟩:=Metric.mem_nhds_iff.1 (hF.eventually_analyticAt.and (hIso'.and hClass))
  let e:=r/2
  have he:0<e:=half_pos hr
  have hClosed:closedBall c e⊆ball c r:=closedBall_subset_ball (half_lt_self hr)
  exact ⟨⟨e,he,f,fun z hz=>(hAll (hClosed hz)).1,hZero,
    fun z hz h=>(hAll (hClosed hz)).2.1 h,fun z hz=>(hAll (hClosed hz)).2.2⟩,rfl⟩
end GeneralMultibrot.ActualPrimitiveAttractingResidualGerm

/- Nonconstancy of any genuine attracting multiplier branch at any
point of its marked parameter neighborhood follows from the finite
actual parameter census, independent of the atlas. -/
module
public import GeneralMultibrot.ActualPrimitiveAttractingResidualGerm
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveAttractingResidualGerm
namespace GeneralMultibrot.ActualPrimitiveAttractingResidualNontrivial

theorem actual_attracting_residual_nontrivial {d p:ℕ}(hd:2≤d)(hp:0<p){y c:ℂ}
    {f:ℂ→ℂ}(A:AttractingResidual d p y c f):¬∀ᶠ t in 𝓝 c,f t=0:=by
  intro h
  have hP:∀ᶠ t in 𝓝 c,t∈{v:ℂ|∃w:ℂ,PeriodicPointOfPeriod d v w p∧
      cycleMultiplier d v w p=A.«λ» y}:=by
    filter_upwards[h,A.phys,A.residual] with t ht hPhys hRes
    refine ⟨A.x t,hPhys.1,?_⟩
    rw[←hPhys.2.1]
    exact sub_eq_zero.1 (hRes.symm.trans ht)
  exact (infinite_of_mem_nhds c hP).not_finite (finite_parameters_of_period_multiplier hd hp (A.«λ» y))
end GeneralMultibrot.ActualPrimitiveAttractingResidualNontrivial

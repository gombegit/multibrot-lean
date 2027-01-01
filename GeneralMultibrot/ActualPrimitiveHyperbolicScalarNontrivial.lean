/- A physical multiplier residual on the actual normalized
polynomial parameter family cannot vanish identically as a germ.
The true finite periodic-multiplier parameter census is enough,
with no assumption of graph finite fibers. -/
module
public import GeneralMultibrot.ActualPrimitiveHyperbolicScalarGraphExact
public import GeneralMultibrot.Parameters
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.ActualPrimitiveHyperbolicScalarGraphExact
namespace GeneralMultibrot.ActualPrimitiveHyperbolicScalarNontrivial
set_option maxHeartbeats 2000000

theorem actual_hyperbolic_multiplier_parameter_nontrivial {d p:ℕ}(hd:2≤d)(hp:0<p)
    {c₀ «λ»:ℂ}{A:ℂ→ℂ}{V:Set ℂ}(hV:IsOpen V)
    (q:ℂ→Tan d V)(ξ μ:Tan d V→ℂ)
    (hRet:∀ᶠ c in 𝓝 c₀,EqOn (fn (q c)) (normalizedReturn d p A c) (closure V))
    (hScale:∀ᶠ c in 𝓝 c₀,A c≠0)
    (hFixed:∀ᶠ c in 𝓝 c₀,ξ (q c)∈V∧fn (q c) (ξ (q c))=ξ (q c)∧μ (q c)=deriv (fn (q c)) (ξ (q c))):
    ¬∀ᶠ c in 𝓝 c₀,μ (q c)-«λ»=0:=by
  intro h
  have hP:∀ᶠ c in 𝓝 c₀,c∈{b:ℂ|∃w:ℂ,PeriodicPointOfPeriod d b w p∧cycleMultiplier d b w p=«λ»}:=by
    filter_upwards[hRet,hScale,hFixed,h] with c hRet hScale hFix he
    obtain ⟨hξV,hξFix,hμ⟩:=hFix
    let z:=ξ (q c)
    let x:=z/A c
    have hx:(criticalIter d c)^[p] x=x:=by
      have hg:=hRet (subset_closure hξV)
      change fn (q c) z=A c*((criticalIter d c)^[p]) (z/A c) at hg
      rw[hξFix] at hg
      apply mul_left_cancel₀ hScale
      rw[←hg];exact (mul_div_cancel₀ z hScale).symm
    have hEq:μ (q c)=deriv ((criticalIter d c)^[p]) x:=by
      rw[hμ]
      have hh:fn (q c)=ᶠ[𝓝 z]normalizedReturn d p A c:=
        Filter.eventually_of_mem (hV.mem_nhds hξV) (fun w hw=>hRet (subset_closure hw))
      rw[hh.deriv_eq,actual_normalized_return_deriv_eq hScale]
    exact ⟨x,⟨hp,hx⟩,by rw[←deriv_iterate_eq_cycleMultiplier,←hEq];exact sub_eq_zero.1 he⟩
  have hFin:=finite_parameters_of_period_multiplier hd hp «λ»
  have hInf:=infinite_of_mem_nhds c₀ hP
  exact hInf.not_finite hFin

end GeneralMultibrot.ActualPrimitiveHyperbolicScalarNontrivial

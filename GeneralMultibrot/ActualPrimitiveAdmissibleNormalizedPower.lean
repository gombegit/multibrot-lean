/- Reconstructed exact normalized power factor and actual injectivity
on powers of the paired admissible source. -/
module
public import GeneralMultibrot.ActualPrimitiveAdmissiblePowerFiber
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitiveAdmissiblePowerFiber
namespace GeneralMultibrot.ActualPrimitiveAdmissibleNormalizedPower
set_option maxHeartbeats 2400000

theorem actual_normalized_admissible_power_factor {d p:ℕ}(hd:2≤d)(hp:0<p){c Z:ℂ}
    (D:AdmissibleSource d p c)(hE:D.E=connectedComponentIn (((criticalIter d c)^[p])⁻¹'D.V) 0)
    (hVb:IsBounded D.V)(hVf:IsPreconnected D.Vᶜ)
    (hZ:Z=(criticalIter d c)^[p] 0)(hZ0:Z≠0){N:Set ℂ}(hScale:∀z∈N,Z*z∈D.E):
    let V:=fun s:ℂ=>(criticalIter d c)^[p-1] (Z^d*s+c)/Z
    Differentiable ℂ V∧V 0=1∧(∀z:ℂ,V (z^d)=(criticalIter d c)^[p] (Z*z)/Z)∧
      ∀x∈N,∀y∈N,V (x^d)=V (y^d)→x^d=y^d:=by
  let f:=criticalIter d c
  let V:=fun s:ℂ=>f^[p-1] (Z^d*s+c)/Z
  have hf:Differentiable ℂ f:=by unfold f criticalIter;fun_prop
  have hV:Differentiable ℂ V:=((hf.iterate _).comp ((differentiable_const _).mul differentiable_id |>.add_const _)).div_const _
  have hFact:∀z:ℂ,V (z^d)=f^[p] (Z*z)/Z:=by
    intro z
    dsimp[V]
    rw[←mul_pow]
    change f^[p-1] (f (Z*z))/Z=_
    rw[←iterate_succ_apply,show (p-1).succ=p by omega]
  have hV0:V 0=1:=by
    have he:=hFact 0
    rw[zero_pow (by omega:d≠0),mul_zero,←hZ,div_self hZ0] at he
    exact he
  refine ⟨hV,hV0,hFact,?_⟩
  intro x hx y hy he
  change V (x^d)=V (y^d) at he
  rw[hFact,hFact] at he
  have he':f^[p] (Z*x)=f^[p] (Z*y):=(div_left_inj' hZ0).1 he
  have hPow:=actual_return_power_fiber hd hp D hE hVb hVf (Z*x) (hScale x hx) (Z*y) (hScale y hy) he'
  exact mul_left_cancel₀ (pow_ne_zero d hZ0) (by simpa only[mul_pow] using hPow)

end GeneralMultibrot.ActualPrimitiveAdmissibleNormalizedPower

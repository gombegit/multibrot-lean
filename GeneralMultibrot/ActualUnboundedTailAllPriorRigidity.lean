/- Actual unbounded satellite-tail rigidity from the complete all-prior
ordinary estimate and the already established triple record reduction.
The physical initial base can be any actual center, not just 0. -/
module
public import GeneralMultibrot.ActualUnboundedTailTripleTowerRigidity
public import GeneralMultibrot.ActualTailAllPriorOrdinaryTriple
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling21
open UnboundedCuspTheory (CuspDegree)
open ActualPairedPhysicalStageTower
open ActualDynamicalBoettcher ParameterRaysCore ActualParamRayExterior
open ActualParameterBoettcher
variable [Deg:CuspDegree]
set_option maxHeartbeats 1800000

theorem actual_unbounded_physical_tail_tower_eq
    (E:ExteriorData Deg.d)(hE:∀ c,E.chart c=parameterPhi Deg.d Deg.hd c)
    {Φ:ℂ→ℂ}(hΦ:ExtMap Deg.hd Φ)
    {a b:ℂ}{base:ℕ}(T:PhysicalTower Deg.d Deg.hd E a b base)
    (hU:∀ B:ℕ,∃j:ℕ,B<T.q j):a=b:=by
  have hcBase:IsCenter Deg.d (T.stage 0).parent base:=(T.stage 0).link.ha
  obtain ⟨bExp,θ,C,Qmin,hθ,hθ1,hb,hC,hOrd⟩:=
    actual_tail_all_prior_ordinary_triple_copy_estimate hcBase E hE
  exact actual_unbounded_physical_tower_eq_of_triple_ordinary E hE hΦ T hU hθ hθ1 hb
    (by norm_num:0<(9/10:ℝ)) hC hOrd
end GeneralMultibrot.ActualSibling21

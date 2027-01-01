/- Direct scalar for the nonzero attracting fixed-point part of the
model corridor. Its differential stays nonzero after restriction
from every larger bounded normalized Banach slice, via one entire
polynomial perturbing the multiplier while fixing the marked point. -/
module
public import GeneralMultibrot.ActualPrimitiveNoncenterMultiplierGraph
public import GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Asymptotics
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveBanachEvaluation
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveNoncenterMultiplierGraph
open GeneralMultibrot.ActualPrimitiveNoncenterMultiplierDirection
open GeneralMultibrot.ActualPrimitiveAnalyticGraph
namespace GeneralMultibrot.ActualPrimitiveAttractingFixedBranchIncludingCenter
set_option maxHeartbeats 3500000

theorem actual_attracting_fixed_branch_including_center {d:ℕ}(hd:0<d)
    {V:Set ℂ}(hV:IsOpen V)(hV0:(0:ℂ)∈V)(hVb:Bornology.IsBounded V)
    (k:Tan d V){z:ℂ}(hz: z∈V)
    (hFix:fn k z=z)(hAttr:‖deriv (fn k) z‖<1):
    ∃ξ μ:Tan d V→ℂ,AnalyticAt ℂ ξ k∧ξ k=z∧
      (∀ᶠ q in 𝓝 k,fn q (ξ q)=ξ q∧ξ q∈V)∧
      (∀q,μ q=deriv (fn q) (ξ q))∧
      AnalyticAt ℂ μ k∧μ k=deriv (fn k) z:=by
  letI:CompleteSpace (Tan d V):=complete hd hV hV0
  let F(v:Tan d V × ℂ):ℂ:=fn v.1 v.2-v.2
  have hF:AnalyticAt ℂ F (k,z):=(joint hV k hz).sub analyticAt_snd
  have hLine:HasDerivAt (fun w:ℂ=>(k,w)) (0,1) z:=
    (hasDerivAt_const z k).prodMk (hasDerivAt_id z)
  have hDer:HasDerivAt (fun w:ℂ=>fn k w-w) (deriv (fn k) z-1) z:=
    (((fn_diff k).1.differentiableAt (hV.mem_nhds hz)).hasDerivAt).sub (hasDerivAt_id z)
  have hD:fderiv ℂ F (k,z) (0,1)≠0:=by
    rw[ (hF.differentiableAt.hasFDerivAt.comp_hasDerivAt z hLine).unique hDer]
    intro h
    have h1:=sub_eq_zero.1 h
    rw[h1,norm_one] at hAttr
    exact (lt_irrefl _ hAttr)
  obtain ⟨ξ,hξ,hξ0,hGraph⟩:=impl hF (by simp [F,hFix]) hD
  let μ(q:Tan d V):ℂ:=deriv (fn q) (ξ q)
  have hξT:Tendsto (fun q=>(q,ξ q)) (𝓝 k) (𝓝 (k,z)):=by
    rw[←hξ0]
    exact (continuousAt_id.prodMk hξ.continuousAt).tendsto
  have hξV:Tendsto ξ (𝓝 k) (𝓝 z):=hξ0 ▸ hξ.continuousAt.tendsto
  have hξEq:∀ᶠ q in 𝓝 k,fn q (ξ q)=ξ q∧ξ q∈V:=by
    filter_upwards[hξT.eventually hGraph,
      hξV.eventually_mem (hV.mem_nhds hz)] with q hq hqV
    exact ⟨sub_eq_zero.1 (hq.2 rfl),hqV⟩
  have hμ:AnalyticAt ℂ μ k:=by
    have h:=actual_joint_spatial_derivative hV k hz
    have h':AnalyticAt ℂ (fun u:Tan d V × ℂ=>deriv (fn u.1) u.2) (k,ξ k):=by rw[hξ0];exact h
    exact h'.comp_of_eq (analyticAt_id.prod hξ) rfl
  exact ⟨ξ,μ,hξ,hξ0,hξEq,fun _=>rfl,hμ,by simp[μ,hξ0]⟩

end GeneralMultibrot.ActualPrimitiveAttractingFixedBranchIncludingCenter

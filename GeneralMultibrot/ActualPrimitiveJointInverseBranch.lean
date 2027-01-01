/- Literal inverse branch of a degree-d normalized Banach-slice
map, analytic simultaneously in the perturbation and moving target.
This is a *local* branch theorem; all-sheet common collar coverage
and monodromy matching still require separate geometric proofs.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveBanachEvaluation
public import GeneralMultibrot.ActualPrimitiveAnalyticGraph
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveBanachEvaluation
open GeneralMultibrot.ActualPrimitiveAnalyticGraph
namespace GeneralMultibrot.ActualPrimitiveJointInverseBranch
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem actual_joint_inverse_branch {d:ℕ}{U:Set ℂ}
    (hd:0<d)(hU:IsOpen U)(h0:(0:ℂ)∈U)
    (k:Tan d U){z:ℂ}(hz:z∈U)(hder:deriv (fn k) z≠0):
    ∃ξ:(Tan d U × ℂ) → ℂ,
      AnalyticAt ℂ ξ (k,fn k z) ∧ ξ (k,fn k z)=z ∧
      ∀ᶠ p in 𝓝 ((k,fn k z),z),
        (fn p.1.1 p.2=p.1.2 ↔ ξ p.1=p.2):=by
  letI:CompleteSpace (Tan d U):=complete hd hU h0
  let G : ((↥(Tan d U) × ℂ) × ℂ) → ℂ := fun p => fn p.1.1 p.2-p.1.2
  have hJ:AnalyticAt ℂ (fun p : (↥(Tan d U) × ℂ) × ℂ => (p.1.1,p.2))
      ((k,fn k z),z):=(analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd
  have hAn:AnalyticAt ℂ G ((k,fn k z),z):=
    ((joint hU k hz).comp_of_eq hJ rfl).sub (analyticAt_snd.comp analyticAt_fst)
  have hD:HasDerivAt (fn k) (deriv (fn k) z) z:=
    ((fn_diff k).1.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hLine:HasDerivAt (fun w:ℂ=>((k,fn k z),w)) (0,1) z:=
    (hasDerivAt_const z (k,fn k z)).prodMk (hasDerivAt_id z)
  have hComp:=hAn.differentiableAt.hasFDerivAt.comp_hasDerivAt z hLine
  have hComp':HasDerivAt (fun w:ℂ=>fn k w-fn k z)
      (fderiv ℂ G ((k,fn k z),z) (0,1)) z:=hComp
  have hEq:=hComp'.unique (hD.sub_const (fn k z))
  obtain ⟨ξ,hξ,hξz,hGraph⟩:=impl hAn (by simp[G]) (by rwa[hEq])
  refine ⟨ξ,hξ,hξz,?_⟩
  filter_upwards[hGraph] with p hp
  simpa[G,sub_eq_zero] using hp

end GeneralMultibrot.ActualPrimitiveJointInverseBranch

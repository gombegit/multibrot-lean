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
namespace GeneralMultibrot.ActualPrimitiveFixedMultiplierAnyCommon
set_option maxHeartbeats 3500000

theorem actual_fixed_multiplier_any_common {d:ℕ}(hd:0<d)
    {V:Set ℂ}(hV:IsOpen V)(hV0:(0:ℂ)∈V)(hVb:Bornology.IsBounded V)
    (k:Tan d V){z:ℂ}(hz: z∈V)(hz0:z≠0)
    (hFix:fn k z=z)(hAttr:‖deriv (fn k) z‖<1):
    ∃ξ μ:Tan d V→ℂ,AnalyticAt ℂ ξ k∧ξ k=z∧
      (∀ᶠ q in 𝓝 k,fn q (ξ q)=ξ q∧ξ q∈V)∧
      (∀q,μ q=deriv (fn q) (ξ q))∧
      AnalyticAt ℂ μ k∧μ k=deriv (fn k) z∧
      (∀{Z:Set ℂ},Bornology.IsBounded Z→∀hVZ:V⊆Z,
        (fderiv ℂ μ k).comp (tanRestrict hVZ)≠0):=by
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
  refine ⟨ξ,μ,hξ,hξ0,hξEq,fun _=>rfl,hμ,by simp[μ,hξ0],?_⟩
  intro Z hZb hVZ hZero
  let P(w:ℂ):ℂ:=w^(d+1)*(w-z)
  have hP:Differentiable ℂ P:=by dsimp[P];fun_prop
  have hPz:P z=0:=by simp[P]
  have hPd:deriv P z=z^(d+1):=by
    simpa [P] using (((hasDerivAt_id z).pow (d+1)).mul ((hasDerivAt_id z).sub_const z)).deriv
  have hJet:(fun w=>P w-P 0)=O[𝓝 0](fun w:ℂ=>w^(d+1)):=by
    have hs : Continuous (fun w : ℂ => w - z) := by fun_prop
    have h := (Asymptotics.isBigO_refl (fun w:ℂ=>w^(d+1)) (𝓝 0)).mul
      ((hs.tendsto 0).isBigO_one ℂ)
    simpa[P,zero_pow (Nat.succ_ne_zero _)] using h
  obtain ⟨v,hv⟩:=exists_tan (d:=d) hZb hP.diffContOnCl hJet
  let v':Tan d V:=tanRestrict hVZ v
  have hFn(t:ℂ)(w:ℂ)(hw:w∈V):fn (k+t•v') w=fn k w+t*P w:=by
    rw[fn_line k v' t (subset_closure hw),fn_of v' (subset_closure hw),tanRestrict_apply,hv,add_sub_cancel_right]
  have hFixed(t:ℂ):fn (k+t•v') z=z:=by rw[hFn t z hz,hPz,hFix,mul_zero,add_zero]
  have hEqDer(t:ℂ):deriv (fn (k+t•v')) z=deriv (fn k) z+t*deriv P z:=by
    have he:fn (k+t•v')=ᶠ[𝓝 z](fun w=>fn k w+t*P w):=
      Filter.eventually_of_mem (hV.mem_nhds hz) (fun w hw=>hFn t w hw)
    exact (((fn_diff k).1.differentiableAt (hV.mem_nhds hz)).hasDerivAt.add
      ((hP z).hasDerivAt.const_mul t) |>.congr_of_eventuallyEq he).deriv
  have hLineT:Tendsto (fun t:ℂ=>(k+t•v',z)) (𝓝 0) (𝓝 (k,z)):=by
    have h : Continuous (fun t : ℂ => (k + t • v', z)) := by fun_prop
    simpa using h.tendsto 0
  have hξLine:∀ᶠ t:ℂ in 𝓝 0,ξ (k+t•v')=z:=by
    filter_upwards[hLineT.eventually hGraph] with t ht
    exact ht.1 (by simp[F,hFixed])
  have hμLine:(fun t:ℂ=>μ (k+t•v'))=ᶠ[𝓝 0](fun t=>deriv (fn k) z+t*deriv P z):=by
    filter_upwards[hξLine] with t ht
    simpa[μ,ht] using hEqDer t
  have hLineD:HasDerivAt (fun t:ℂ=>k+t•v') v' 0:=by
    simpa using ((hasDerivAt_id (0:ℂ)).smul_const v').const_add k
  have hμD:HasDerivAt (fun t:ℂ=>μ (k+t•v')) (fderiv ℂ μ k v') 0:=
    by
      have h : HasFDerivAt μ (fderiv ℂ μ k) (k + (0:ℂ) • v') := by
        simpa using hμ.differentiableAt.hasFDerivAt
      exact h.comp_hasDerivAt 0 hLineD
  have hPD:HasDerivAt (fun t:ℂ=>μ (k+t•v')) (deriv P z) 0:=
    by simpa only [one_mul] using (((hasDerivAt_id (0:ℂ)).mul_const (deriv P z)).const_add (deriv (fn k) z)).congr_of_eventuallyEq hμLine
  have h0:=congrFun (congrArg DFunLike.coe hZero) v
  change fderiv ℂ μ k v'=0 at h0
  exact pow_ne_zero _ hz0 (hPd.symm.trans ((hμD.unique hPD).symm.trans h0))

end GeneralMultibrot.ActualPrimitiveFixedMultiplierAnyCommon

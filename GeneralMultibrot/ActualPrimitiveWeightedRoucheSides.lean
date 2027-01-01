/- Actual scalar zero-count inequalities with no two-way equality
for arbitrary roots of both models needed. A family of eligible
lower zeros and finitely many selected upper zeros are sufficient. -/
module
public import GeneralMultibrot.ActualPrimitiveFiniteExcessWitness
public import GeneralMultibrot.ActualPrimitiveSequentialLocalMultiplicityVariableRadius
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function TauCeti
open GeneralMultibrot.ActualPrimitiveSimpleLeafZeroLimit
open scoped BigOperators
namespace GeneralMultibrot.ActualPrimitiveWeightedRoucheSides
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_rouche_sole_count
    {z:ℂ}{r t:ℝ}(ht:0<t)(htr:t≤r){f:ℂ→ℂ}{F:ℕ→ℂ→ℂ}
    (hf:AnalyticOnNhd ℂ f (closedBall z r))
    (hOnly:∀w∈closedBall z r,f w=0→w=z)
    (hConv:TendstoUniformlyOn F f atTop (closedBall z r))
    (hA:∀ᶠ j in atTop,AnalyticOnNhd ℂ (F j) (closedBall z r)):
    ∀ᶠ j in atTop,(∑ᶠ w∈ball z t,analyticOrderNatAt (F j) w)=analyticOrderNatAt f z:=by
  have hSub:closedBall z t⊆closedBall z r:=closedBall_subset_closedBall htr
  have hAna:=hf.mono hSub
  have hNe:∀w∈sphere z t,f w≠0:=fun w hw he=>
    ne_of_mem_sphere hw ht.ne' (hOnly w (hSub (sphere_subset_closedBall hw)) he)
  obtain ⟨δ,hδ,hδmin⟩:=TauCeti.exists_pos_le_norm_of_mem_sphere
    (hAna.continuousOn.mono sphere_subset_closedBall) hNe
  have hClose:=(Metric.tendstoUniformlyOn_iff.1 (hConv.mono (sphere_subset_closedBall.trans hSub))) δ hδ
  filter_upwards[hClose,hA] with j hj hFa
  have hr:∀w∈sphere z t,‖f w-F j w‖<‖f w‖:=fun w hw=>
    (show ‖f w-F j w‖<δ by simpa[dist_eq_norm,norm_sub_rev] using hj w hw).trans_le (hδmin w hw)
  have he:=TauCeti.rouche hAna (hFa.mono hSub) hr
  rw[actual_only_zero_order_sum (mem_ball_self ht)
    (fun w hw=>hOnly w (hSub (ball_subset_closedBall hw)))] at he
  exact he.symm

theorem actual_scalar_count_le_eligible
    {z:ℂ}{t s:ℝ}(hts:t≤s){f:ℂ→ℂ}
    (hf:AnalyticOnNhd ℂ f (closedBall z t))
    {C:Set ℂ}(hC:C.Finite){m:ℂ→ℕ}
    (hLower:∀w∈closedBall z t,f w=0→w∈C∧analyticOrderNatAt f w=m w):
    (∑ᶠ w∈ball z t,analyticOrderNatAt f w)≤∑ᶠ w∈(C∩ball z s),m w:=by
  rw [finsum_mem_def, finsum_mem_def]
  have hS:(Function.support ((ball z t).indicator (analyticOrderNatAt f))).Finite:=by
    rw[Set.support_indicator]
    exact hf.meromorphicOn.finite_ball_inter_support_analyticOrderNatAt
  have hC':(Function.support ((C∩ball z s).indicator m)).Finite:=hC.subset
    (Set.support_indicator_subset.trans inter_subset_left)
  refine finsum_le_finsum hS hC' ?_
  intro w
  by_cases hw:w∈ball z t
  · rw[indicator_of_mem hw]
    by_cases hz:analyticOrderNatAt f w=0
    · simp[hz]
    · have he:=hLower w (ball_subset_closedBall hw) (apply_eq_zero_of_analyticOrderNatAt_ne_zero hz)
      rw[indicator_of_mem (show w∈C∩ball z s from ⟨he.1,ball_subset_ball hts hw⟩),he.2]
  · simp[indicator_of_notMem hw]

theorem actual_selected_weight_le_scalar_count
    {z:ℂ}{r:ℝ}{f:ℂ→ℂ}(hf:AnalyticOnNhd ℂ f (closedBall z r))
    {N:ℕ}{w:Fin N→ℂ}(hw:Injective w)(hBall:∀i,w i∈ball z r)
    {m:ℂ→ℕ}(hWeight:∀i,analyticOrderNatAt f (w i)=m (w i)):
    (∑i,m (w i))≤∑ᶠ x∈ball z r,analyticOrderNatAt f x:=by
  classical
  let C:Finset ℂ:=Finset.univ.image w
  have hC:∀x∈C,x∈ball z r:=by
    intro x hx
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.1 hx
    exact hBall i
  have hE:(∑i,m (w i))=∑x∈C,analyticOrderNatAt f x:=by
    rw[Finset.sum_image (fun _ _ _ _ he=>hw he)]
    exact Finset.sum_congr rfl (fun i _=>(hWeight i).symm)
  rw [hE, ←finsum_mem_coe_finset (analyticOrderNatAt f) C, finsum_mem_def, finsum_mem_def]
  have hFinC:(Function.support ((↑C:Set ℂ).indicator (analyticOrderNatAt f))).Finite:=
    (Finset.finite_toSet C).subset Set.support_indicator_subset
  have hFinB:(Function.support ((ball z r).indicator (analyticOrderNatAt f))).Finite:=by
    rw[Set.support_indicator]
    exact hf.meromorphicOn.finite_ball_inter_support_analyticOrderNatAt
  refine finsum_le_finsum hFinC hFinB ?_
  intro x
  by_cases hx:x∈C
  · rw[indicator_of_mem hx,indicator_of_mem (hC x hx)]
  · simp[indicator_of_notMem hx]
end GeneralMultibrot.ActualPrimitiveWeightedRoucheSides

/- Actual weighted Rouché conservation is a SEQUENTIAL statement.
The moving hybrid charts may be chosen differently along different
sequences, and only a cofinal subsequence is necessary. Never assume
a globally jointly continuous scalar across changing model classes. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedLabelMultiplicity
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open GeneralMultibrot.ActualPrimitiveCompactLocalMultiplicity
open GeneralMultibrot.ActualPrimitiveFixedLabelMultiplicity
open GeneralMultibrot.ActualPrimitiveSimpleLeafZeroLimit
namespace GeneralMultibrot.ActualPrimitiveSequentialLocalMultiplicity
set_option autoImplicit false
set_option maxHeartbeats 5000000
variable {Y:Type*}[TopologicalSpace Y][T2Space Y][FirstCountableTopology Y]

/-- For each sequence of nearby model labels and each fixed circle,
a cofinal genuine moved residual family suffices. All weights on
its zeros have already been identified using the literal local
unit; no compatibility of unrelated moving sequences is required. -/
theorem actual_sequential_local_conservation {G:Set (Y × ℂ)}{m:Y→ℂ→ℕ}
    (hLocal:∀y z,z∈Fiber G y→∃A:FixedResidual G y z,analyticOrderNatAt A.F z=m y z∧
      ∀s,0<s→s≤A.r→∀u:ℕ→Y,Tendsto u atTop (𝓝 y)→
        ∃φ:ℕ→ℕ,StrictMono φ∧∃F:ℕ→ℂ→ℂ,
          TendstoUniformlyOn F A.F atTop (sphere z s)∧
          ∀ᶠ j in atTop,AnalyticOnNhd ℂ (F j) (closedBall z s)∧
            (∀w∈closedBall z s,F j w=0↔w∈Fiber G (u (φ j)))∧
            ∀w∈closedBall z s,w∈Fiber G (u (φ j))→analyticOrderNatAt (F j) w=m (u (φ j)) w):
    LocalConservation G m:=by
  intro y z hz
  obtain ⟨A,hOrder,hSeq⟩:=hLocal y z hz
  refine ⟨A.r,A.rpos,?_,?_⟩
  · intro w hw hwr
    exact A.sole w (ball_subset_closedBall hwr) ((A.valid w (ball_subset_closedBall hwr)).2 hw)
  · intro s hs hsr
    by_contra hn
    obtain ⟨u,hu,hBad⟩:=exists_seq_forall_of_frequently (not_eventually.1 hn)
    obtain ⟨φ,hφ,F,hConv,hValid⟩:=hSeq s hs hsr u hu
    have hBall:closedBall z s⊆closedBall z A.r:=closedBall_subset_closedBall hsr
    have hAna:AnalyticOnNhd ℂ A.F (closedBall z s):=A.ana.mono hBall
    have hNe:∀w∈sphere z s,A.F w≠0:=by
      intro w hw he
      exact ne_of_mem_sphere hw hs.ne' (A.sole w (hBall (sphere_subset_closedBall hw)) he)
    obtain ⟨δ,hδ,hδmin⟩:=TauCeti.exists_pos_le_norm_of_mem_sphere
      (hAna.continuousOn.mono sphere_subset_closedBall) hNe
    have hCl:= (Metric.tendstoUniformlyOn_iff.1 hConv) δ hδ
    have hGood:∀ᶠ j in atTop,(∑ᶠ w∈(Fiber G (u (φ j))∩ball z s),m (u (φ j)) w)=m y z:=by
      filter_upwards[hCl,hValid] with j hj hnu
      have hR:∀w∈sphere z s,‖A.F w-F j w‖<‖A.F w‖:=fun w hw=>
        (show ‖A.F w-F j w‖<δ by
          simpa[dist_eq_norm,norm_sub_rev] using hj w hw).trans_le (hδmin w hw)
      have hCount:=TauCeti.rouche hAna hnu.1 hR
      rw[actual_only_zero_order_sum (mem_ball_self hs)
        (fun w hw=>A.sole w (hBall (ball_subset_closedBall hw))),hOrder] at hCount
      have hEq:(∑ᶠ w∈ball z s,analyticOrderNatAt (F j) w)=
        (∑ᶠ w∈(Fiber G (u (φ j))∩ball z s),m (u (φ j)) w):=by
        rw [finsum_mem_def, finsum_mem_def]
        apply finsum_congr
        intro w
        by_cases hb:w∈ball z s
        · have hC:=ball_subset_closedBall hb
          rw[indicator_of_mem hb]
          by_cases hg:w∈Fiber G (u (φ j))
          · rw[indicator_of_mem (show w∈Fiber G (u (φ j))∩ball z s from ⟨hg,hb⟩),hnu.2.2 w hC hg]
          · rw[indicator_of_notMem (show w∉Fiber G (u (φ j))∩ball z s from fun h=>hg h.1)]
            by_contra hne
            exact hg ((hnu.2.1 w hC).1 (apply_eq_zero_of_analyticOrderNatAt_ne_zero hne))
        · rw[indicator_of_notMem hb,
            indicator_of_notMem (show w∉Fiber G (u (φ j))∩ball z s from fun h=>hb h.2)]
      exact hEq.symm.trans hCount.symm
    obtain ⟨j,hj⟩:=hGood.exists
    exact hBad (φ j) hj
end GeneralMultibrot.ActualPrimitiveSequentialLocalMultiplicity

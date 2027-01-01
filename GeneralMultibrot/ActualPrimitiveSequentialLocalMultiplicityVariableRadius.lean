/- The genuine moving chart can choose its physical disk radius
AFTER choosing a converging sequence of labels. Compactness of the
actual eligibility graph excludes every annular extra root. Thus
a sequence-dependent smaller chart proves conservation on every
preselected isolating disk, with no uniform chart-radius assertion. -/
module
public import GeneralMultibrot.ActualPrimitiveSequentialLocalMultiplicity
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open GeneralMultibrot.ActualPrimitiveCompactLocalMultiplicity
open GeneralMultibrot.ActualPrimitiveFixedLabelMultiplicity
open GeneralMultibrot.ActualPrimitiveSimpleLeafZeroLimit
namespace GeneralMultibrot.ActualPrimitiveSequentialLocalMultiplicityVariableRadius
set_option autoImplicit false
set_option maxHeartbeats 5000000
variable {Y:Type*}[TopologicalSpace Y][T2Space Y][FirstCountableTopology Y]

theorem actual_eligible_annulus_empty {G:Set (Y × ℂ)}(hG:IsCompact G)
    {y:Y}{z:ℂ}(A:FixedResidual G y z){s t:ℝ}(ht:0<t)(hts:t≤s)(hs:s≤A.r):
    ∀ᶠ u in 𝓝 y,Fiber G u∩ball z s=Fiber G u∩ball z t:=by
  let C:=closedBall z s\ball z t
  let B:=Prod.fst '' (G∩Prod.snd ⁻¹' C)
  have hC:IsClosed C:=isClosed_closedBall.sdiff isOpen_ball
  have hB:IsCompact B:= (hG.inter_right (hC.preimage continuous_snd)).image continuous_fst
  have hy:y∉B:=by
    rintro ⟨⟨u,w⟩,⟨hGmem,hw⟩,he⟩
    change u=y at he
    subst u
    have hwr:w∈closedBall z A.r:=closedBall_subset_closedBall hs hw.1
    have hwz:w=z:=A.sole w hwr ((A.valid w hwr).2 hGmem)
    exact hw.2 (hwz.symm ▸ mem_ball_self ht)
  filter_upwards[hB.isClosed.isOpen_compl.mem_nhds hy] with u hu
  ext w
  constructor
  · rintro ⟨hwG,hws⟩
    refine ⟨hwG,?_⟩
    by_contra hwt
    exact hu ⟨(u,w),⟨hwG,ball_subset_closedBall hws,hwt⟩,rfl⟩
  · rintro ⟨hwG,hwt⟩
    exact ⟨hwG,ball_subset_ball hts hwt⟩

theorem actual_sequential_local_conservation_variable_radius
    {G:Set (Y × ℂ)}(hG:IsCompact G){m:Y→ℂ→ℕ}
    (hLocal:∀y z,z∈Fiber G y→∃A:FixedResidual G y z,analyticOrderNatAt A.F z=m y z∧
      ∀u:ℕ→Y,Tendsto u atTop (𝓝 y)→
        ∃φ:ℕ→ℕ,StrictMono φ∧∃r>0,r≤A.r∧∃F:ℕ→ℂ→ℂ,
          TendstoUniformlyOn F A.F atTop (closedBall z r)∧
          ∀ᶠ j in atTop,AnalyticOnNhd ℂ (F j) (closedBall z r)∧
            (∀w∈closedBall z r,F j w=0↔w∈Fiber G (u (φ j)))∧
            ∀w∈closedBall z r,w∈Fiber G (u (φ j))→analyticOrderNatAt (F j) w=m (u (φ j)) w):
    LocalConservation G m:=by
  intro y z hz
  obtain ⟨A,hOrder,hSeq⟩:=hLocal y z hz
  refine ⟨A.r,A.rpos,?_,?_⟩
  · intro w hw hwr
    exact A.sole w (ball_subset_closedBall hwr) ((A.valid w (ball_subset_closedBall hwr)).2 hw)
  · intro s hs hsr
    by_contra hn
    obtain ⟨u,hu,hBad⟩:=exists_seq_forall_of_frequently (not_eventually.1 hn)
    obtain ⟨φ,hφ,r,hr,hrA,F,hConv,hValid⟩:=hSeq u hu
    let t:=min s r
    have ht:0<t:=lt_min hs hr
    have hts:t≤s:=min_le_left _ _
    have htr:t≤r:=min_le_right _ _
    have hAnn:= (hu.comp hφ.tendsto_atTop).eventually
      (actual_eligible_annulus_empty hG A ht hts hsr)
    have hBall:closedBall z t⊆closedBall z A.r:=closedBall_subset_closedBall (hts.trans hsr)
    have hSmall:closedBall z t⊆closedBall z r:=closedBall_subset_closedBall htr
    have hAna:AnalyticOnNhd ℂ A.F (closedBall z t):=A.ana.mono hBall
    have hNe:∀w∈sphere z t,A.F w≠0:=by
      intro w hw he
      exact ne_of_mem_sphere hw ht.ne' (A.sole w (hBall (sphere_subset_closedBall hw)) he)
    obtain ⟨δ,hδ,hδmin⟩:=TauCeti.exists_pos_le_norm_of_mem_sphere
      (hAna.continuousOn.mono sphere_subset_closedBall) hNe
    have hCl:= (Metric.tendstoUniformlyOn_iff.1 (hConv.mono (sphere_subset_closedBall.trans hSmall))) δ hδ
    have hGood:∀ᶠ j in atTop,(∑ᶠ w∈(Fiber G (u (φ j))∩ball z s),m (u (φ j)) w)=m y z:=by
      filter_upwards[hCl,hValid,hAnn] with j hj hnu hann
      have hR:∀w∈sphere z t,‖A.F w-F j w‖<‖A.F w‖:=fun w hw=>
        (show ‖A.F w-F j w‖<δ by
          simpa[dist_eq_norm,norm_sub_rev] using hj w hw).trans_le (hδmin w hw)
      have hCount:=TauCeti.rouche hAna (hnu.1.mono hSmall) hR
      rw[actual_only_zero_order_sum (mem_ball_self ht)
        (fun w hw=>A.sole w (hBall (ball_subset_closedBall hw))),hOrder] at hCount
      have hEq:(∑ᶠ w∈ball z t,analyticOrderNatAt (F j) w)=
        (∑ᶠ w∈(Fiber G (u (φ j))∩ball z t),m (u (φ j)) w):=by
        rw [finsum_mem_def, finsum_mem_def]
        apply finsum_congr
        intro w
        by_cases hb:w∈ball z t
        · have hC:=hSmall (ball_subset_closedBall hb)
          rw[indicator_of_mem hb]
          by_cases hg:w∈Fiber G (u (φ j))
          · rw[indicator_of_mem (show w∈Fiber G (u (φ j))∩ball z t from ⟨hg,hb⟩),hnu.2.2 w hC hg]
          · rw[indicator_of_notMem (show w∉Fiber G (u (φ j) )∩ball z t from fun h=>hg h.1)]
            by_contra hne
            exact hg ((hnu.2.1 w hC).1 (apply_eq_zero_of_analyticOrderNatAt_ne_zero hne))
        · rw[indicator_of_notMem hb,
            indicator_of_notMem (show w∉Fiber G (u (φ j))∩ball z t from fun h=>hb h.2)]
      simp only [Function.comp_apply] at hann
      rw[hann]
      exact hEq.symm.trans hCount.symm
    obtain ⟨j,hj⟩:=hGood.exists
    exact hBad (φ j) hj
end GeneralMultibrot.ActualPrimitiveSequentialLocalMultiplicityVariableRadius

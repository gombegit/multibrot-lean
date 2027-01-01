/- Local conservation from two genuine weighted inequalities.
For the upper bound select finitely many actual offending roots
FIRST, extract their corrected charts, and only THEN select the
common tiny scalar projection. Both the base scalar and its disk
may depend on the chosen finite sample; only its canonical base
order must remain the same. -/
module
public import GeneralMultibrot.ActualPrimitiveWeightedRoucheSides
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped BigOperators
open GeneralMultibrot.ActualPrimitiveCompactLocalMultiplicity
open GeneralMultibrot.ActualPrimitiveFixedLabelMultiplicity
open GeneralMultibrot.ActualPrimitiveSequentialLocalMultiplicityVariableRadius
open GeneralMultibrot.ActualPrimitiveFiniteExcessWitness
open GeneralMultibrot.ActualPrimitiveWeightedRoucheSides
namespace GeneralMultibrot.ActualPrimitiveSequentialWeightedBracketing
set_option autoImplicit false
set_option maxHeartbeats 6000000
variable {Y:Type*}[TopologicalSpace Y][T2Space Y][FirstCountableTopology Y]

theorem actual_sequential_weighted_bracketing
    {G:Set (Y × ℂ)}(hG:IsCompact G){m:Y→ℂ→ℕ}
    (hPos:∀y z,z∈Fiber G y→0<m y z)
    (hFixed:∀y z,z∈Fiber G y→∃A:FixedResidual G y z,analyticOrderNatAt A.F z=m y z)
    (hLower:∀y z,z∈Fiber G y→∀u:ℕ→Y,Tendsto u atTop (𝓝 y)→
      ∃φ:ℕ→ℕ,StrictMono φ∧∃r>0,∃f:ℂ→ℂ,∃F:ℕ→ℂ→ℂ,
        AnalyticOnNhd ℂ f (closedBall z r)∧
        (∀w∈closedBall z r,f w=0→w=z)∧analyticOrderNatAt f z=m y z∧
        TendstoUniformlyOn F f atTop (closedBall z r)∧
        ∀ᶠ j in atTop,AnalyticOnNhd ℂ (F j) (closedBall z r)∧
          ∀w∈closedBall z r,F j w=0→w∈Fiber G (u (φ j))∧
            analyticOrderNatAt (F j) w=m (u (φ j)) w)
    (hUpper:∀y z,z∈Fiber G y→∀u:ℕ→Y,Tendsto u atTop (𝓝 y)→
      ∀N:ℕ,∀w:ℕ→Fin N→ℂ,(∀i,Tendsto (fun j=>w j i) atTop (𝓝 z))→
      (∀j,Injective (w j))→(∀j i,w j i∈Fiber G (u j))→
      ∃φ:ℕ→ℕ,StrictMono φ∧∃r>0,∃f:ℂ→ℂ,∃F:ℕ→ℂ→ℂ,
        AnalyticOnNhd ℂ f (closedBall z r)∧
        (∀x∈closedBall z r,f x=0→x=z)∧analyticOrderNatAt f z=m y z∧
        TendstoUniformlyOn F f atTop (closedBall z r)∧
        ∀ᶠ j in atTop,AnalyticOnNhd ℂ (F j) (closedBall z r)∧
          ∀i,analyticOrderNatAt (F j) (w (φ j) i)=m (u (φ j)) (w (φ j) i)):
    LocalConservation G m:=by
  have hFinite:∀y,(Fiber G y).Finite:=by
    intro y
    apply actual_compact_graph_fiber_finite G hG
    intro z hz
    obtain ⟨A,_⟩:=hFixed y z hz
    exact ⟨A.r,A.rpos,fun w hw hwb=>A.sole w (ball_subset_closedBall hwb) ((A.valid w (ball_subset_closedBall hwb)).2 hw)⟩
  intro y z hz
  obtain ⟨A,hAord⟩:=hFixed y z hz
  refine ⟨A.r,A.rpos,?_,?_⟩
  · intro w hw hwb
    exact A.sole w (ball_subset_closedBall hwb) ((A.valid w (ball_subset_closedBall hwb)).2 hw)
  · intro s hs hsr
    let M:=m y z
    have hLow:∀ᶠ u in 𝓝 y,M≤∑ᶠ w∈(Fiber G u∩ball z s),m u w:=by
      by_contra hn
      obtain ⟨u,hu,hBad⟩:=exists_seq_forall_of_frequently (not_eventually.1 hn)
      obtain ⟨φ,hφ,r,hr,f,F,hf,hOnly,hOrder,hConv,hV⟩:=hLower y z hz u hu
      let t:=min r s
      have ht:0<t:=lt_min hr hs
      have htr:t≤r:=min_le_left _ _
      have hts:t≤s:=min_le_right _ _
      have hSub:closedBall z t⊆closedBall z r:=closedBall_subset_closedBall htr
      have hCount:=actual_rouche_sole_count ht htr hf hOnly hConv (hV.mono fun _ h=>h.1)
      obtain ⟨j,hj,hjV⟩:=(hCount.and hV).exists
      have hLe:=actual_scalar_count_le_eligible hts (hjV.1.mono hSub) (hFinite (u (φ j)))
        (fun w hw h0=>hjV.2 w (hSub hw) h0)
      rw[hj,hOrder] at hLe
      exact hBad (φ j) hLe
    have hUp:∀ᶠ u in 𝓝 y,(∑ᶠ w∈(Fiber G u∩ball z s),m u w)≤M:=by
      by_contra hn
      obtain ⟨u,hu,hBad⟩:=exists_seq_forall_of_frequently (not_eventually.1 hn)
      obtain ⟨φ,hφ,N,hN,w,hInj,hMem,hWt⟩:=actual_excess_sequence_witness
        (fun j=>hFinite (u j)) (fun j c hc=>hPos (u j) c hc)
        (fun j=>lt_of_not_ge (hBad j))
      let U:ℕ→Y:=u∘φ
      have hU:Tendsto U atTop (𝓝 y):=hu.comp hφ.tendsto_atTop
      have hW:∀i,Tendsto (fun j=>w j i) atTop (𝓝 z):=by
        intro i
        rw[Metric.tendsto_nhds]
        intro ε hε
        let t:=min ε s
        have ht:0<t:=lt_min hε hs
        have hAnn:=hU.eventually (actual_eligible_annulus_empty hG A ht (min_le_right _ _) hsr)
        filter_upwards[hAnn] with j hj
        have he:w j i∈Fiber G (U j)∩ball z s:=hMem j i
        rw[hj] at he
        exact (mem_ball.1 he.2).trans_le (min_le_left _ _)
      obtain ⟨ψ,hψ,r,hr,f,F,hf,hOnly,hOrder,hConv,hV⟩:=hUpper y z hz U hU N w hW hInj
        (fun j i=>(hMem j i).1)
      have hCount:=actual_rouche_sole_count hr le_rfl hf hOnly hConv (hV.mono fun _ h=>h.1)
      have hRoom:∀ᶠ j in atTop,∀i,w (ψ j) i∈ball z r:=
        eventually_all.2 (fun i=>((hW i).comp hψ.tendsto_atTop).eventually_mem (ball_mem_nhds _ hr))
      obtain ⟨j,hj,hjV,hjr⟩:=(hCount.and (hV.and hRoom)).exists
      have hLe:=actual_selected_weight_le_scalar_count hjV.1 (hInj (ψ j)) hjr hjV.2
      rw[hj,hOrder] at hLe
      exact (not_lt_of_ge hLe) (hWt (ψ j))
    filter_upwards[hLow,hUp] with u hl hu
    exact le_antisymm hu hl
end GeneralMultibrot.ActualPrimitiveSequentialWeightedBracketing

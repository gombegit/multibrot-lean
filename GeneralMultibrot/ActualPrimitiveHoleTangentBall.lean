/- A tiny genuine disk inside the complementary hole, tangent to
the first continuum and uniformly separated from the other. -/
module
public import GeneralMultibrot.ActualPrimitiveDisconnectedIntersectionHole
@[expose] public section
open Set Filter Topology Metric Complex
namespace GeneralMultibrot.ActualPrimitiveHoleTangentBall
noncomputable section

theorem actual_hole_tangent_ball {K L:Set ℂ}(hK:IsCompact K)(hL:IsCompact L)
    {a x:ℂ}{W:Set ℂ}(hW:W=connectedComponentIn (K∪L)ᶜ a)
    (hx: x∈frontier W)(hxK:x∈K)(hxL:x∉L) :
    ∃z q:ℂ,∃r ε:ℝ,0<r∧0<ε∧q∈K∧q∈closure (ball z r)∧
      ball z r⊆W∧∀ u∈ball z r, ball u ε⊆Lᶜ := by
  obtain ⟨δ,hδ,hδL⟩:=Metric.mem_nhds_iff.mp (hL.isClosed.isOpen_compl.mem_nhds hxL)
  obtain ⟨z,hzB,hzW⟩:=mem_closure_iff.mp hx.1 (ball x (δ/4)) isOpen_ball (mem_ball_self (by positivity))
  have hzE:z∈(K∪L)ᶜ:=connectedComponentIn_subset _ _ (hW ▸ hzW)
  obtain ⟨q,hq,hqdist⟩:=(hK.union hL).exists_infDist_eq_dist ⟨x,Or.inl hxK⟩ z
  let r:=dist z q
  have hqne:z≠q:=fun h=>hzE (by rwa [h])
  have hr:0<r:=dist_pos.mpr hqne
  have hrd:r≤dist z x:=by
    rw [show r = dist z q from rfl, ←hqdist]
    exact infDist_le_dist_of_mem (Or.inl hxK)
  have hzsmall:dist z x<δ/4:=mem_ball.1 hzB
  have hqx:dist q x<δ:=by
    calc
      dist q x≤dist q z+dist z x:=dist_triangle _ _ _
      _<δ:=by rw [dist_comm q z];change r+dist z x<δ;linarith
  have hqL:q∉L:=hδL (mem_ball.2 hqx)
  have hqK:q∈K:=hq.resolve_right hqL
  have hBex:ball z r⊆(K∪L)ᶜ:=by
    intro u hu huK
    have h:=infDist_le_dist_of_mem (x:=z) huK
    rw [hqdist] at h
    have hlt:dist u z<r:=mem_ball.1 hu
    rw [dist_comm] at hlt
    exact (not_lt_of_ge h) hlt
  have hBW:ball z r⊆W:=by
    have h:ball z r⊆connectedComponentIn ((K∪L)ᶜ) z:=
      (convex_ball _ _).isPreconnected.subset_connectedComponentIn (mem_ball_self hr) hBex
    have hzW':z∈connectedComponentIn ((K∪L)ᶜ) a:=hW ▸ hzW
    rw [←connectedComponentIn_eq hzW',←hW] at h
    exact h
  refine ⟨z,q,r,δ/4,hr,by positivity,hqK,?_,hBW,?_⟩
  · rw [closure_ball _ hr.ne']
    exact mem_closedBall.2 (by dsimp[r];rw [dist_comm])
  · intro u hu w hw
    apply hδL
    apply mem_ball.2
    have huz:dist u z<r:=mem_ball.1 hu
    have hwu:dist w u<δ/4:=mem_ball.1 hw
    nlinarith [dist_triangle w u x,dist_triangle u z x]
end
end GeneralMultibrot.ActualPrimitiveHoleTangentBall

/- A finite separated net of a genuinely connected physical core
provides uniformly bounded disk-step paths. Connectivity is proved
from the actual relative open ball cover, not an assumed grid graph. -/
module
public import GeneralMultibrot.ActualUniversalDiskStep
public import Mathlib.Combinatorics.SimpleGraph.Metric
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
namespace GeneralMultibrot.ActualCircleEnergySeparation

def physicalNetGraph {n:ℕ}(x:Fin n→ℂ)(r:ℝ):SimpleGraph (Fin n) where
  Adj i j:=i≠j ∧ dist (x i) (x j)<2*r
  symm := ⟨fun i j h=>⟨h.1.symm,by rw [dist_comm];exact h.2⟩⟩
  loopless := ⟨fun i h=>h.1 rfl⟩

theorem actual_net_reachable {K:Set ℂ}(hK:IsPreconnected K)
    {n:ℕ}(x:Fin n→ℂ){r:ℝ}(hr:0<r)(hx:∀i,x i∈K)
    (hCover:∀z∈K,∃i,dist z (x i)<r)(i₀:Fin n):
    ∀z∈K,∃i,(physicalNetGraph x r).Reachable i₀ i ∧ dist z (x i)<r:=by
  classical
  let G:=physicalNetGraph x r
  let U:=⋃i:{i:Fin n//G.Reachable i₀ i},ball (x (i:Fin n)) r
  let V:=⋃i:{i:Fin n//¬G.Reachable i₀ i},ball (x (i:Fin n)) r
  have hU:IsOpen U:=isOpen_iUnion fun _=>isOpen_ball
  have hV:IsOpen V:=isOpen_iUnion fun _=>isOpen_ball
  have hDis:Disjoint U V:=by
    rw [disjoint_left]
    intro z hz hz'
    obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    obtain ⟨j,hj⟩:=mem_iUnion.1 hz'
    have hne:(i:Fin n)≠j:=fun he=>j.2 (he ▸ i.2)
    have hDist:dist (x i) (x j)<2*r:=by
      have H:=dist_triangle (x i) z (x j)
      rw [dist_comm (x i) z] at H
      linarith [mem_ball.1 hi,mem_ball.1 hj]
    exact j.2 (i.2.trans (show G.Adj i j from ⟨hne,hDist⟩).reachable)
  have hKV:K⊆U∪V:=by
    intro z hz
    obtain ⟨i,hi⟩:=hCover z hz
    by_cases h:G.Reachable i₀ i
    · exact Or.inl (mem_iUnion.2 ⟨⟨i,h⟩,hi⟩)
    · exact Or.inr (mem_iUnion.2 ⟨⟨i,h⟩,hi⟩)
  have hU0:x i₀∈U:=mem_iUnion.2 ⟨⟨i₀,SimpleGraph.Reachable.refl _⟩,mem_ball_self hr⟩
  have hKU:K⊆U:=hK.subset_left_of_subset_union hU hV hDis hKV ⟨x i₀,hx i₀,hU0⟩
  intro z hz
  obtain ⟨i,hi⟩:=mem_iUnion.1 (hKU hz)
  exact ⟨i,i.2,hi⟩

theorem actual_net_bounded_walk {K:Set ℂ}(hK:IsPreconnected K)
    {n:ℕ}(x:Fin n→ℂ){r:ℝ}(hr:0<r)(hx:∀i,x i∈K)
    (hCover:∀z∈K,∃i,dist z (x i)<r){p q:ℂ}(hp:p∈K)(hq:q∈K):
    ∃i j:Fin n,∃w:(physicalNetGraph x r).Walk i j,
      dist p (x i)<r∧dist q (x j)<r∧w.length<n:=by
  obtain ⟨i,hi⟩:=hCover p hp
  obtain ⟨j,hj,hqj⟩:=actual_net_reachable hK x hr hx hCover i q hq
  obtain ⟨w⟩:=hj
  let z:=w.toPath
  have hLen: (z : (physicalNetGraph x r).Walk i j).length<n:=by
    simpa using z.property.length_lt_natCard
  exact ⟨i,j,z,hi,hqj,hLen⟩

end GeneralMultibrot.ActualCircleEnergySeparation

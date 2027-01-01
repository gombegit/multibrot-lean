/- A compact sequential orbit with vanishing steps cannot alternate
between different members of a finite set of cluster limits. -/
module
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.Complex.Basic
@[expose] public section
open Set Filter Topology Metric Function
namespace GeneralMultibrot.SatelliteParabolicDiskModel

theorem finite_cluster_tendsto {K S:Set ℂ}(hK:IsCompact K)(hS:S.Finite)
    (w:ℕ→ℂ)(hmem:∀ j,w j∈K)
    (hCl:∀ z∈K,MapClusterPt z atTop w→z∈S)
    (hStep:Tendsto (fun j=>dist (w (j+1)) (w j)) atTop (𝓝 0)) :
    ∃ u∈S,Tendsto w atTop (𝓝 u) := by
  obtain ⟨u,huK,hu⟩:=hK.exists_mapClusterPt (f := atTop) (u := w) (le_principal_iff.2 (Filter.mem_map.2 (Eventually.of_forall hmem)))
  have huS:=hCl u huK hu
  have hClosed:IsClosed (S\{u}):=(hS.subset diff_subset).isClosed
  have huO:u∈(S\{u})ᶜ:=by simp
  obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.1 hClosed.isOpen_compl u huO
  let r:=ε/4
  have hr:0<r:=by dsimp [r];positivity
  have hnear:∀ z∈S,z≠u→ε≤dist z u:=by
    intro z hz hne
    by_contra! hl
    have he:=hball (show z∈ball u ε from hl)
    exact he ⟨hz,by simpa using hne⟩
  let O:=ball u r∪(closedBall u (2*r))ᶜ
  have hO:IsOpen O:=isOpen_ball.union isClosed_closedBall.isOpen_compl
  have hSO:S⊆O:=by
    intro z hz
    by_cases he:z=u
    · left;rw [he];exact mem_ball_self hr
    · right
      change ¬dist z u≤2*r
      have := hnear z hz he
      dsimp [r] at *
      linarith
  have hW:Tendsto w atTop (𝓝ˢ S):=hK.tendsto_nhdsSet_of_mapClusterPt
    (Eventually.of_forall hmem) hCl
  have hWO:∀ᶠ j in atTop,w j∈O:=hW.eventually (hO.mem_nhdsSet.2 hSO)
  have hWStep:∀ᶠ j in atTop,dist (w (j+1)) (w j)<r:=
    hStep.eventually (gt_mem_nhds hr)
  obtain ⟨N,hN⟩:=eventually_atTop.1 (hWO.and hWStep)
  obtain ⟨n,hn,hnO⟩:=frequently_atTop.1 (hu.frequently (ball_mem_nhds u hr)) N
  have htail:∀ l:ℕ,w (n+l)∈ball u r:=by
    intro l
    induction l with
    | zero => simpa using hnO
    | succ l ih =>
      have hNow:=hN (n+l) (by omega)
      have hNext:=hN (n+l+1) (by omega)
      rcases hNext.1 with hgood|hbad
      · exact hgood
      · exfalso
        have ht:=dist_triangle (w (n+l+1)) (w (n+l)) u
        have hi:dist (w (n+l)) u<r:=ih
        change ¬dist (w (n+l+1)) u≤2*r at hbad
        exact hbad (by linarith [hNow.2])
  have hTailC:∀ᶠ j in atTop,w j∈closedBall u r:=eventually_atTop.2 ⟨n,fun j hj=>by
    obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le hj
    exact ball_subset_closedBall (htail l)⟩
  refine ⟨u,huS,hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hmem) ?_⟩
  intro z hz hzc
  by_contra hne
  have hZS:=hCl z hz hzc
  have hOut:z∈(closedBall u r)ᶜ:=by
    change ¬dist z u≤r
    have :=hnear z hZS hne
    dsimp [r] at *
    linarith
  obtain ⟨j,hj,hj'⟩:=((hzc.frequently (isClosed_closedBall.isOpen_compl.mem_nhds hOut)).and_eventually hTailC).exists
  exact hj hj' 

end GeneralMultibrot.SatelliteParabolicDiskModel

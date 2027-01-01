/- SOURCE ONLY. Choose one physical terminal connection ONCE
for each depth, simultaneously inside literal own and parent
filled-end host collars. No horizon-dependent reselection. -/
module
public import GeneralMultibrot.ActualB13FilledDiskPrefixStabilization
public import GeneralMultibrot.ActualB13AllDepthFixedEComparison
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualCircleEnergySeparation (childPhase_surjective_pair)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "I₁"=>Icc (0:ℝ) 1

def actual_parent_terminal_phase {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(n:ℕ)(i:Fin (T.p (n+1))):Fin (T.p n):=
  ⟨i.val%T.p n,Nat.mod_lt _ (T.p_pos n)⟩

theorem actual_parent_terminal_phase_child {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(n:ℕ)(i:Fin (T.p n))(j:Fin (T.q n)):
    actual_parent_terminal_phase T n (T.child n i j)=i:=by
  apply Fin.ext
  change (j.val*T.p n+i.val)%T.p n=i.val
  simp[Nat.add_mod,Nat.mod_eq_of_lt i.isLt]

theorem actual_terminal_parent_flower_subset {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(hc:c∈RepellingInfinite d)(n:ℕ)(i:Fin (T.p (n+1))):
    T.K (n+1) i⊆T.K n (actual_parent_terminal_phase T n i):=by
  obtain ⟨k,j,rfl⟩:=childPhase_surjective_pair (p:=T.p n) (q:=T.q n) i
  rw[actual_parent_terminal_phase_child]
  exact T.child_subset hc n k j

structure FixedTerminalInParentOwnCollars {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    (V:RetainedB8Tower T hc Hphys m H C)(n:ℕ) where
  base:FixedModelTerminalAt T n
  own:∀i:Fin (T.p (n+1)),MapsTo ((criticalIter d c)^[i.val]∘base.g) I₁
    (V.W (n+1) i).A.V
  parent:∀i:Fin (T.p (n+1)),MapsTo ((criticalIter d c)^[i.val]∘base.g) I₁
    (V.W n (actual_parent_terminal_phase T n i)).A.V

theorem actual_choose_fixed_terminal_parent_own_collars
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    (V:RetainedB8Tower T hc Hphys m H C)(n:ℕ):
    Nonempty (FixedTerminalInParentOwnCollars V n):=by
  let W:=fun i:Fin (T.p (n+1))=>(V.W (n+1) i).A.V∩(V.W n (actual_parent_terminal_phase T n i)).A.V
  have hW:∀i,IsOpen (W i):=fun i=>(V.W (n+1) i).A.Vjordan.isOpen.inter
    (V.W n (actual_parent_terminal_phase T n i)).A.Vjordan.isOpen
  have hK:∀i,T.K (n+1) i⊆W i:=fun i=>subset_inter (V.W (n+1) i).A.KV
    ((actual_terminal_parent_flower_subset T hc n i).trans (V.W n (actual_parent_terminal_phase T n i)).A.KV)
  obtain ⟨g,hg,hM⟩:=actual_tower_terminal_connector T hc n W hW hK
  exact ⟨⟨⟨g,hg,fun i=>(hM i).mono_right inter_subset_right⟩,
    fun i=>(hM i).mono_right (inter_subset_left.trans inter_subset_left),
    fun i=>(hM i).mono_right (inter_subset_left.trans inter_subset_right)⟩⟩

/-- A chosen all-depth family of these fixed physical paths.
The same member is used in all comparisons and refinements. -/
noncomputable def actual_fixed_terminal_parent_own_family
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    (V:RetainedB8Tower T hc Hphys m H C):∀n,FixedTerminalInParentOwnCollars V n:=
  fun n=>Classical.choice (actual_choose_fixed_terminal_parent_own_collars V n)

end GeneralMultibrot.ActualNormalizedFilledEnd

/- Local finite true-chart atlases need not have a common cap bound
before choosing the fixed model coefficient. Each local bound is
valid uniformly for all sufficiently large physical parameter disks.
Compact model boundary chooses only finitely many such local bounds,
and then chooses the one common cap. No physical-domain inclusion is
inferred by this compactness argument. Source only. -/
module
public import Mathlib.Data.Real.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic.Choose
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace GeneralMultibrot.ActualPrimitiveCommonCapAfterLocalCover

theorem actual_common_cap_after_local_cover
    {Y:Type*}[TopologicalSpace Y]{B:Set Y}(hB:IsCompact B)
    (L₀:ℝ)(P:ℝ→Set Y→ℕ→Prop)
    (hLocal:∀y∈B,∃V:Set Y,∃m:ℕ,∃Ly:ℝ,
      IsOpen V∧y∈V∧∀L≥Ly,P L V m):
    ∃L:ℝ,L₀≤L∧∀y∈B,∃V:Set Y,∃m:ℕ,
      IsOpen V∧y∈V∧P L V m:=by
  classical
  have hLocal':∀y:B,∃V:Set Y,∃m:ℕ,∃Ly:ℝ,
      IsOpen V∧(y:Y)∈V∧∀L≥Ly,P L V m:=fun y=>hLocal y y.2
  choose V m Ly hVo hVy hP using hLocal'
  have hCov:B⊆⋃y:B,V y:=fun y hy=>mem_iUnion.2 ⟨⟨y,hy⟩,hVy ⟨y,hy⟩⟩
  obtain ⟨s,hs⟩:=hB.elim_finite_subcover V hVo hCov
  have hb:∀u:Finset B,∃L:ℝ,L₀≤L∧∀y∈u,Ly y≤L:=by
    intro u
    induction u using Finset.induction_on with
    | empty=>exact ⟨L₀,le_rfl,by simp⟩
    | @insert y u hy hu =>
      obtain ⟨L,hL,hU⟩:=hu
      refine ⟨max (Ly y) L,hL.trans (le_max_right _ _),?_⟩
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl|hz
      · exact le_max_left _ _
      · exact (hU z hz).trans (le_max_right _ _)
  obtain ⟨L,hL,hLy⟩:=hb s
  refine ⟨L,hL,?_⟩
  intro y hy
  obtain ⟨z,hz⟩:=mem_iUnion.1 (hs hy)
  obtain ⟨hzS,hzV⟩:=mem_iUnion.1 hz
  exact ⟨V z,m z,hVo z,hzV,hP z L (hLy z hzS)⟩
end GeneralMultibrot.ActualPrimitiveCommonCapAfterLocalCover

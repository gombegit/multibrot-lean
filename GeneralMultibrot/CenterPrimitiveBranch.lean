/-
SPDX-License-Identifier: Apache-2.0
All true primitive-center phase boundary local branch geometry.
Adapts the degree-independent small regulated segment argument and
backward propagation of KahnTreeB.bra (Kurik pinned reference), but
uses all d actual rotated preimage sheets, not the quadratic sign.
-/
module
public import GeneralMultibrot.CenterPrimitiveConnector
public import GeneralMultibrot.CenterPrimitiveAttachment
public import GeneralMultibrot.PrimitiveCornerAvoidance

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPrimitiveConnector GeneralMultibrot.CenterPrimitiveAttachment
open GeneralMultibrot.CenterRegulatedMaps GeneralMultibrot.CenterRegulatedCollision
open GeneralMultibrot.PrimitiveRegulatedCore GeneralMultibrot.PrimitiveRegulatedTopology
open GeneralMultibrot.PrimitivePathArcs GeneralMultibrot.PrimitiveFiniteRegulatedHull
open GeneralMultibrot.CenterUniformExpansion GeneralMultibrot.CenterFatouNull
open GeneralMultibrot.PrimitiveCornerAvoidance
open scoped Classical

namespace GeneralMultibrot.CenterPrimitiveBranch
noncomputable section
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false

variable {d p : ℕ} {c : ℂ} (hd : 2≤d) (hc : IsCenter d c p) (M : MarkedCoordinates d p c)
local notation "K" => filledJuliaSet d c
local notation "T" => Tr d c M.φ
local notation "F" => criticalIter d c
local notation "E" => phaseDisks d p c
local notation "Y" => orbitVertices d p c
local notation "Q" => hull K M.φ 0 Y
local notation "D(" i ")" => closure (U d c i)
local notation "⟦" x ", " y "⟧" => seg K M.φ x y

include hd hc M

theorem tr_eq_disk_union_hull : T=E∪Q := by
  ext w
  constructor
  · intro hw
    rw [trFinite hc M] at hw
    rcases hw with hw|hw
    · obtain ⟨i,hi,hw⟩ := mem_iUnion₂.1 hw
      exact Or.inl (mem_iUnion.2 ⟨⟨i,Finset.mem_range.mp hi⟩,hw⟩)
    · obtain ⟨i,hi,hw⟩ := mem_iUnion₂.1 hw
      exact Or.inr (mem_hull.2 ⟨Z d c i,⟨i,Finset.mem_range.mp hi,rfl⟩,hw⟩)
  · rintro (h|h)
    · obtain ⟨i,hi⟩ := mem_iUnion.1 h
      exact Or.inl ⟨i,hi⟩
    · obtain ⟨z,⟨i,hi,rfl⟩,hz⟩ := mem_hull.1 h
      exact Or.inr ⟨i,hz⟩

variable (hDisj : ∀ i<p,∀ j<p,i≠j→Disjoint (closure (U d c i)) (closure (U d c j)))
include hDisj

/-- True finite regulated segments to a given phase boundary point
shrink in the ambient topology as their outside endpoint approaches it. -/
theorem primitive_small_segment {e : ℕ} {x : ℂ} (hx : x∈D(e)) {O : Set ℂ} (hO : O∈𝓝 x) :
    ∀ᶠ y in 𝓝 x,y∈T\D(e)→⟦y,x⟧⊆O := by
  let i : Fin p := ⟨e%p,Nat.mod_lt _ hc.periodic.1⟩
  have he : U d c e=U d c i := Vmod hc e
  let B : Set ℂ := ⋃ j∈{j : Fin p | j≠i},D((j:ℕ))
  have hBc : IsClosed B := (toFinite {j : Fin p | j≠i}).isClosed_biUnion fun j _=>isClosed_closure
  have hxB : x∉B := by
    intro h
    obtain ⟨j,hji,hxj⟩ := mem_iUnion₂.1 h
    exact Set.disjoint_left.mp (hDisj i i.isLt j j.isLt (fun h=>hji (Fin.ext h.symm))) (he ▸ hx) hxj
  have hNearDisk : ∀ᶠ y in 𝓝 x,y∈E→y∈D(e) := by
    filter_upwards [hBc.isOpen_compl.mem_nhds hxB] with y hy' hy
    obtain ⟨j,hj⟩ := mem_iUnion.1 hy
    by_cases hji : j=i
    · subst j
      rw [he]
      exact hj
    · exact False.elim (hy' (mem_iUnion₂.2 ⟨j,hji,hj⟩))
  have A := actual_orbit_fin hd hc M
  have hNearHull : ∀ᶠ y in 𝓝 x,y∈Q→⟦y,x⟧⊆O := by
    by_cases hxQ : x∈Q
    · exact eventually_nhdsWithin_iff.1 (A.near hxQ hO)
    · filter_upwards [A.compact.isClosed.isOpen_compl.mem_nhds hxQ] with y hy hyQ
      exact False.elim (hy hyQ)
  filter_upwards [hNearDisk,hNearHull] with y h1 h2 hy
  have hy' := hy.1
  rw [tr_eq_disk_union_hull hd hc M] at hy'
  rcases hy' with h|h
  · exact False.elim (hy.2 (h1 h))
  · exact h2 h

/-- Near a point of any true closed phase, outside points cannot map
into its successor. For a noncritical phase, all other d−1 rotated
preimages are separated by the actual closed-phase injection. For
the critical phase, all rotated copies are exactly that phase. -/
theorem primitive_near_phase_back {e : ℕ} {x : ℂ} (hx : x∈D(e)) :
    ∀ᶠ y in 𝓝 x,y∉D(e)→F y∉D(e+1) := by
  by_cases h : e%p=0
  · have he : U d c e=U d c 0 := by rw [Vmod hc e,h]
    refine Eventually.of_forall fun y hy hFy=>?_
    obtain ⟨ζ,hζ,hy'⟩ := Vpre hd hc M hFy
    rw [he,actual_rotation_closure hd hζ,
      show (fun w : ℂ=>ζ*w) '' U d c 0=U d c 0 from critical_component_rotation hd hc hζ] at hy'
    exact hy (by rwa [he])
  · have h0 : (0:ℂ)∉D(e) := by
      rw [Vmod hc e]
      exact zero_not_phase hd hc M hDisj (Nat.pos_of_ne_zero h) (Nat.mod_lt _ hc.periodic.1)
    have hxBad := V_not_bad hd hc M h0 hx
    filter_upwards [(badClosed hd hc M e).isOpen_compl.mem_nhds hxBad] with y hy hyOut
    exact avoid_image hd hc M hyOut hy

/-- Local actual branch uniqueness at every boundary point of a
closed phase, written in terms of real regulated segments. -/
def BranchAround (d : ℕ) (c : ℂ) (φ : Set ℂ→ℂ→ℂ) (e : ℕ) : Prop :=
  ∀ x∈closure (U d c e)∩frontier (filledJuliaSet d c),∃ η>0,
    ∀ y∈Tr d c φ\closure (U d c e),∀ y'∈Tr d c φ\closure (U d c e),
      dist y x<η→dist y' x<η→∀ q∈seg (filledJuliaSet d c) φ y y',q∉closure (U d c e)

/-- Propagate true branch uniqueness one step backwards. All actual
nonidentity dth-root preimages are excluded locally using the verified
closed phase charts, so no sign-specific argument survives. -/
theorem primitive_branch_step {e : ℕ} (hBra : BranchAround d c M.φ (e+1)) :
    BranchAround d c M.φ e := by
  intro x hx
  have hFxJ : F x∈frontier K := by
    change x∈F^[1] ⁻¹' frontier K
    rw [iterate_preimage_frontier hd c]
    exact hx.2
  obtain ⟨η',hη',hBranch⟩ := hBra (F x) ⟨Vstep hd hc M hx.1,hFxJ⟩
  have hx0 : x≠0 := fun h=>hx.2.2 (h ▸ zInt hd hc 0)
  have hH := primitive_small_segment hd hc M hDisj hx.1
    (isClosed_singleton.isOpen_compl.mem_nhds (show x∈({0}:Set ℂ)ᶜ from hx0))
  have hF : Continuous F := by unfold criticalIter;fun_prop
  have hClose : ∀ᶠ y in 𝓝 x,dist (F y) (F x)<η' :=
    hF.continuousAt.eventually (ball_mem_nhds _ hη')
  have hBack := primitive_near_phase_back hd hc M hDisj hx.1
  obtain ⟨η,hη,hAll⟩ := Metric.eventually_nhds_iff.1 (hH.and (hClose.and hBack))
  refine ⟨η,hη,?_⟩
  intro y hy y' hy' hyx hy'x q hq hqD
  have hYa := hAll hyx
  have hYb := hAll hy'x
  have kx := Vfill hd hc M hx.1
  have ky := trFill hd hc M hy.1
  have ky' := trFill hd hc M hy'.1
  have h0 : (0:ℂ)∉⟦y,y'⟧ := by
    intro h
    rcases tri M ky ky' kx h with h|h
    · exact (hYa.1 hy h) rfl
    · rw [sym M kx ky'] at h
      exact (hYb.1 hy' h) rfl
  have him := marked_seg_forward_avoiding_zero hd M (zeroFill hd hc) ky ky' h0
  exact hBranch (F y) ⟨trImage hd hc M hy.1,hYa.2.2 hy.2⟩
    (F y') ⟨trImage hd hc M hy'.1,hYb.2.2 hy'.2⟩ hYa.2.1 hYb.2.1 (F q)
    (him ▸ mem_image_of_mem _ hq) (Vstep hd hc M hqD)

/-- Every actual primitive phase has the local branch property used
in the true exterior angular corner proof. -/
theorem primitive_branch_all (hp : 2≤p) (e : ℕ) : BranchAround d c M.φ e := by
  have h1 : BranchAround d c M.φ 1 := by
    intro x hx
    exact ⟨1,one_pos,fun y hy y' hy' _ _=>leafOne hd hc M hDisj hp y hy.1 y' hy'.1 hy.2 hy'.2⟩
  have hmod : ∀ e : ℕ,BranchAround d c M.φ e↔BranchAround d c M.φ (e%p) := by
    intro e;unfold BranchAround;rw [Vmod hc e]
  have hbase : BranchAround d c M.φ (p+1) := (hmod (p+1)).2 (by
    rw [show (p+1)%p=1 by simp [Nat.mod_eq_of_lt (by omega : 1<p)]];exact h1)
  have hDown : ∀ n e : ℕ,e+n=p+1→BranchAround d c M.φ e := by
    intro n
    induction n with
    | zero=>intro e he;rw [show e=p+1 by omega];exact hbase
    | succ n ih=>
      intro e he
      exact primitive_branch_step hd hc M hDisj (ih (e+1) (by omega))
  have he := Nat.mod_lt e hc.periodic.1
  exact (hmod e).2 (hDown (p+1-e%p) (e%p) (by omega))

/-- The required actual local branch-connectedness of off-disk hull
points follows from the physical regulated branch property. -/
theorem actual_primitive_local_branch (hp : 2≤p) (e : ℕ) :
    LocalBranchConnected T D(e) := by
  intro x hx
  have hxU : x∈frontier (U d c e) := by
    refine ⟨hx.1,?_⟩
    intro h
    exact hx.2.2 (interior_mono (fun w hw=>Or.inl ⟨e,subset_closure hw⟩) h)
  have hxJ := fatou_frontier_in_julia hd (compU hd hc e) hxU
  obtain ⟨η,hη,hBra⟩ := primitive_branch_all hd hc M hDisj hp e x ⟨hx.1,hxJ⟩
  refine ⟨η,hη,?_⟩
  intro y hy y' hy' h1 h2
  have ⟨hA,_⟩ := M.cont.seg_spec arcFact (trFill hd hc M hy.1) (trFill hd hc M hy'.1)
  exact ⟨⟦y,y'⟧,fun q hq=>⟨trSeg hd hc M hy.1 hy'.1 hq,hBra y hy y' hy' h1 h2 q hq⟩,
    hA.isPreconnected,hA.left_mem,hA.right_mem⟩

end
end GeneralMultibrot.CenterPrimitiveBranch

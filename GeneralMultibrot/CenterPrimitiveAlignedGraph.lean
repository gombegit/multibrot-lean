/-
SPDX-License-Identifier: Apache-2.0
Actual all-degree primitive aligned proper-path graph, with genuine
end separation, complete-block flag injectivity under return and
quantitative graph distance. These are physical plane versions of
KahnTree.ends_ne, blocks, dist, at arbitrary inverse generation.
-/
module
public import GeneralMultibrot.PrimitiveAlignedPathHomotopy
public import GeneralMultibrot.CenterPrimitiveDiskCount

@[expose] public section
open Set Filter Topology Metric Function
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPrimitiveConnector GeneralMultibrot.CenterPrimitivePreimageContacts
open GeneralMultibrot.CenterPrimitiveLevelHull GeneralMultibrot.CenterPrimitiveLevelConnectors
open GeneralMultibrot.CenterPrimitiveLevelDynamics GeneralMultibrot.CenterPrimitiveEdgeDynamics
open GeneralMultibrot.CenterPrimitiveDiskCount
open GeneralMultibrot.PrimitiveRegulatedCore GeneralMultibrot.PrimitiveFiniteRegulatedHull
open GeneralMultibrot.PrimitiveAlignedPathCore GeneralMultibrot.PrimitiveAlignedPathHomotopy
open GeneralMultibrot.PrimitiveHorizontalRetraction GeneralMultibrot.PrimitiveHomotopyLiftEnds
open GeneralMultibrot.PrimitiveHorizontalGluing
open scoped Classical

namespace GeneralMultibrot.CenterPrimitiveAlignedGraph
noncomputable section
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false

variable {d p : ℕ} {c : ℂ} (hd : 2≤d) (hc : IsCenter d c p) (M : MarkedCoordinates d p c)
variable (hDisj : ∀ i : ℕ,i<p→∀ j : ℕ,j<p→i≠j→Disjoint (closure (U d c i)) (closure (U d c j)))
local notation "K" => filledJuliaSet d c
local notation "F" => criticalIter d c
local notation "Q(" m ")" => hull K M.φ 0 (preVertices d p c m)
local notation "D(" m ")" => preDiskUnion d p c m
local notation "Ed(" m ")" => Ed K M.φ 0 (preVertices d p c m) (preDiskUnion d p c m)
include hd hc M hDisj

/-- Physical aligned graph with actual disk components as labels. -/
def levelGraph (m : ℕ) : SimpleGraph (Set ℂ) where
  Adj u v := ∃ x y,Ed(m) x y∧u=connectedComponentIn D(m) x∧v=connectedComponentIn D(m) y
  symm := ⟨by
    rintro u v ⟨x,y,h,rfl,rfl⟩
    exact ⟨y,x,(actual_primitive_level_connector_data hd hc M hDisj m).ed_symm h,rfl,rfl⟩⟩
  loopless := ⟨by
    rintro u ⟨x,y,h,hu,hv⟩
    exact (actual_primitive_level_connector_data hd hc M hDisj m).ends' h (hu.symm.trans hv)⟩

/-- Adjacency is exactly genuine nontrivial proper aligned paths, not an
abstract postulated graph edge. -/
theorem actual_level_graph_adj (m : ℕ) (u v : Set ℂ) :
    (levelGraph hd hc M hDisj m).Adj u v↔
      ∃ b : C(unitInterval,ℂ),PhysicalAligned D(m) Q(m) b ∧
        u=connectedComponentIn D(m) (b 0)∧v=connectedComponentIn D(m) (b 1) :=
  (aligned_edge_iff (actual_primitive_level_connector_data hd hc M hDisj m) u v).symm

def actual_level_blocks (m : ℕ) : Blocks (levelGraph hd hc M hDisj m) :=
  (actual_primitive_level_connector_data hd hc M hDisj m).blocks (j:=id) Function.injective_id (fun _ _=>Iff.rfl)

theorem actual_level_ends_ne (m : ℕ) {b : C(unitInterval,ℂ)} (hb : PhysicalAligned D(m) Q(m) b) :
    connectedComponentIn D(m) (b 0)≠connectedComponentIn D(m) (b 1) :=
  aligned_ends_ne (actual_primitive_level_connector_data hd hc M hDisj m) hb

/-- Full actual iterate pullback form of the aligned condition, as
used in Kahn's retained walk model: a physical homotopy representative
has open interior with actual F^m-image on the base hull. -/
theorem actual_level_aligned_iff (m : ℕ) (b : C(unitInterval,ℂ)) :
    PhysicalAligned D(m) Q(m) b↔
    HorizontalProper D(m) b∧¬HorizontalTrivial D(m) b∧
      ∃ g : C(unitInterval,ℂ),HorizontalHomotopic D(m) b g∧
        ∀ t : unitInterval,t≠0→t≠1→F^[m] (g t)∈Tr d c M.φ := by
  constructor
  · rintro ⟨hb,hNT,g,hg,hgm⟩
    refine ⟨hb,hNT,g,hg,fun t _ _=>?_⟩
    change g t∈F^[m] ⁻¹' Tr d c M.φ
    rw [actual_preimage_hull_eq hd hc M m]
    exact hgm t
  · rintro ⟨hb,hNT,g,hg,hgm⟩
    refine ⟨hb,hNT,g,hg,fun t=>?_⟩
    have hP : HorizontalProper D(m) g := by
      obtain ⟨H,h0,h1,hH⟩ := hg
      exact (show (fun t=>H (1,t))=g from funext h1) ▸ hH 1
    by_cases ht0 : t=0
    · rw [ht0];exact Or.inl hP.1
    by_cases ht1 : t=1
    · rw [ht1];exact Or.inl hP.2.1
    exact actual_preimage_hull_eq hd hc M m ▸ hgm t ht0 ht1

def iterMap (d : ℕ) (c : ℂ) (m : ℕ) : C(ℂ,ℂ) := ⟨(criticalIter d c)^[m],(show Continuous (criticalIter d c) from by unfold criticalIter;fun_prop).iterate m⟩

theorem actual_level_hom_map (m : ℕ) {b b' : C(unitInterval,ℂ)} (hHom : HorizontalHomotopic D(m) b b') :
    HorizontalHomotopic D(0) ((iterMap d c m).comp b) ((iterMap d c m).comp b') := by
  apply horizontal_hom_map _ _ hHom
  ext w
  change w∈D(m)↔F^[m] w∈D(0)
  simpa using (iterate_disks_mem hd hc M 0 m (w:=w))

/-- Source KahnTree.blocks' flag-injectivity consequence: two actual
nontrivial aligned arcs in one physical block with a common initial
disk and homotopic genuine images are properly homotopic themselves. -/
theorem actual_level_flag_injective (m : ℕ) {X : Set ℂ} (hX : IsX K M.φ 0 (preVertices d p c m) D(m) X)
    {b b' : C(unitInterval,ℂ)} (hb : PhysicalAligned D(m) Q(m) b) (hb' : PhysicalAligned D(m) Q(m) b')
    (h0 : connectedComponentIn D(m) (b 0)=connectedComponentIn D(m) (b' 0))
    (hb0 : blockContains D(m) X (connectedComponentIn D(m) (b 0)))
    (hb1 : blockContains D(m) X (connectedComponentIn D(m) (b 1)))
    (hb1' : blockContains D(m) X (connectedComponentIn D(m) (b' 1)))
    (hIm : HorizontalHomotopic D(0) ((iterMap d c m).comp b) ((iterMap d c m).comp b')) :
    HorizontalHomotopic D(m) b b' := by
  have B := actual_primitive_level_connector_data hd hc M hDisj m
  obtain ⟨g,hg,hg0,hg1,hgOff,hgEq⟩ := aligned_rep_in_block B hX hb hb0 hb1
  obtain ⟨g',hg',hg0',hg1',hgOff',hgEq'⟩ := aligned_rep_in_block B hX hb' (h0 ▸ hb0) hb1'
  have g0 : g 0=g' 0 := B.one hX hg0.1 hg0'.1 hg0.2 (by
    rw [←hgEq,h0,hgEq'];exact mem_connectedComponentIn hg0'.2)
  have g1 : g 1=g' 1 := by
    by_contra hne
    have hE := actual_ed_image hd hc M (B.ed hX hg1.1 hg1'.1 hg1.2 hg1'.2 hne)
    have m1 := actual_level_hom_map hd hc M hDisj m hg
    have m2 := actual_level_hom_map hd hc M hDisj m hg'
    have m3 := horizontal_trans (horizontal_trans (horizontal_symm m1) hIm) m2
    have he := (horizontal_hom_ends subset_rfl m3).2
    exact (actual_primitive_level_connector_data hd hc M hDisj 0).ends' hE he
  exact horizontal_trans (horizontal_trans hg (hom_same_component B hX g g' hg0 hg1 g0 g1 hgOff hgOff'))
    (horizontal_symm hg')

/-- Actual distance bound for every nontrivial aligned base arc,
not merely representatives already known to be regulated Eds. -/
theorem actual_aligned_distance (l : ℕ) {b : C(unitInterval,ℂ)} (hb : PhysicalAligned D(0) Q(0) b) :
    2^l≤(levelGraph hd hc M hDisj (p*l)).dist
      (connectedComponentIn D(p*l) (b 0)) (connectedComponentIn D(p*l) (b 1)) := by
  have B := actual_primitive_level_connector_data hd hc M hDisj 0
  obtain ⟨g,hg,X,hX,h0,h1,hOff,hne⟩ := aligned_rep B hb
  have he : D(0)⊆D(p*l) := by simpa using disks_mono hd hc M 0 (p*l)
  obtain ⟨e0,e1⟩ := horizontal_hom_ends he hg
  rw [e0,e1]
  exact actual_primitive_graph_distance hd hc M hDisj l (B.ed hX h0.1 h1.1 h0.2 h1.2 hne)
    (j:=id) Function.injective_id (fun _ _=>Iff.rfl)

end
end GeneralMultibrot.CenterPrimitiveAlignedGraph

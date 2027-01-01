/-
SPDX-License-Identifier: Apache-2.0
The actual arbitrary-degree primitive subdivision lemma [Kah06 4.8].
Adapted from Kaarel Kurik's KahnTreeA1.lean at pinned revision,
with true degree-d orbit/Fatou and marked regulated arc geometry.
-/
module
public import GeneralMultibrot.CenterPrimitiveEdgeDynamics
public import GeneralMultibrot.PrimitiveRepellingArc
public import GeneralMultibrot.CenterActualBasin

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPrimitiveConnector GeneralMultibrot.CenterPrimitivePreimageContacts
open GeneralMultibrot.CenterPrimitiveLevelHull GeneralMultibrot.CenterPrimitiveLevelConnectors
open GeneralMultibrot.CenterPrimitiveLevelDynamics GeneralMultibrot.CenterPrimitiveEdgeDynamics
open GeneralMultibrot.PrimitiveRegulatedCore GeneralMultibrot.PrimitiveRegulatedTopology
open GeneralMultibrot.PrimitivePathArcs GeneralMultibrot.PrimitiveFiniteRegulatedHull
open GeneralMultibrot.PrimitiveRepellingArc GeneralMultibrot.CenterActualBasin
open GeneralMultibrot.CenterUniformExpansion GeneralMultibrot.PrimitiveLiftShrink
open GeneralMultibrot.CenterDynamicalLC GeneralMultibrot.PolynomialCovering
open scoped Classical

namespace GeneralMultibrot.CenterPrimitiveSubdivision
noncomputable section
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false

variable {d p : ℕ} {c : ℂ} (hd : 2≤d) (hc : IsCenter d c p) (M : MarkedCoordinates d p c)
local notation "K" => filledJuliaSet d c
local notation "F" => criticalIter d c
local notation "⟦" x ", " y "⟧" => seg K M.φ x y
local notation "Q(" m ")" => hull K M.φ 0 (preVertices d p c m)
local notation "D(" m ")" => preDiskUnion d p c m
local notation "Ed(" m ")" => Ed K M.φ 0 (preVertices d p c m) (preDiskUnion d p c m)
include hd hc M

/-- Every actual Fatou point fixed by F^p belongs to a base phase. -/
theorem fixed_interior_in_base_disks {q : ℂ} (hq : q∈interior K) (hfix : F^[p] q=q) :
    q∈D(0) := by
  obtain ⟨n,j,hj,hn⟩ := center_actual_to_basin hd hc hq
  have hep : F^[n] q∈phaseDisks d p c := mem_iUnion.2 ⟨⟨j,hj⟩,subset_closure hn⟩
  have hN : n≤p*(n+1) := (show n≤n+1 by omega).trans (Nat.le_mul_of_pos_left _ hc.periodic.1)
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hN
  have hRet : F^[p*(n+1)] q=q := by
    rw [iterate_mul];exact Function.iterate_fixed hfix (n+1)
  rw [hm,add_comm,iterate_add_apply] at hRet
  rw [disks_level_zero hd hc M,←hRet]
  exact phaseDisks_forward_iterate hd hc M m hep

/-- Uniform Julia expansion implies repelling for every positive
period, not only the least period. -/
theorem fixed_julia_repelling {q : ℂ} (hqJ : q∈frontier K) (hfix : F^[p] q=q) :
    1<‖deriv (F^[p]) q‖ := by
  obtain ⟨hFin,hPO,_⟩ := center_finite_interiority hd hc
  have hμ0 : cycleMultiplier d c q p≠0 := by
    intro h
    obtain ⟨i,hi,hzero⟩ := (cycleMultiplier_eq_zero_iff hd c q p).1 h
    have hJ : orbitPoint d c q i∈frontier K := by
      change q∈F^[i] ⁻¹' frontier K
      rwa [iterate_preimage_frontier hd c]
    rw [hzero] at hJ
    exact hJ.2 (hPO 0)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (uniform_julia_expand hd c hFin
    (fun j _=>hPO j) (by norm_num : 0<(1:ℝ)))
  let k := N+1
  have hpn : N≤p*k := (show N≤k by dsimp [k];omega).trans (Nat.le_mul_of_pos_left k hc.periodic.1)
  have hi := hN (p*k) hpn q hqJ
  rw [deriv_iterate_eq_cycleMultiplier,cycleMultiplier_multiple ⟨hc.periodic.1,hfix⟩,norm_pow] at hi
  rw [deriv_iterate_eq_cycleMultiplier]
  by_contra! hμ
  have hpos : 0<‖cycleMultiplier d c q p‖^k := pow_pos (norm_pos_iff.2 hμ0) _
  have hpw : ‖cycleMultiplier d c q p‖^k≤1 := pow_le_one₀ (norm_nonneg _) hμ
  exact (not_lt_of_ge ((one_le_inv₀ hpos).2 hpw)) hi

variable (hDisj : ∀ i : ℕ,i<p→∀ j : ℕ,j<p→i≠j→Disjoint (closure (U d c i)) (closure (U d c j)))
include hDisj

theorem edge_left_julia {m : ℕ} {x y : ℂ} (h : Ed(m) x y) : x∈frontier K := by
  have B := actual_primitive_level_connector_data hd hc M hDisj m
  have hxK := B.EK h.xE
  refine ⟨subset_closure hxK,?_⟩
  intro hxI
  obtain ⟨V,hV,hxV⟩ := mem_iUnion₂.1 h.xE
  have hxVo := hV.1.mem_of_int hxV hxI
  obtain ⟨ε,hε,hVball⟩ := Metric.mem_nhds_iff.1 (hV.1.isOpen.mem_nhds hxVo)
  obtain ⟨r,hr,hrx,hrdist⟩ := M.cont.seg_near arcFact
    hxK (B.EK h.yE) h.ne (lt_min hε (dist_pos.2 h.ne.symm))
  have hry : r≠y := fun e=>(hrdist.trans_le (min_le_right _ _)).ne (congrArg (fun w=>dist w x) e)
  exact h.int r hr hrx hry (mem_iUnion₂.2 ⟨V,hV,subset_closure
    (hVball (hrdist.trans_le (min_le_left _ _)))⟩)

/-- Every base connector is strictly subdivided by a physical disk of
generation p in its interior. This is the key doubling step. -/
theorem actual_kahn_4_8 {x y : ℂ} (h : Ed(0) x y) :
    ∃ w∈⟦x,y⟧,w≠x∧w≠y∧w∈D(p) := by
  by_contra hn
  push Not at hn
  have B := actual_primitive_level_connector_data hd hc M hDisj 0
  have hxK := B.EK h.xE
  have hyK := B.EK h.yE
  have hs : D(0)⊆D(p) := by simpa using disks_mono hd hc M 0 p
  have hQ : Q(0)⊆Q(p) := by simpa using root_hull_mono hd hc M 0 p
  have hE : Ed(p) x y := ⟨hQ h.xQ,hQ h.yQ,hs h.xE,hs h.yE,h.ne,hn⟩
  have hI := actual_ed_image hd hc M hE
  obtain ⟨h1,h2⟩ := map_segment_iterate hd hc M hxK hyK hn (n:=p) (by omega)
  have ex : x=F^[p] x := B.bridge h hI (period_preserves_base_disk hd hc M hDisj h.xE)
    (period_preserves_base_disk hd hc M hDisj h.yE)
  have ey : y=F^[p] y := B.bridge (B.ed_symm h) (B.ed_symm hI)
    (period_preserves_base_disk hd hc M hDisj h.yE) (period_preserves_base_disk hd hc M hDisj h.xE)
  rw [←ex,←ey] at h2
  have hdiff : Differentiable ℂ (F^[p]) := (show Differentiable ℂ F from by unfold criticalIter;fun_prop).iterate p
  refine no_repelling (M.cont.seg_spec arcFact hxK hyK).1 h.ne hdiff h1 h2 ex.symm ey.symm (fun q hq hfix=>?_ )
  apply fixed_julia_repelling hd hc M _ hfix
  by_cases hqx : q=x
  · subst q;exact edge_left_julia hd hc M hDisj h
  by_cases hqy : q=y
  · subst q;exact edge_left_julia hd hc M hDisj (B.ed_symm h)
  refine ⟨subset_closure (segK M hxK hyK hq),?_⟩
  exact fun hqI=>h.int q hq hqx hqy (fixed_interior_in_base_disks hd hc M hqI hfix)

end
end GeneralMultibrot.CenterPrimitiveSubdivision

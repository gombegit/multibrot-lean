/-
SPDX-License-Identifier: Apache-2.0
Actual finite inverse hulls in the arbitrary-degree primitive center.
The complete identities below upgrade the earlier one-sided cover,
and the closure-disjointness proof uses genuine phase coordinates.
-/
module
public import GeneralMultibrot.CenterPrimitivePreimageContacts

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPrimitiveConnector GeneralMultibrot.CenterPrimitivePreimageContacts
open GeneralMultibrot.CenterRegulatedMaps GeneralMultibrot.CenterComponentDynamics GeneralMultibrot.CenterRegulatedCollision
open GeneralMultibrot.PrimitiveRegulatedCore GeneralMultibrot.PrimitiveRegulatedTopology
open GeneralMultibrot.PrimitiveFiniteRegulatedHull GeneralMultibrot.PrimitivePathArcs
open scoped Classical

namespace GeneralMultibrot.CenterPrimitiveLevelHull
noncomputable section
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false

def preDiskUnion (d p : ℕ) (c : ℂ) (m : ℕ) : Set ℂ :=
  ⋃ V∈prePhases d p c m,closure V

variable {d p : ℕ} {c : ℂ} (hd : 2≤d) (hc : IsCenter d c p) (M : MarkedCoordinates d p c)
local notation "K" => filledJuliaSet d c
local notation "T" => Tr d c M.φ
local notation "F" => criticalIter d c
local notation "⟦" x ", " y "⟧" => seg K M.φ x y
include hd hc M

theorem preDiskUnion_eq (m : ℕ) :
    preDiskUnion d p c m=F^[m] ⁻¹' phaseDisks d p c := by
  ext w;constructor
  · intro h
    obtain ⟨V,⟨hV,i,hMap⟩,hw⟩ := mem_iUnion₂.1 h
    have hf : Continuous F := by unfold criticalIter;fun_prop
    have h := image_closure_subset_closure_image (hf.iterate m) (mem_image_of_mem (F^[m]) hw)
    rw [hMap] at h
    exact mem_iUnion.2 ⟨i,h⟩
  · intro h
    obtain ⟨i,hi⟩ : ∃ i : Fin p,F^[m] w∈closure (U d c i) := mem_iUnion.1 h
    obtain ⟨V,hV,hMap,hw⟩ := iterate_fatou_preimage_closure hd hc M (compU hd hc i) m hi
    exact mem_iUnion₂.2 ⟨V,⟨hV,i,hMap⟩,hw⟩

theorem rooted_preVertex_maps (m : ℕ) {y w : ℂ}
    (hy : y∈preVertices d p c m) (hw : w∈⟦0,y⟧) : F^[m] w∈T := by
  induction m generalizing y w with
  | zero =>
    change y∈orbitVertices d p c at hy
    obtain ⟨i,hi,rfl⟩ := hy
    exact Or.inr ⟨i,hw⟩
  | succ m ih =>
    have hK := preVertices_fill hd hc M (m+1) hy
    have hy' : F y∈preVertices d p c m := by
      change F^[m] (F y)∈orbitVertices d p c
      change F^[m+1] y∈orbitVertices d p c at hy
      simpa only [iterate_succ_apply] using hy
    have hcZ : c=Z d c 1 := by simp [Z,criticalIter,zero_pow (by omega : d≠0)]
    have hc' : c∈preVertices d p c m := by
      change F^[m] c∈orbitVertices d p c
      have h := orbit_all_in_vertices hd hc M (m+1)
      rw [Z,iterate_succ_apply] at h
      rw [show F 0=c from hcZ.symm] at h
      exact h
    have hI := marked_seg_forward_from_zero hd M (zeroFill hd hc) hK
    have hFw : F w∈⟦c,F y⟧ := hI ▸ mem_image_of_mem F hw
    rw [iterate_succ_apply]
    rcases tri M (preVertices_fill hd hc M m hc')
      (preVertices_fill hd hc M m hy') (zeroFill hd hc) hFw with h|h
    · rw [sym M (preVertices_fill hd hc M m hc') (zeroFill hd hc)] at h
      exact ih hc' h
    · exact ih hy' h

/-- Exact geometric inverse-hull identity, for every finite iterate. -/
theorem actual_preimage_hull_eq (m : ℕ) :
    F^[m] ⁻¹' T=preDiskUnion d p c m∪hull K M.φ 0 (preVertices d p c m) := by
  apply Subset.antisymm (actual_preimage_hull_cover hd hc M m)
  rintro w (h|h)
  · change w∈preDiskUnion d p c m at h
    rw [preDiskUnion_eq hd hc M] at h
    obtain ⟨i,hi⟩ : ∃ i : Fin p,F^[m] w∈closure (U d c i) := mem_iUnion.1 h
    exact Or.inl ⟨i,hi⟩
  · obtain ⟨y,hy,hw⟩ := mem_iUnion₂.1 h
    exact rooted_preVertex_maps hd hc M m hy hw

end
end GeneralMultibrot.CenterPrimitiveLevelHull

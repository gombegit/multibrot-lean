/-
SPDX-License-Identifier: Apache-2.0
Physical primitive inverse-generation dynamics. True regulated hulls
and Ed connectors, not merely abstract finite incidence.
-/
module
public import GeneralMultibrot.CenterPrimitiveLevelConnectors

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPrimitiveConnector GeneralMultibrot.CenterPrimitivePreimageContacts
open GeneralMultibrot.CenterPrimitiveLevelHull GeneralMultibrot.CenterPrimitiveLevelConnectors
open GeneralMultibrot.CenterRegulatedCollision
open GeneralMultibrot.PrimitiveRegulatedCore GeneralMultibrot.PrimitiveRegulatedTopology
open GeneralMultibrot.PrimitivePathArcs GeneralMultibrot.PrimitiveFiniteRegulatedHull
open scoped Classical

namespace GeneralMultibrot.CenterPrimitiveLevelDynamics
noncomputable section
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false

variable {d p : ℕ} {c : ℂ} (hd : 2≤d) (hc : IsCenter d c p) (M : MarkedCoordinates d p c)
local notation "K" => filledJuliaSet d c
local notation "F" => criticalIter d c
local notation "⟦" x ", " y "⟧" => seg K M.φ x y
local notation "Q(" m ")" => hull K M.φ 0 (preVertices d p c m)
local notation "D(" m ")" => preDiskUnion d p c m
include hd hc M

/-- Exact pullback identity for the finite rooted arc hull itself. -/
theorem actual_rooted_hull_preimage_eq (m : ℕ) :
    F^[m] ⁻¹' hull K M.φ 0 (orbitVertices d p c)=Q(m) := by
  ext w
  constructor
  · intro hw
    induction m generalizing w with
    | zero=>exact hw
    | succ m ih=>
      change F^[m+1] w∈hull K M.φ 0 (orbitVertices d p c) at hw
      rw [iterate_succ_apply] at hw
      obtain ⟨z,hz,hwz⟩ := mem_hull.1 (ih (F w) hw)
      obtain ⟨v,hFv,hwv⟩ := lift_rooted_segment hd hc M (preVertices_fill hd hc M m hz) hwz
      refine mem_hull.2 ⟨v,?_,hwv⟩
      change F^[m+1] v∈orbitVertices d p c
      rw [iterate_succ_apply]
      rcases hFv with h|h
      · rw [h]
        exact orbit_all_in_vertices hd hc M m
      · rw [h]
        exact hz
  · intro hw
    induction m generalizing w with
    | zero=>exact hw
    | succ m ih=>
      obtain ⟨y,hy,hw⟩ := mem_hull.1 hw
      have hyK := preVertices_fill hd hc M (m+1) hy
      have hy' : F y∈preVertices d p c m := by
        change F^[m+1] y∈orbitVertices d p c at hy
        change F^[m] (F y)∈orbitVertices d p c
        simpa only [iterate_succ_apply] using hy
      have hc' : c∈preVertices d p c m := by
        change F^[m] c∈orbitVertices d p c
        have h := orbit_all_in_vertices hd hc M (m+1)
        rw [Z,iterate_succ_apply,show F 0=c by simp [criticalIter,zero_pow (by omega : d≠0)]] at h
        exact h
      have hI := marked_seg_forward_from_zero hd M (zeroFill hd hc) hyK
      have hFw : F w∈⟦c,F y⟧ := hI ▸ mem_image_of_mem F hw
      change F^[m+1] w∈hull K M.φ 0 (orbitVertices d p c)
      rw [iterate_succ_apply]
      rcases tri M (preVertices_fill hd hc M m hc')
        (preVertices_fill hd hc M m hy') (zeroFill hd hc) hFw with h|h
      · rw [sym M (preVertices_fill hd hc M m hc') (zeroFill hd hc)] at h
        exact ih (F w) (mem_hull.2 ⟨c,hc',h⟩)
      · exact ih (F w) (mem_hull.2 ⟨F y,hy',h⟩)

theorem root_hull_mono (m n : ℕ) : Q(m)⊆Q(m+n) := by
  have hs : orbitVertices d p c ⊆ F^[n] ⁻¹' orbitVertices d p c := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := hy
    change F^[n] (Z d c i)∈orbitVertices d p c
    rw [Z,←iterate_add_apply]
    exact orbit_all_in_vertices hd hc M (n+i)
  intro z hz
  obtain ⟨y,hy,hz⟩ := mem_hull.1 hz
  refine mem_hull.2 ⟨y,?_,hz⟩
  change F^[m+n] y∈orbitVertices d p c
  rw [add_comm,iterate_add_apply]
  exact hs hy

theorem phaseDisks_forward_iterate (n : ℕ) :
    MapsTo (F^[n]) (phaseDisks d p c) (phaseDisks d p c) := by
  induction n with
  | zero=>intro w hw;exact hw
  | succ n ih=>
    intro w hw
    rw [iterate_succ_apply']
    obtain ⟨i,hi⟩ := mem_iUnion.1 (ih hw)
    have hx := Vstep hd hc M hi
    rw [Vmod hc (i.val+1)] at hx
    exact mem_iUnion.2 ⟨⟨(i.val+1)%p,Nat.mod_lt _ hc.periodic.1⟩,hx⟩

theorem disks_mono (m n : ℕ) : D(m)⊆D(m+n) := by
  rw [preDiskUnion_eq hd hc M,preDiskUnion_eq hd hc M]
  intro z hz
  change F^[m+n] z∈phaseDisks d p c
  rw [add_comm,iterate_add_apply]
  exact phaseDisks_forward_iterate hd hc M n hz

theorem disks_level_zero : D(0)=phaseDisks d p c := by rw [preDiskUnion_eq hd hc M];rfl
theorem hull_level_zero : Q(0)=hull K M.φ 0 (orbitVertices d p c) := by
  rw [←actual_rooted_hull_preimage_eq hd hc M];rfl

theorem iterate_disks_mem (m n : ℕ) {w : ℂ} :
    w∈D(m+n)↔F^[n] w∈D(m) := by
  rw [preDiskUnion_eq hd hc M,preDiskUnion_eq hd hc M]
  change F^[m+n] w∈phaseDisks d p c↔F^[m] (F^[n] w)∈phaseDisks d p c
  rw [iterate_add_apply]

theorem iterate_hull_mem (m n : ℕ) {w : ℂ} :
    w∈Q(m+n)↔F^[n] w∈Q(m) := by
  rw [←actual_rooted_hull_preimage_eq hd hc M,←actual_rooted_hull_preimage_eq hd hc M]
  change F^[m+n] w∈hull K M.φ 0 (orbitVertices d p c)↔
    F^[m] (F^[n] w)∈hull K M.φ 0 (orbitVertices d p c)
  rw [iterate_add_apply]

end
end GeneralMultibrot.CenterPrimitiveLevelDynamics

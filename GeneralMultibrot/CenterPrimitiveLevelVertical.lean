/-
SPDX-License-Identifier: Apache-2.0
A cut-avoiding physical vertical path in any actual inverse hull
complement admits an embedded representative relative to all true
inverse disks of that generation. Needed for source Iter.step.
-/
module
public import GeneralMultibrot.CenterPrimitiveLevelExterior
public import GeneralMultibrot.CenterPrimitiveVerticalRelation

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPrimitiveConnector GeneralMultibrot.CenterPrimitivePreimageContacts
open GeneralMultibrot.CenterPrimitiveLevelHull GeneralMultibrot.CenterPrimitiveLevelConnectors
open GeneralMultibrot.CenterPrimitiveLevelDynamics GeneralMultibrot.CenterPrimitiveEdgeDynamics
open GeneralMultibrot.CenterPrimitiveLevelExterior GeneralMultibrot.CenterPrimitivePreimageDisjoint
open GeneralMultibrot.PrimitiveRegulatedCore GeneralMultibrot.PrimitiveFiniteRegulatedHull
open GeneralMultibrot.PrimitiveHullExterior GeneralMultibrot.PrimitiveAccessExhaustion
open GeneralMultibrot.PrimitiveExteriorAccess GeneralMultibrot.PrimitiveExteriorSeparation
open GeneralMultibrot.PhysicalDiskCollar GeneralMultibrot.CenterFatouNull
open scoped Classical

namespace GeneralMultibrot.CenterPrimitiveLevelVertical
noncomputable section
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false

theorem radial_half_injective {T D : Set ℂ} (X : ActualHullExterior T)
    (hDT : D⊆T) {θ : ℝ} (hθD : X.Ψ (0,θ)∈D) :
    Function.Injective (radial_vertical X.strip hDT hθD).toHalf.path := by
  intro t u he
  have hh : radialAccess X.Ψ θ t=radialAccess X.Ψ θ u := he
  by_cases ht : (t:ℝ)=0
  · have hu : (u:ℝ)=0 := by
      by_contra hne
      have hpos : 0<(u:ℝ) := lt_of_le_of_ne u.property.1 (Ne.symm hne)
      have hOut := radial_off_hull X.strip θ u.val ⟨hpos,u.property.2⟩
      rw [←hh,ht] at hOut
      exact hOut (by simpa [radialAccess,radialHeight] using hDT hθD)
    exact Subtype.ext (ht.trans hu.symm)
  by_cases hu : (u:ℝ)=0
  · have hpos : 0<(t:ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht)
    have hOut := radial_off_hull X.strip θ t.val ⟨hpos,t.property.2⟩
    rw [hh,hu] at hOut
    exact (hOut (by simpa [radialAccess,radialHeight] using hDT hθD)).elim
  have htt := radialHeight_pos (show (t:ℝ)∈Ioo 0 1 from ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht),t.property.2⟩)
  have huu := radialHeight_pos (show (u:ℝ)∈Ioo 0 1 from ⟨lt_of_le_of_ne u.property.1 (Ne.symm hu),u.property.2⟩)
  have he' := ((X.fibers θ θ _ _ htt huu).1 hh).1
  change (t:ℝ)/(1-(t:ℝ))=(u:ℝ)/(1-(u:ℝ)) at he'
  have h := (div_eq_div_iff (sub_ne_zero.2 t.property.2.ne') (sub_ne_zero.2 u.property.2.ne')).1 he'
  apply Subtype.ext
  linarith

variable {d p : ℕ} {c : ℂ} (hd : 2≤d) (hc : IsCenter d c p) (M : MarkedCoordinates d p c)
variable (hDisj : ∀ i : ℕ,i<p→∀ j : ℕ,j<p→i≠j→Disjoint (closure (U d c i)) (closure (U d c j)))
local notation "K" => filledJuliaSet d c
local notation "T" => Tr d c M.φ
local notation "F" => criticalIter d c
local notation "D(" m ")" => preDiskUnion d p c m
local notation "Tₘ(" m ")" => F^[m] ⁻¹' T
include hd hc M hDisj

theorem prephase_exists_other (hp : 2≤p) (m : ℕ) (V : Set ℂ) :
    ∃ W∈prePhases d p c m,W≠V := by
  have hBase (j : ℕ) (hj : j<p) : U d c j∈prePhases d p c m := by
    have h : U d c j∈prePhases d p c 0 := ⟨compU hd hc j,⟨j,hj⟩,by simp⟩
    simpa using prephases_mono hd hc M 0 m h
  by_cases h : U d c 0=V
  · refine ⟨U d c 1,hBase 1 (by omega),?_⟩
    rw [←h]
    exact GeneralMultibrot.CenterPhaseJordan.center_actual_phase_distinct hd hc (by omega) (by omega) (by omega)
  · exact ⟨U d c 0,hBase 0 (by omega),h⟩

theorem prephase_frontier_in_hull_frontier (m : ℕ) {V : Set ℂ}
    (hV : V∈prePhases d p c m) : frontier V⊆frontier Tₘ(m) := by
  intro z hz
  have hJ := fatou_frontier_in_julia hd hV.1 hz
  have hD : z∈D(m) := mem_iUnion₂.2 ⟨V,hV,hz.1⟩
  have hT : z∈Tₘ(m) := by rw [actual_preimage_hull_eq hd hc M];exact Or.inl hD
  exact ⟨subset_closure hT,fun hin=>hJ.2 (interior_mono (actual_level_hull_fill hd hc M m) hin)⟩

/-- Every actual off-hull vertical ray in the complement of D_m has
an injective physical representative there, not only in the smaller
D_0 complement. -/
theorem actual_level_radial_embedding (hp : 2≤p) (m : ℕ) (a : HalfRay D(m))
    (hOff : ∀ t : Half,0<(t:ℝ)→a.path t∉Tₘ(m)) :
    ∃ b : HalfRay D(m),a.Homotopic b∧Function.Injective b.path := by
  obtain ⟨V,hV,hStart⟩ := mem_iUnion₂.1 a.start
  obtain ⟨W,hW,hne⟩ := prephase_exists_other hd hc M hDisj hp m V
  have hWB : W≠univ := fun h=>NormedSpace.unbounded_univ ℝ ℂ (h ▸ M.cont.compact.isBounded.subset hW.1.sub)
  obtain ⟨z,hzW⟩ := nonempty_frontier_iff.mpr ⟨hW.1.nonempty,hWB⟩
  have hzT := prephase_frontier_in_hull_frontier hd hc M hDisj m hW hzW
  have hzV : z∉closure V := fun h=>Set.disjoint_left.mp
    (prephase_closures_pairwise hd hc M hDisj m hW hV hne) hzW.1 h
  obtain ⟨X⟩ := actual_level_exterior hd hc M hDisj m
  obtain ⟨θgap,hgap⟩ := X.boundary_onto z hzT
  have hGap : ∃ θ,θ∉boundaryAngles X.Ψ (closure V) := ⟨θgap,fun h=>hzV (hgap ▸ h)⟩
  letI : Finite (prePhases d p c m) := (prePhases_finite hd hc M m).to_subtype
  let C : prePhases d p c m→Set ℂ := fun i=>closure (i:Set ℂ)
  let i₀ : prePhases d p c m := ⟨V,hV⟩
  obtain ⟨e,_,heC,_⟩ := actual_all_fatou_ambient hd hc M hV.1
  obtain ⟨N,⟨A⟩⟩ := exists_physical_lower_collar i₀ C
    (fun j=>M.cont.compact.of_isClosed_subset isClosed_closure (M.cont.cl_sub j.property.1))
    (fun j k hne=>prephase_closures_pairwise hd hc M hDisj m j.property k.property (fun he=>hne (Subtype.ext he)))
    e heC.symm
  have hDE : D(m)=⋃ j,C j := by
    ext w;constructor
    · rintro h
      obtain ⟨V,hV,hw⟩ := mem_iUnion₂.1 h
      exact mem_iUnion.2 ⟨⟨V,hV⟩,hw⟩
    · rintro h
      obtain ⟨j,hj⟩ := mem_iUnion.1 h
      exact mem_iUnion₂.2 ⟨j,j.property,hj⟩
  let B : PhysicalLowerCollar (closure V) D(m) N := hDE.symm ▸ A
  have hVD : closure V⊆D(m) := fun w hw=>mem_iUnion₂.2 ⟨V,hV,hw⟩
  have hDT : D(m)⊆Tₘ(m) := by rw [actual_preimage_hull_eq hd hc M];exact subset_union_left
  have h0 : HalfRay.extendReal a 0∈closure V := by
    rw [show HalfRay.extendReal a 0=a.path halfZero from HalfRay.extendReal_eq a halfZero]
    exact hStart
  have hOut (t : ℝ) (ht : t∈Ioo 0 1) : HalfRay.extendReal a t∉Tₘ(m) := by
    let u : Half := ⟨t,ht.1.le,ht.2⟩
    rw [show HalfRay.extendReal a t=a.path u from HalfRay.extendReal_eq a u]
    exact hOff u ht.1
  obtain ⟨θ,hθ,hHom⟩ := actual_access_to_radial X.strip B isClosed_closure hVD hDT hGap X.onto X.cover
    (HalfRay.extendReal_vertical a) h0 hOut
  rw [HalfRay.extendReal_toHalf] at hHom
  exact ⟨_,hHom,radial_half_injective X hDT (hVD hθ)⟩

end
end GeneralMultibrot.CenterPrimitiveLevelVertical

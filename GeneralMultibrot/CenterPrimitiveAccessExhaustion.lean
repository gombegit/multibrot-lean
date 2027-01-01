/-
SPDX-License-Identifier: Apache-2.0
Actual primitive-center exterior access exhaustion in arbitrary degree:
every cut-avoiding vertical class at any orbit phase is represented
by a true iterate lift (fewer than p steps) of a cut-avoiding access
based on the critical-value leaf. No abstract safe-corner input.
-/
module
public import GeneralMultibrot.CenterPrimitiveLeafAccess
public import GeneralMultibrot.CenterPrimitivePreimageContacts
public import GeneralMultibrot.PrimitiveCornerAvoidance

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPrimitiveConnector GeneralMultibrot.CenterPrimitiveBranch
open GeneralMultibrot.CenterPrimitiveHullExterior GeneralMultibrot.CenterPrimitiveLeafAccess
open GeneralMultibrot.CenterPrimitivePreimageContacts GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.CenterFatouNull GeneralMultibrot.CenterUniformExpansion
open GeneralMultibrot.PrimitiveRegulatedCore GeneralMultibrot.PrimitiveRegulatedTopology
open GeneralMultibrot.PrimitiveHullExterior GeneralMultibrot.PrimitiveExteriorAccess
open GeneralMultibrot.PrimitiveExteriorSeparation GeneralMultibrot.PrimitiveAccessExhaustion
open GeneralMultibrot.PrimitiveCornerAvoidance GeneralMultibrot.PhysicalDiskCollar
open GeneralMultibrot.FiniteLeafRemainder GeneralMultibrot.PolynomialCovering
open scoped Classical

namespace GeneralMultibrot.CenterPrimitiveAccessExhaustion
noncomputable section
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false

variable {d p : ℕ} {c : ℂ} (hd : 2≤d) (hc : IsCenter d c p) (M : MarkedCoordinates d p c)
local notation "K" => filledJuliaSet d c
local notation "T" => Tr d c M.φ
local notation "F" => criticalIter d c
local notation "D" => phaseDisks d p c
local notation "C(" i ")" => closure (U d c i)
local notation "L" => closure (U d c 1)

include hd hc M

theorem phase_union_maps : MapsTo F D D := by
  intro w hw
  obtain ⟨i,hi⟩ := mem_iUnion.1 hw
  have hs := Vstep hd hc M hi
  rw [Vmod hc] at hs
  exact mem_iUnion.2 ⟨⟨(i+1)%p,Nat.mod_lt _ hc.periodic.1⟩,hs⟩

theorem phase_subset_union (e : ℕ) : C(e)⊆D := by
  rw [Vmod hc e]
  exact phaseDiskInUnion hd hc M ⟨e%p,Nat.mod_lt _ hc.periodic.1⟩

theorem phase_union_subset_hull : D⊆T := by
  intro w hw
  obtain ⟨i,hi⟩ := mem_iUnion.1 hw
  exact Or.inl ⟨i,hi⟩

theorem iterate_phase_maps (e m : ℕ) {w : ℂ} (hw : w∈C(e)) : F^[m] w∈C(e+m) := by
  induction m with
  | zero=>simpa
  | succ m ih=>rw [iterate_succ_apply',show e+(m+1)=e+m+1 by omega];exact Vstep hd hc M ih

theorem critical_values_in_phase_interiors (m : ℕ) : criticalValueSet d c m⊆interior K := by
  rintro w ⟨j,hj,rfl⟩
  exact zInt hd hc j

theorem critical_values_in_phase_union (m : ℕ) : criticalValueSet d c m⊆D := by
  rintro w ⟨j,hj,rfl⟩
  exact phase_subset_union hd hc M j (zV hd hc j)

/-- A chart boundary landing on a true closed Fatou phase is
a Julia boundary point, not a point of its Fatou interior. -/
theorem hull_phase_frontier_julia {e : ℕ} {w : ℂ} (hw : w∈C(e)∩frontier T) :
    w∈frontier K := by
  have hW : w∈frontier (U d c e) := ⟨hw.1,fun h=>hw.2.2
    (interior_mono (fun z hz=>Or.inl ⟨e,subset_closure hz⟩) h)⟩
  exact fatou_frontier_in_julia hd (compU hd hc e) hW

/-- Every actual closed orbit phase is a compact full disk with
at least two different actual Julia boundary points. -/
theorem phase_full (e : ℕ) : IsPreconnected C(e)ᶜ := by
  rw [Vmod hc e]
  obtain ⟨f,_,_,h⟩ := center_phase_ambient_disks hd hc (e%p) (Nat.mod_lt _ hc.periodic.1)
  change IsPreconnected (closure (FatouComponentCover.fatouComponent d c (F^[e%p] 0)))ᶜ
  rw [←h]
  exact (physical_closedDisk_full_piece f).2.2

theorem phase_different_frontier (e : ℕ) (x : ℂ) :
    ∃ w∈C(e)∩frontier T,w≠x := by
  let j := e%p
  have hj := Nat.mod_lt e hc.periodic.1
  obtain ⟨G⟩ := actual_center_all_phase_charts hd hc j hj
  have h1 : (1:ℂ)∈sphere 0 1 := by simp
  have hm : (-1:ℂ)∈sphere 0 1 := by simp
  have hne : G.H 1≠G.H (-1) := by
    intro h
    have he := G.bijClosed.injOn (sphere_subset_closedBall h1) (sphere_subset_closedBall hm) h
    norm_num at he
  obtain ⟨u,hu,hux⟩ : ∃ u∈sphere (0:ℂ) 1,G.H u≠x := by
    by_cases h : G.H 1=x
    · exact ⟨-1,hm,fun e=>hne (h.trans e.symm)⟩
    · exact ⟨1,h1,h⟩
  let w := G.H u
  have hw : w∈frontier (U d c j) := by
    change w∈frontier (FatouComponentCover.fatouComponent d c ((criticalIter d c)^[j] 0))
    rw [←chart_frontier G]
    exact mem_image_of_mem _ hu
  have hwJ := fatou_frontier_in_julia hd (compU hd hc j) hw
  have hwC : w∈C(e) := by rw [Vmod hc e];exact hw.1
  have hwT : w∈T := Or.inl ⟨e,hwC⟩
  have hTK : T⊆K := fun w h=>trFill hd hc M h
  exact ⟨w,⟨hwC,subset_closure hwT,fun h=>hwJ.2 (interior_mono hTK h)⟩,hux⟩

variable (hDisj : ∀ i<p,∀ j<p,i≠j→Disjoint (closure (U d c i)) (closure (U d c j)))
include hDisj

/-- Any actual phase has a different phase boundary point on the
true hull, yielding a genuine off-phase angular gap. -/
theorem phase_outside_frontier (hp : 2≤p) (e : ℕ) :
    ∃ w∈frontier T,w∉C(e) := by
  let i := e%p
  have hi : i<p := Nat.mod_lt e hc.periodic.1
  let j : ℕ := if i=0 then 1 else 0
  have hj : j<p := by dsimp [j];split <;> omega
  have hji : j≠i := by dsimp [j];split <;> omega
  obtain ⟨w,hw,_⟩ := phase_different_frontier hd hc M j 0
  refine ⟨w,hw.2,?_⟩
  rw [Vmod hc e]
  exact fun h=>Set.disjoint_left.mp (hDisj i hi j hj hji.symm) h hw.1

/-- Actual lower collar for arbitrary orbit phase index. -/
theorem phase_collar (e : ℕ) : ∃ N : Set ℂ,Nonempty (PhysicalLowerCollar C(e) D N) := by
  let i : Fin p := ⟨e%p,Nat.mod_lt _ hc.periodic.1⟩
  let C' : Fin p→Set ℂ := fun j=>closure (U d c j)
  obtain ⟨f,_,_,hC⟩ := center_phase_ambient_disks hd hc i i.isLt
  have hC' : C' i=f '' closedBall 0 1 := hC.symm
  obtain ⟨N,hN⟩ := exists_physical_lower_collar i C'
    (fun j=>Vcompact hd hc M j)
    (fun j k hne=>hDisj j j.isLt k k.isLt (fun h=>hne (Fin.ext h))) f hC'
  refine ⟨N,?_⟩
  rw [Vmod hc e]
  exact hN

/-- For every genuine cut-avoiding vertical arc, its actual exterior
angular access has a safe representative and hence is homotopic to
the real lift of an actual critical-value-leaf ray by fewer than p
iterates. All geometric inputs are now resolved for the true center. -/
theorem actual_primitive_cut_avoiding_exhaustion (hp : 2≤p)
    {γ : ℝ→ℂ} (g : VerticalArc D γ)
    (ha : ∀ t∈Ioo (0:ℝ) 1,γ t∉T) :
    ∃ m<p,∃ base lifted : HalfRay D,
      base.path halfZero∈L ∧
      (∀ t : Half,0<(t:ℝ)→base.path t∉T) ∧
      (∀ t : Half,F^[m] (lifted.path t)=base.path t) ∧
      g.toHalf.Homotopic lifted := by
  obtain ⟨i,hi⟩ : ∃ i : Fin p,γ 0∈C(i) := mem_iUnion.1 g.start
  let e : ℕ := i
  let m : ℕ := if e≤1 then 1-e else p+1-e
  have hm : m<p := by dsimp [m,e];split <;> omega
  have hem : (e+m)%p=1 := by
    dsimp [m]
    split
    · rw [show e+(1-e)=1 by omega]
      exact Nat.mod_eq_of_lt (by omega)
    · rw [show e+(p+1-e)=p+1 by omega]
      simp [Nat.mod_eq_of_lt (by omega : 1<p)]
  obtain ⟨X⟩ := actual_primitive_center_exterior hd hc M hDisj
  obtain ⟨N,⟨A⟩⟩ := phase_collar hd hc M hDisj e
  have hCD := phase_subset_union hd hc M e
  have hDT := phase_union_subset_hull hd hc M
  have hCT : C(e)⊆T := hCD.trans hDT
  obtain ⟨z,hz,hzC⟩ := phase_outside_frontier hd hc M hDisj hp e
  obtain ⟨θgap,hθgap⟩ := X.boundary_onto z hz
  have hGap : ∃ θ,θ∉boundaryAngles X.Ψ C(e) := ⟨θgap,fun h=>hzC (hθgap ▸ h)⟩
  obtain ⟨x,y,θ₀,hθ₀,l⟩ := X.strip.lift_actual_access_to_component g hi hCT ha hGap X.onto X.cover
  let Bad := closure (F^[m] ⁻¹' T\C(e))∩C(e)
  have hBad := actual_iterate_hull_contacts_finite hd hc M m e
  have hDifferent : ∀ x∈C(e)∩frontier T,∃ θ∈boundaryAngles X.Ψ C(e),X.Ψ (0,θ)≠x := by
    intro q hq
    obtain ⟨w,hw,hne⟩ := phase_different_frontier hd hc M e q
    obtain ⟨θ,hθ⟩ := X.boundary_onto w hw.2
    refine ⟨θ,?_,by rwa [hθ]⟩
    change X.Ψ (0,θ)∈C(e)
    rw [hθ]
    exact hw.1
  obtain ⟨θ,hAlign,hSafe⟩ := corner_avoids_finite X.strip
    (rayModel_of_actual_cover X.strip (trCompact hd hc M).isClosed X.cover X.fibers)
    (Vcompact hd hc M e) (compU hd hc e).conn.closure (phase_full hd hc M e) hCT
    (actual_primitive_local_branch hd hc M hDisj hp e) hDifferent hGap l.landing Bad hBad
  have hθC : X.Ψ (0,θ)∈C(e) := hAlign right_mem_uIcc
  have hSafe' : X.Ψ (0,θ)∉closure (F^[m] ⁻¹' T\C(e)) := fun h=>hSafe ⟨h,hθC⟩
  have hLeaf := iterate_phase_maps hd hc M e m hθC
  rw [Vmod hc (e+m),hem] at hLeaf
  have hθJ := hull_phase_frontier_julia hd hc M ⟨hθC,exterior_boundary_on_frontier X.strip θ⟩
  have hLeafJ : F^[m] (X.Ψ (0,θ))∈frontier K := by
    change X.Ψ (0,θ)∈F^[m] ⁻¹' frontier K
    rwa [iterate_preimage_frontier hd c]
  have hLeafU : F^[m] (X.Ψ (0,θ))∈(criticalValueSet d c m)ᶜ := fun h=>hLeafJ.2 (critical_values_in_phase_interiors hd hc M m h)
  have hCont : Continuous F := by unfold criticalIter;fun_prop
  have hMapT : MapsTo F T T := fun w hw=>trImage hd hc M hw
  have hBadU : ((criticalValueSet d c m)ᶜ)ᶜ⊆D := by rw [compl_compl];exact critical_values_in_phase_union hd hc M m
  obtain ⟨base,lifted,hBase,hBaseOff,hLift,hHom⟩ := backward_access_from_safe_angle X.strip A isClosed_closure
    hCD (phase_subset_union hd hc M 1) hDT hGap X.onto X.cover X.fibers
    (hCont.iterate m) ((phase_union_maps hd hc M).iterate m) (hMapT.iterate m)
    (iterate_isCoveringMapOn hd c m).isCoveringMap_restrictPreimage hBadU g l hAlign hSafe' hLeaf hLeafU
  exact ⟨m,hm,base,lifted,hBase,hBaseOff,hLift,hHom⟩

end
end GeneralMultibrot.CenterPrimitiveAccessExhaustion

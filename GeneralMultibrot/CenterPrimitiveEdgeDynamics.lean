/-
SPDX-License-Identifier: Apache-2.0
Actual maps of primitive connecting arcs, adapted from Kaarel Kurik's
KahnTreeBase.lean and KahnTreeA1.lean (Apache-2.0 pinned version).
-/
module
public import GeneralMultibrot.CenterPrimitiveLevelDynamics

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPrimitiveConnector GeneralMultibrot.CenterPrimitivePreimageContacts
open GeneralMultibrot.CenterPrimitiveLevelHull GeneralMultibrot.CenterPrimitiveLevelConnectors
open GeneralMultibrot.CenterPrimitiveLevelDynamics GeneralMultibrot.CenterRegulatedCollision
open GeneralMultibrot.CenterRegulatedMaps
open GeneralMultibrot.PrimitiveRegulatedCore GeneralMultibrot.PrimitiveRegulatedTopology
open GeneralMultibrot.PrimitivePathArcs GeneralMultibrot.PrimitiveFiniteRegulatedHull
open scoped Classical

namespace GeneralMultibrot.CenterPrimitiveEdgeDynamics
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

theorem phase_image_iterate (i n : ℕ) :
    F^[n] '' U d c i=U d c (i+n) := by
  induction n with
  | zero=>simp
  | succ n ih=>rw [iterate_succ',image_comp,ih,Vimage hd hc];rfl

theorem prephases_mono (m n : ℕ) : prePhases d p c m⊆prePhases d p c (m+n) := by
  rintro V ⟨hV,i,hi⟩
  refine ⟨hV,⟨(i.val+n)%p,Nat.mod_lt _ hc.periodic.1⟩,?_⟩
  rw [add_comm,iterate_add,image_comp,hi,phase_image_iterate hd hc M,Vmod hc]

theorem zero_disk (l : ℕ) : (0:ℂ)∈D(l) := by
  have h : (0:ℂ)∈phaseDisks d p c := mem_iUnion.2 ⟨⟨0,hc.periodic.1⟩,zV hd hc 0⟩
  rw [←disks_level_zero hd hc M] at h
  simpa using disks_mono hd hc M 0 l h

theorem fill_iter {x : ℂ} (hx : x∈K) (n : ℕ) : F^[n] x∈K := by
  change x∈F^[n] ⁻¹' K
  rwa [filled_preimage_iterate hd hc M]

/-- A regulated arc with no critical point except possibly at a
single endpoint maps bijectively onto the actual image-end arc. -/
theorem map_segment_no_critical_inside {x y : ℂ} (hx : x∈K) (hy : y∈K)
    (h : 0∈⟦x,y⟧→x=0∨y=0) :
    InjOn F ⟦x,y⟧ ∧ F '' ⟦x,y⟧=⟦F x,F y⟧ := by
  obtain ⟨hA,hReg⟩ := M.cont.seg_spec arcFact hx hy
  have hI : InjOn F ⟦x,y⟧ := by
    intro a ha b hb he
    by_contra hne
    have h0 := regulated_fiber_collision hd M (zeroFill hd hc) (hReg.1 ha) hne he
    have h₀ := M.cont.seg_sub jordanFact arcFact hx hy ha hb h0
    have hPow : a^d=b^d := add_right_cancel he
    have hab0 : a=0∨b=0 := by
      rcases h h₀ with rfl|rfl
      · exact (M.cont.seg_end jordanFact arcFact (zeroFill hd hc) hy ha hb h0).imp Eq.symm Eq.symm
      · have ha' : a∈⟦0,x⟧ := by rwa [sym M hx (zeroFill hd hc)] at ha
        have hb' : b∈⟦0,x⟧ := by rwa [sym M hx (zeroFill hd hc)] at hb
        exact (M.cont.seg_end jordanFact arcFact (zeroFill hd hc) hx ha' hb' h0).imp Eq.symm Eq.symm
    rcases hab0 with rfl|rfl
    · exact hne (eq_zero_of_pow_eq_zero (by simpa [zero_pow (by omega : d≠0)] using hPow.symm)).symm
    · exact hne (eq_zero_of_pow_eq_zero (by simpa [zero_pow (by omega : d≠0)] using hPow))
  have him := hA.image (show ContinuousOn F _ from (by unfold criticalIter;fun_prop : Continuous _).continuousOn) hI
  exact ⟨hI,(M.cont.seg_eq jordanFact arcFact him (marked_reg_forward hd M hReg)).symm⟩

/-- Actual iterates map the entire connecting arc injectively all
the way down, with exact image, when its open interior avoids D_l. -/
theorem map_segment_iterate {l : ℕ} {x y : ℂ} (hx : x∈K) (hy : y∈K)
    (h : ∀ w∈⟦x,y⟧,w≠x→w≠y→w∉D(l)) {n : ℕ} (hn : n≤l+1) :
    InjOn (F^[n]) ⟦x,y⟧ ∧ F^[n] '' ⟦x,y⟧=⟦F^[n] x,F^[n] y⟧ := by
  induction n with
  | zero=>simp [injOn_id]
  | succ n ih=>
    obtain ⟨h1,h2⟩ := ih (by omega)
    obtain ⟨h3,h4⟩ := map_segment_no_critical_inside hd hc M (fill_iter hd hc M hx n) (fill_iter hd hc M hy n) (by
      intro h0
      rw [←h2] at h0
      obtain ⟨w,hw,hw0⟩ := h0
      by_cases hne : w=x
      · exact Or.inl (hne ▸ hw0)
      by_cases hne' : w=y
      · exact Or.inr (hne' ▸ hw0)
      exfalso
      apply h w hw hne hne'
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show n≤l by omega)
      apply disks_mono hd hc M n m
      have h' : (0:ℂ)∈D(0) := zero_disk hd hc M 0
      rw [←hw0] at h'
      have := (iterate_disks_mem hd hc M 0 n).2 h'
      simpa using this)
    rw [iterate_succ']
    exact ⟨(h3.mono h2.subset).comp h1 (mapsTo_image _ _),
      by rw [image_comp,h2,h4,Function.comp_apply,Function.comp_apply]⟩

theorem actual_ed_image {l : ℕ} {x y : ℂ} (h : Ed(l) x y) :
    Ed(0) (F^[l] x) (F^[l] y) := by
  have hx := (actual_preVertices_data hd hc M l).sub h.xQ
  have hy := (actual_preVertices_data hd hc M l).sub h.yQ
  obtain ⟨h1,h2⟩ := map_segment_iterate hd hc M hx hy h.int (n:=l) (by omega)
  refine ⟨?_,?_,?_,?_,fun e=>h.ne (h1 (left M hx hy) (right M hx hy) e),?_⟩
  · exact (iterate_hull_mem hd hc M 0 l).1 (by simpa using h.xQ)
  · exact (iterate_hull_mem hd hc M 0 l).1 (by simpa using h.yQ)
  · exact (iterate_disks_mem hd hc M 0 l).1 (by simpa using h.xE)
  · exact (iterate_disks_mem hd hc M 0 l).1 (by simpa using h.yE)
  · rw [←h2]
    rintro w ⟨v,hv,rfl⟩ hwx hwy hwE
    exact h.int v hv (fun e=>hwx (congrArg (F^[l]) e)) (fun e=>hwy (congrArg (F^[l]) e))
      (by simpa using (iterate_disks_mem hd hc M 0 l).2 hwE)

variable (hDisj : ∀ i : ℕ,i<p→∀ j : ℕ,j<p→i≠j→Disjoint (closure (U d c i)) (closure (U d c j)))
include hDisj

theorem disk_component_mono (m n : ℕ) {w : ℂ} (hw : w∈D(m)) :
    connectedComponentIn D(m+n) w=connectedComponentIn D(m) w := by
  obtain ⟨V,hV,hWV⟩ := mem_iUnion₂.1 hw
  rw [preDisk_component hd hc M hDisj m hV hWV,
    preDisk_component hd hc M hDisj (m+n) (prephases_mono hd hc M m n hV) hWV]

theorem period_preserves_base_disk {x : ℂ} (hx : x∈D(0)) :
    F^[p] x∈connectedComponentIn D(0) x := by
  obtain ⟨V,⟨hV,i,hi⟩,hxV⟩ := mem_iUnion₂.1 hx
  simp only [iterate_zero,image_id] at hi
  subst V
  rw [preDisk_component hd hc M hDisj 0 ⟨hV,i,by simp⟩ hxV]
  have hF : Continuous F := by unfold criticalIter;fun_prop
  have h := image_closure_subset_closure_image (hF.iterate p) (mem_image_of_mem (F^[p]) hxV)
  rw [phase_image_iterate hd hc M,Vmod hc (i.val+p),Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt] at h
  exact h

end
end GeneralMultibrot.CenterPrimitiveEdgeDynamics

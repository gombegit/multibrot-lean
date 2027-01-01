/-
SPDX-License-Identifier: Apache-2.0
Finite actual angular boundary for the true primitive center regulated
hull, all degrees. Uses actual no-dangling geometry from rooted
segments plus exact finite physical contacts (not a hypothetical graph).
The no-gap and finite-angle arguments follow PrimitiveAngularBoundary,
adapted to actual center data.
-/
module
public import GeneralMultibrot.CenterPrimitiveVerticalRelation
public import GeneralMultibrot.PrimitiveAngularBoundary
public import GeneralMultibrot.CenterPrimitivePreimageContacts

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPrimitiveConnector GeneralMultibrot.CenterPrimitiveAccessExhaustion
open GeneralMultibrot.CenterPrimitiveBranch GeneralMultibrot.CenterPrimitivePreimageContacts
open GeneralMultibrot.PrimitiveRegulatedCore GeneralMultibrot.PrimitiveFiniteRegulatedHull
open GeneralMultibrot.PrimitiveRegulatedTopology GeneralMultibrot.PrimitivePathArcs
open GeneralMultibrot.PrimitiveHullExterior GeneralMultibrot.PrimitiveExteriorAccess
open GeneralMultibrot.PrimitiveExteriorSeparation GeneralMultibrot.PrimitiveAngularBoundary
open GeneralMultibrot.PrimitiveMarkedContacts
open scoped Classical

namespace GeneralMultibrot.CenterPrimitiveAngularBoundary
noncomputable section
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false

variable {d p : ℕ} {c : ℂ} (hd : 2≤d) (hc : IsCenter d c p) (M : MarkedCoordinates d p c)
local notation "K" => filledJuliaSet d c
local notation "T" => Tr d c M.φ
local notation "D" => phaseDisks d p c
local notation "C(" i ")" => closure (U d c i)
local notation "⟦" x ", " y "⟧" => seg K M.φ x y

variable (hDisj : ∀ i<p,∀ j<p,i≠j→Disjoint (closure (U d c i)) (closure (U d c j)))
include hd hc M hDisj

/-- If a genuine hull point is outside all orbit-phase disks, at
least one direction along a rooted regulated segment containing it
leads to an orbit phase without passing through any one specified
closed phase. -/
theorem actual_hull_no_dead_end (i : Fin p) {x : ℂ} (hx : x∈T\D) :
    ∃ y∈(frontier T∩D)\C(i),∃ S : Set ℂ,IsPreconnected S ∧ S⊆T\C(i) ∧ x∈S ∧ y∈S := by
  have hxC : x∉C(i) := fun h=>hx.2 (phase_subset_union hd hc M i h)
  have kx := trFill hd hc M hx.1
  have h0K := zeroFill hd hc
  have hEndpoint : ∃ j : ℕ,∀ w∈⟦x,Z d c j⟧,w∉C(i) := by
    rcases hx.1 with ⟨j,hj⟩|⟨j,hj⟩
    · exact False.elim (hx.2 (phase_subset_union hd hc M j hj))
    · have kj := zFill hd hc j
      by_cases hLeft : ∀ w∈⟦x,0⟧,w∉C(i)
      · exact ⟨0,hLeft⟩
      · push_neg at hLeft
        obtain ⟨a,ha,haC⟩ := hLeft
        refine ⟨j,fun b hb hbC=>?_⟩
        have ka := segK M kx h0K ha
        have kb := segK M kx kj hb
        have hs₀ := M.cont.seg_split jordanFact arcFact h0K kj hj
        have haSub : ⟦a,x⟧⊆⟦0,x⟧ := by
          apply M.cont.seg_sub jordanFact arcFact h0K kx
          · rwa [sym M h0K kx]
          · exact right M h0K kx
        have hbSub : ⟦x,b⟧⊆⟦x,Z d c j⟧ :=
          M.cont.seg_sub jordanFact arcFact kx kj (left M kx kj) hb
        have hInt : ⟦a,x⟧∩⟦x,b⟧={x} := by
          apply Subset.antisymm
          · intro w hw
            have h : w∈⟦0,x⟧∩⟦x,Z d c j⟧ := ⟨haSub hw.1,hbSub hw.2⟩
            rwa [hs₀.2] at h
          · intro w hw
            have he : w=x := hw
            subst w
            exact ⟨right M ka kx,left M kx kb⟩
        have hJoin := (actual_orbit_fin hd hc M).join ka kx kb hInt
        have hxAB : x∈⟦a,b⟧ := hJoin.symm ▸ Or.inl (right M ka kx)
        exact hxC (segV M (compU hd hc i) haC hbC hxAB)
  obtain ⟨j,hj⟩ := hEndpoint
  have kj := zFill hd hc j
  have hzOut : Z d c j∉C(i) := hj _ (right M kx kj)
  have hji : j%p≠i := by
    intro he
    exact hzOut (by
      have h := zV hd hc j
      rw [Vmod hc j,he] at h
      exact h)
  have hDiskDisj : Disjoint C(i) C(j) := by
    rw [Vmod hc j]
    exact hDisj i i.isLt _ (Nat.mod_lt _ hc.periodic.1) hji.symm
  obtain ⟨y,hy,_⟩ := phase_different_frontier hd hc M j x
  let S := ⟦x,Z d c j⟧∪C(j)
  have hSeg := (M.cont.seg_spec arcFact kx kj).1
  have hSp : IsPreconnected S := hSeg.isPreconnected.union (Z d c j) hSeg.right_mem
    (zV hd hc j) (compU hd hc j).conn.closure
  refine ⟨y,⟨⟨hy.2,phase_subset_union hd hc M j hy.1⟩,fun h=>Set.disjoint_left.mp hDiskDisj h hy.1⟩,S,hSp,?_,Or.inl hSeg.left_mem,Or.inr hy.1⟩
  rintro w (h|h)
  · exact ⟨trSeg hd hc M hx.1 (Or.inl ⟨j,zV hd hc j⟩) h,hj _ h⟩
  · exact ⟨Or.inl ⟨j,h⟩,fun h'=>Set.disjoint_left.mp hDiskDisj h' h⟩

/-- No genuine angular gap between actual phase-union landings may
have both endpoints on the same physical primitive orbit phase. -/
theorem actual_no_gap (X : ActualHullExterior T) (i : Fin p) {A B : ℝ}
    (hA : A∈boundaryAngles X.Ψ C(i)) (hB : B∈boundaryAngles X.Ψ C(i))
    (hAB : A<B) (hGap : ∀ θ∈Ioo A B,θ∉boundaryAngles X.Ψ D) : False := by
  let α := (A+B)/2
  have hα : α∈Ioo A B := by constructor <;> dsimp [α] <;> linarith
  have hx : X.Ψ (0,α)∈T\D := ⟨X.strip.boundary α,hGap α hα⟩
  obtain ⟨y,hy,S,hSp,hSub,hxS,hyS⟩ := actual_hull_no_dead_end hd hc M hDisj i hx
  obtain ⟨θ,hθ⟩ := X.boundary_onto y hy.1.1
  obtain ⟨n,hn₁,hn₂⟩ := ExteriorStrip.shifted_fundamental A θ
  let β := θ-(n:ℝ)
  have hβ : β∈Ico A (A+1) := ⟨by dsimp [β];linarith,by dsimp [β];push_cast at hn₂;linarith⟩
  have hβy : X.Ψ (0,β)=y := by
    have hh := X.strip.period 0 β n
    have hEq : β+(n:ℝ)=θ := sub_add_cancel _ _
    rw [hEq,hθ] at hh
    exact hh.symm
  have hβD : β∈boundaryAngles X.Ψ D := by
    change X.Ψ (0,β)∈D
    rw [hβy]
    exact hy.1.2
  have hβO : β∉boundaryAngles X.Ψ C(i) := by
    change X.Ψ (0,β)∉C(i)
    rw [hβy]
    exact hy.2
  have hAβ : A<β := lt_of_le_of_ne hβ.1 (fun he=>hβO (he ▸ hA))
  have hBβ : B<β := by
    by_contra! hn
    rcases hn.eq_or_lt with he|he
    · exact hβO (he.symm ▸ hB)
    · exact hGap β ⟨hAβ,he⟩ hβD
  let E := rayModel_of_actual_cover X.strip (trCompact hd hc M).isClosed X.cover X.fibers
  exact no_alternation_link E (Vcompact hd hc M i) (compU hd hc i).conn.closure
    (phase_full hd hc M i) ((phase_subset_union hd hc M i).trans (phase_union_subset_hull hd hc M))
    hSp hSub hA hB hxS (hβy.symm ▸ hyS) hα.1 hα.2 hBβ hβ.2

/-- Finite genuine angular frontier of the union of all actual
primitive phase disks, modulo one turn. -/
theorem actual_finite_boundary_angles (X : ActualHullExterior T) :
    (frontier (boundaryAngles X.Ψ D)∩Icc (0:ℝ) 1).Finite := by
  let A := boundaryAngles X.Ψ D
  have hDc : IsClosed D := phaseDisksClosed hd hc M
  have hAc : IsClosed A := X.strip.boundaryAngles_closed hDc
  let E := ⋃ i : Fin p,C(i)∩closure (T\C(i))
  have hE : E.Finite := finite_iUnion fun i=>by
    have h := actual_iterate_hull_contacts_finite hd hc M 0 i
    rw [inter_comm]
    simpa using h
  have bdE : ∀ θ∈A,θ∈closure Aᶜ→X.Ψ (0,θ)∈E := by
    intro θ h h'
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show X.Ψ (0,θ)∈D from h)
    refine mem_iUnion.mpr ⟨i,hi,?_⟩
    exact map_mem_closure (f:=fun x=>X.Ψ (0,x)) X.strip.boundary_continuous h'
      (fun θ' h₂=>⟨X.strip.boundary θ',fun hc=>h₂
        (show X.Ψ (0,θ')∈D from mem_iUnion.mpr ⟨i,hc⟩)⟩)
  obtain ⟨ε,hε,hSep⟩ : ∃ ε>0,∀ x∈E,∀ y∈E,dist x y<ε→x=y := by
    by_cases h : E.Nontrivial
    · exact ⟨_,hE.infsep_pos_iff_nontrivial.mpr h,fun x hx y hy hd=>by
        by_contra hn
        exact not_lt_of_ge (Set.infsep_le_dist_of_mem hx hy hn) hd⟩
    · exact ⟨1,one_pos,fun x hx y hy _=>not_nontrivial_iff.mp h hx hy⟩
  obtain ⟨δ,hδ,hδ'⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (X.strip.boundary_continuous.continuousOn
      (s:=Icc (0:ℝ) 1))) ε hε
  have key : ∀ α₁∈A∩Icc (0:ℝ) 1,∀ α₂∈frontier A,∀ α₃∈A∩Icc (0:ℝ) 1,
      α₁<α₂→α₂<α₃→α₃-α₁<δ→False := by
    rintro α₁ ⟨a1,a2⟩ α₂ hα α₃ ⟨a3,a4⟩ h1 h2 h3
    rw [frontier_eq_closure_inter_closure] at hα
    obtain ⟨θ,⟨t1,t2⟩,t3⟩ := mem_closure_iff.mp hα.2 _ isOpen_Ioo ⟨h1,h2⟩
    obtain ⟨β,⟨b1,b2⟩,b3⟩ := (isCompact_Icc.inter_left hAc : IsCompact (A∩Icc α₁ θ)).exists_isGreatest
      ⟨α₁,a1,le_rfl,t1.le⟩
    obtain ⟨β',⟨c1,c2⟩,c3⟩ := (isCompact_Icc.inter_left hAc : IsCompact (A∩Icc θ α₃)).exists_isLeast
      ⟨α₃,a3,t2.le,le_rfl⟩
    have b4 : β<θ := lt_of_le_of_ne b2.2 fun h=>t3 (h ▸ b1)
    have c4 : θ<β' := lt_of_le_of_ne c2.1 fun h=>t3 (h ▸ c1)
    have b5 : Ioo β θ⊆Aᶜ := fun x hx h=>absurd (b3 ⟨h,b2.1.trans hx.1.le,hx.2.le⟩) (not_le.mpr hx.1)
    have c5 : Ioo θ β'⊆Aᶜ := fun x hx h=>absurd (c3 ⟨h,hx.1.le,hx.2.le.trans c2.2⟩) (not_le.mpr hx.2)
    have b6 := bdE β b1 (closure_mono b5 (by rw [closure_Ioo b4.ne];exact ⟨le_rfl,b4.le⟩))
    have c6 := bdE β' c1 (closure_mono c5 (by rw [closure_Ioo c4.ne];exact ⟨c4.le,le_rfl⟩))
    have hEq := hSep _ b6 _ c6 (hδ' β ⟨a2.1.trans b2.1,by linarith [a4.2,c2.2]⟩
      β' ⟨by linarith [a2.1,b2.1],c2.2.trans a4.2⟩
      (by rw [Real.dist_eq,abs_lt];constructor <;> linarith [b2.1,c2.2]))
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show X.Ψ (0,β)∈D from b1)
    have hi' : β'∈boundaryAngles X.Ψ (C(i)) := by
      change X.Ψ (0,β')∈C(i)
      rwa [←hEq]
    refine actual_no_gap hd hc M hDisj X i hi hi' (b4.trans c4) (fun x hx h=>?_ )
    rcases lt_trichotomy x θ with h4|h4|h4
    · exact b5 ⟨hx.1,h4⟩ h
    · exact t3 (h4 ▸ h)
    · exact c5 ⟨h4,hx.2⟩ h
  obtain ⟨s,_,hs,hCover⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).finite_cover_balls (half_pos hδ)
  refine (hs.biUnion (t:=fun x=>(frontier A∩Icc (0:ℝ) 1)∩ball x (δ/2))
    (fun x _=>?_)).subset (fun θ hθ=>?_ )
  · by_contra hinf
    obtain ⟨u,hu,hu3⟩ := Set.Infinite.exists_subset_card_eq hinf 3
    let e := u.orderEmbOfFin hu3
    have he : ∀ i,e i∈(frontier A∩Icc (0:ℝ) 1)∩ball x (δ/2) :=
      fun i=>hu (u.orderEmbOfFin_mem hu3 i)
    have hc : ∀ i,e i∈A∩Icc (0:ℝ) 1 :=
      fun i=>⟨hAc.frontier_subset (he i).1.1,(he i).1.2⟩
    refine key (e 0) (hc 0) (e 1) (he 1).1.1 (e 2) (hc 2)
      (e.lt_iff_lt.mpr (by decide)) (e.lt_iff_lt.mpr (by decide)) ?_
    have h0 := (he 0).2
    have h2 := (he 2).2
    rw [mem_ball,Real.dist_eq,abs_lt] at h0 h2
    linarith [h0.1,h2.2]
  · obtain ⟨x,hx,hx'⟩ := mem_iUnion₂.mp (hCover hθ.2)
    exact mem_iUnion₂.mpr ⟨x,hx,hθ,hx'⟩


end
end GeneralMultibrot.CenterPrimitiveAngularBoundary

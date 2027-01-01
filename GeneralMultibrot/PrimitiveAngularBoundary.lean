/-
SPDX-License-Identifier: Apache-2.0
Actual finite boundary-angle proof for a marked primitive physical
hull. Degree-independent adaptation of KahnTreeB.lean no_gap/bd_fin
from pinned Kaarel Kurik mandelbrot-mlc (Apache-2.0).
The no-dead-end physical span is explicit and no angular finiteness
or prescribed angular partition is assumed.
-/
module
public import GeneralMultibrot.PrimitiveIncidenceOrder
public import Mathlib.Topology.MetricSpace.Infsep

@[expose] public section

open Set Filter Topology Metric Function
open GeneralMultibrot.PrimitivePhysicalAccess GeneralMultibrot.PrimitiveExteriorAccess
open GeneralMultibrot.PrimitiveExteriorSeparation GeneralMultibrot.PrimitiveHullExterior
open GeneralMultibrot.PrimitiveMarkedContacts GeneralMultibrot.PlanarTopologyFacts

namespace GeneralMultibrot.PrimitiveAngularBoundary

noncomputable section

/-- Actual angular alternation obstruction for a connected physical
link in the hull outside one full disk. This is the local-link form
of the earlier leaf separator; the entire remainder need not be connected. -/
theorem no_alternation_link {T C S₀ : Set ℂ} {r : ℝ→ℝ→ℂ}
    (E : RayModel r T) (hC : IsCompact C) (hCp : IsPreconnected C)
    (hCf : IsPreconnected Cᶜ) (hCT : C⊆T)
    (hLink : IsPreconnected S₀) (hLinkSub : S₀⊆T\C)
    {A B α β : ℝ} (hA : r A 0∈C) (hB : r B 0∈C)
    (hαL : r α 0∈S₀) (hβL : r β 0∈S₀)
    (hAα : A<α) (hαB : α<B) (hBβ : B<β) (hβA : β<A+1) : False := by
  have hα : r α 0∉C := (hLinkSub hαL).2
  have hβ : r β 0∉C := (hLinkSub hβL).2
  let S := S₀∪fullRay r α∪fullRay r β
  have hRα : r α 0∈fullRay r α := ⟨0,le_rfl,rfl⟩
  have hRβ : r β 0∈fullRay r β := ⟨0,le_rfl,rfl⟩
  have hS : IsPreconnected S :=
    (hLink.union (r α 0) hαL hRα (E.ray_connected α)).union (r β 0)
      (Or.inl hβL) hRβ (E.ray_connected β)
  have hαA : Disjoint (fullRay r α) (fullRay r A) :=
    E.fullRay_disjoint_on_off hα hA (fun n h=>no_integer_turn hAα (by linarith) (-n) (by push_cast;linarith))
  have hαB' : Disjoint (fullRay r α) (fullRay r B) :=
    E.fullRay_disjoint_on_off hα hB (fun n h=>no_integer_turn hαB (by linarith) n h)
  have hβA' : Disjoint (fullRay r β) (fullRay r A) :=
    E.fullRay_disjoint_on_off hβ hA (fun n h=>no_integer_turn (hAα.trans (hαB.trans hBβ))
      hβA (-n) (by push_cast;linarith))
  have hβB : Disjoint (fullRay r β) (fullRay r B) :=
    E.fullRay_disjoint_on_off hβ hB (fun n h=>no_integer_turn hBβ (by linarith) (-n) (by push_cast;linarith))
  have hdisj : S⊆(C∪(fullRay r A∪fullRay r B))ᶜ := by
    rintro w ((hw|hw)|hw) (hc|(ha|hb))
    · exact (hLinkSub hw).2 hc
    · obtain ⟨t,ht,he⟩ := ha
      rcases ht.eq_or_lt with hz|hp
      · exact (hLinkSub hw).2 (he ▸ (hz ▸ hA))
      · exact E.out A t hp (he.symm ▸ (hLinkSub hw).1)
    · obtain ⟨t,ht,he⟩ := hb
      rcases ht.eq_or_lt with hz|hp
      · exact (hLinkSub hw).2 (he ▸ (hz ▸ hB))
      · exact E.out B t hp (he.symm ▸ (hLinkSub hw).1)
    · exact E.fullRay_offC hCT hα hw hc
    · exact disjoint_left.mp hαA hw ha
    · exact disjoint_left.mp hαB' hw hb
    · exact E.fullRay_offC hCT hβ hw hc
    · exact disjoint_left.mp hβA' hw ha
    · exact disjoint_left.mp hβB hw hb
  exact E.separate_angular_sides janiszewski_second janiszewski_first simple_arc_full
    hC hCp hCf hCT hA hB (hAα.trans hαB) (hBβ.trans hβA)
    ⟨hAα,hαB⟩ ⟨hBβ,hβA⟩ one_pos one_pos hS
    (Or.inl (Or.inr ⟨1,zero_le_one,rfl⟩)) (Or.inr ⟨1,zero_le_one,rfl⟩) hdisj

/-- The actual regulated-hull spanning property needed for the
no-gap theorem. Every physical point off the disks is linked in
the hull outside any chosen disk to the boundary of a different disk.
This is the no-dangling-branch geometry, not an angular conclusion. -/
def NoDeadEnd {ι κ : Type*} [Finite ι] [Finite κ] (H : FinitePhysicalHull ι κ) : Prop :=
  ∀ i : ι,∀ x∈H.hull\H.diskUnion,∃ y∈(frontier H.hull∩H.diskUnion)\H.C i,
    ∃ S : Set ℂ,IsPreconnected S ∧ S⊆H.hull\H.C i ∧ x∈S ∧ y∈S

/-- No genuine open gap between external disk landings can have
both endpoints on the same physical disk. The proof uses the actual
exterior chart and a physical link from the gap's midpoint to another
disk outside the chosen one. -/
theorem no_gap {ι κ : Type*} [Finite ι] [Finite κ]
    (H : FinitePhysicalHull ι κ) (X : ActualHullExterior H.hull)
    (hSpan : NoDeadEnd H) (i : ι) {A B : ℝ}
    (hA : A∈boundaryAngles X.Ψ (H.C i)) (hB : B∈boundaryAngles X.Ψ (H.C i))
    (hAB : A<B) (hGap : ∀ θ∈Ioo A B,θ∉boundaryAngles X.Ψ H.diskUnion) : False := by
  let α := (A+B)/2
  have hα : α∈Ioo A B := by constructor <;> dsimp [α] <;> linarith
  have hx : X.Ψ (0,α)∈H.hull\H.diskUnion := ⟨X.strip.boundary α,hGap α hα⟩
  obtain ⟨y,hy,S,hSp,hSub,hxS,hyS⟩ := hSpan i (X.Ψ (0,α)) hx
  obtain ⟨θ,hθ⟩ := X.boundary_onto y hy.1.1
  obtain ⟨n,hn₁,hn₂⟩ := ExteriorStrip.shifted_fundamental A θ
  let β := θ-(n:ℝ)
  have hβ : β∈Ico A (A+1) := ⟨by dsimp [β];linarith,by dsimp [β];push_cast at hn₂;linarith⟩
  have hβy : X.Ψ (0,β)=y := by
    have hh := X.strip.period 0 β n
    have hEq : β+(n:ℝ)=θ := sub_add_cancel _ _
    rw [hEq,hθ] at hh
    exact hh.symm
  have hβD : β∈boundaryAngles X.Ψ H.diskUnion := by
    change X.Ψ (0,β)∈H.diskUnion
    rw [hβy]
    exact hy.1.2
  have hβO : β∉boundaryAngles X.Ψ (H.C i) := by
    change X.Ψ (0,β)∉H.C i
    rw [hβy]; exact hy.2
  have hAβ : A<β := lt_of_le_of_ne hβ.1 (fun he=>hβO (he ▸ hA))
  have hBβ : B<β := by
    by_contra! hn
    rcases hn.eq_or_lt with he|he
    · exact hβO (he.symm ▸ hB)
    · exact hGap β ⟨hAβ,he⟩ hβD
  have hPiece : IsCompact (H.C i) ∧ IsPreconnected (H.C i) ∧ IsPreconnected (H.C i)ᶜ := by
    rw [H.diskEq]
    exact GeneralMultibrot.FiniteLeafRemainder.physical_closedDisk_full_piece (H.disk i)
  let E := rayModel_of_actual_cover X.strip H.full_connected.1.isClosed X.cover X.fibers
  exact no_alternation_link E hPiece.1 hPiece.2.1 hPiece.2.2
    ((subset_iUnion H.C i).trans subset_union_left) hSp hSub hA hB hxS
    (hβy.symm ▸ hyS) hα.1 hα.2 hBβ hβ.2


/-- Finitely many actual angular frontier positions within one
full turn. The landing points of the frontier belong to the finite
physical contact set. Uniform continuity and the genuine no-gap
theorem exclude three angular frontier positions in any sufficiently
small interval; a compact finite ball cover gives finiteness. -/
theorem finite_boundary_angles {ι κ : Type*} [Finite ι] [Finite κ]
    (H : FinitePhysicalHull ι κ) (X : ActualHullExterior H.hull)
    (hSpan : NoDeadEnd H) (hEnd : ∀ i,SingleEndpointContacts H i) :
    (frontier (boundaryAngles X.Ψ H.diskUnion)∩Icc (0:ℝ) 1).Finite := by
  let A := boundaryAngles X.Ψ H.diskUnion
  have hDc : IsClosed H.diskUnion := isClosed_iUnion_of_finite fun i=>(H.disk_compact i).isClosed
  have hAc : IsClosed A := X.strip.boundaryAngles_closed hDc
  let E := ⋃ i,H.C i∩closure (H.hull\H.C i)
  have hE : E.Finite := finite_iUnion fun i=>physical_contacts_finite H i (singleEndpoint_finite_contacts (hEnd i))
  have bdE : ∀ θ∈A,θ∈closure Aᶜ→X.Ψ (0,θ)∈E := by
    intro θ h h'
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show X.Ψ (0,θ)∈H.diskUnion from h)
    refine mem_iUnion.mpr ⟨i,hi,?_⟩
    exact map_mem_closure (f:=fun x=>X.Ψ (0,x)) X.strip.boundary_continuous h'
      (fun θ' h₂=>⟨X.strip.boundary θ',fun hc=>h₂
        (show X.Ψ (0,θ')∈H.diskUnion from mem_iUnion.mpr ⟨i,hc⟩)⟩)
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
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show X.Ψ (0,β)∈H.diskUnion from b1)
    have hi' : β'∈boundaryAngles X.Ψ (H.C i) := by
      change X.Ψ (0,β')∈H.C i
      rwa [←hEq]
    refine no_gap H X hSpan i hi hi' (b4.trans c4) (fun x hx h=>?_ )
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
end GeneralMultibrot.PrimitiveAngularBoundary

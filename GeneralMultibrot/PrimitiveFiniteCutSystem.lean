/-
SPDX-License-Identifier: Apache-2.0
Canonical finite physical boundary-ray cuts and the actual horizontal
retraction theorem with only these cuts. Combines the true finite
angular frontier and exact-cover geometry; no simultaneous minimal
position hypothesis is assumed here.
-/
module
public import GeneralMultibrot.PrimitivePhysicalSpan
public import GeneralMultibrot.PrimitiveHorizontalRetraction

@[expose] public section

open Set Filter Topology Metric Function
open GeneralMultibrot.PrimitiveExteriorAccess GeneralMultibrot.PrimitiveHullExterior
open GeneralMultibrot.PrimitiveAccessExhaustion GeneralMultibrot.PrimitivePhysicalAccess
open GeneralMultibrot.PrimitiveExteriorSeparation GeneralMultibrot.PrimitiveMarkedContacts
open GeneralMultibrot.PrimitivePhysicalSpan GeneralMultibrot.PrimitiveHorizontalRetraction

namespace GeneralMultibrot.PrimitiveFiniteCutSystem

noncomputable section

/-- Exact periodicity of the actual angular frontier, from the
periodicity of the boundary-angle set and genuine translation homeomorphism. -/
theorem frontier_angles_period {T D : Set ℂ} {Ψ : ℝ × ℝ→ℂ}
    (E : ExteriorStrip T Ψ) (θ : ℝ) (n : ℤ) :
    θ+(n:ℝ)∈frontier (boundaryAngles Ψ D) ↔ θ∈frontier (boundaryAngles Ψ D) := by
  let A := boundaryAngles Ψ D
  let h := Homeomorph.addRight (n:ℝ)
  have he : h ⁻¹' A=A := ext fun a=>E.boundaryAngles_period a n
  have hF := h.preimage_frontier A
  rw [he] at hF
  exact Set.ext_iff.mp hF θ

/-- Exactly one normalized angle per full turn, on the half-open
fundamental interval so the two duplicate endpoints are not counted. -/
def canonicalAngles (Ψ : ℝ × ℝ→ℂ) (D : Set ℂ) : Set ℝ :=
  frontier (boundaryAngles Ψ D)∩Ico 0 1

/-- Positive physical ray of the actual uniformization. -/
def positiveRay (Ψ : ℝ × ℝ→ℂ) (θ : ℝ) : Set ℂ :=
  (fun x : ℝ=>Ψ (x,θ)) '' Ioi 0

/-- Every actual angular frontier ray is represented by a canonical
angle, without changing the physical ray or its boundary landing. -/
theorem canonical_angle_rep {T D : Set ℂ} {Ψ : ℝ × ℝ→ℂ}
    (E : ExteriorStrip T Ψ) {θ : ℝ} (hθ : θ∈frontier (boundaryAngles Ψ D)) :
    ∃ a∈canonicalAngles Ψ D,∀ x : ℝ,Ψ (x,a)=Ψ (x,θ) := by
  obtain ⟨n,hn₁,hn₂⟩ := ExteriorStrip.shifted_fundamental 0 θ
  let a := θ-(n:ℝ)
  have ha : a∈Ico (0:ℝ) 1 := ⟨by dsimp [a];linarith,by dsimp [a];push_cast at hn₂;linarith⟩
  have hae : a+(n:ℝ)=θ := sub_add_cancel _ _
  refine ⟨a,⟨(frontier_angles_period E a n).mp (hae.symm ▸ hθ),ha⟩,?_⟩
  intro x
  exact (E.period x a n).symm.trans (congrArg (fun b=>Ψ (x,b)) hae)

theorem canonical_angle_cut_disjoint {T D : Set ℂ} (X : ActualHullExterior T)
    {a b : ℝ} (ha : a∈canonicalAngles X.Ψ D) (hb : b∈canonicalAngles X.Ψ D) (hne : a≠b) :
    Disjoint (positiveRay X.Ψ a) (positiveRay X.Ψ b) := by
  refine disjoint_left.mpr (fun w hw hw'=>?_ )
  obtain ⟨x,hx,he⟩ := hw
  obtain ⟨y,hy,he'⟩ := hw'
  obtain ⟨_,n,hn⟩ := (X.fibers a b x y hx hy).mp (he.trans he'.symm)
  rcases lt_or_gt_of_ne hne with h|h
  · exact no_integer_turn h (by linarith [ha.2.1,hb.2.2]) n hn
  · exact no_integer_turn h (by linarith [ha.2.2,hb.2.1]) (-n)
      (by push_cast;linarith)

/-- Every normalized frontier ray is an actual proper vertical arc
from the disks to infinity, and stays strictly outside the hull.
Its positive part is exactly the actual positive ray, not a subset
or a coarse sampling of it. -/
theorem canonical_vertical_ray {T D : Set ℂ} (X : ActualHullExterior T)
    (hD : IsClosed D) (hDT : D⊆T) {a : ℝ} (ha : a∈canonicalAngles X.Ψ D) :
    VerticalArc D (radialAccess X.Ψ a) ∧
      (∀ t∈Ioo (0:ℝ) 1,radialAccess X.Ψ a t∉T) ∧
      radialAccess X.Ψ a '' Ioo (0:ℝ) 1=positiveRay X.Ψ a := by
  have haD : X.Ψ (0,a)∈D := (X.strip.boundaryAngles_closed hD).frontier_subset ha.1
  refine ⟨radial_vertical X.strip hDT haD,radial_off_hull X.strip a,?_⟩
  ext w;constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨radialHeight t,radialHeight_pos ht,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    let t := x/(1+x)
    have hx' : 0<1+x := by have h : 0<x := hx; linarith
    have ht : t∈Ioo (0:ℝ) 1 := ⟨div_pos hx hx',by
      dsimp [t];rw [div_lt_one hx'];linarith⟩
    refine ⟨t,ht,?_⟩
    have he : radialHeight t=x := by
      unfold radialHeight t
      field_simp
      ring
    simp [radialAccess,he]

/-- For the actual contracted primitive hull (no nondisk leaf),
the canonical physical boundary rays form a finite pairwise
disjoint system of genuine exterior access rays. Avoiding exactly
these rays suffices for the real horizontal retraction into T. -/
theorem finite_cut_retraction {ι κ V : Type*} [Finite ι] [Finite κ] [Fintype V] [Nontrivial V]
    {H : FinitePhysicalHull ι κ} {G : SimpleGraph V} [DecidableRel G.Adj]
    (M : ContractedHull H G) (hG : G.IsTree)
    (hNoOther : ∀ v : V,v∉range M.diskVertex→2≤G.degree v)
    (hEnd : ∀ i,SingleEndpointContacts H i) (X : ActualHullExterior H.hull)
    (b : C(unitInterval,ℂ)) (hb : HorizontalProper H.diskUnion b)
    (hCut : ∀ a∈canonicalAngles X.Ψ H.diskUnion,∀ t : unitInterval,t≠0→t≠1→
      b t∉positiveRay X.Ψ a) :
    (canonicalAngles X.Ψ H.diskUnion).Finite ∧
    (∀ a∈canonicalAngles X.Ψ H.diskUnion,∀ b∈canonicalAngles X.Ψ H.diskUnion,a≠b→
      Disjoint (positiveRay X.Ψ a) (positiveRay X.Ψ b)) ∧
    ∃ K : C(unitInterval × unitInterval,ℂ),
      (∀ t,K (0,t)=b t) ∧
      (∀ s,K (s,0)=b 0∧K (s,1)=b 1) ∧
      (∀ s,s≠1→HorizontalProper H.diskUnion (fun t=>K (s,t))) ∧
      (∀ t,K (1,t)∈H.hull) ∧
      ((∀ t,K (1,t)∈H.diskUnion)∨HorizontalProper H.diskUnion (fun t=>K (1,t))) := by
  have hFin := M.finite_angles_of_contracted_hull hG hNoOther hEnd X
  refine ⟨hFin.subset (inter_subset_inter_right _ Ico_subset_Icc_self),
    fun a ha b hb hne=>canonical_angle_cut_disjoint X ha hb hne,?_⟩
  apply retract_away_angular_boundary H.full_connected.1 X
    (isClosed_iUnion_of_finite fun i=>(H.disk_compact i).isClosed) subset_union_left b hb
  intro θ hθ x hx t ht0 ht1 h
  obtain ⟨a,ha,he⟩ := canonical_angle_rep X.strip hθ
  exact hCut a ha t ht0 ht1 ⟨x,hx,(he x).trans h.symm⟩

end
end GeneralMultibrot.PrimitiveFiniteCutSystem

/-
SPDX-License-Identifier: Apache-2.0
Actual finite canonical exterior cut system and horizontal retraction
for true primitive center hulls of all degrees. Every finite cut is a
genuine vertical access and has the real iterate-lift relation.
-/
module
public import GeneralMultibrot.CenterPrimitiveAngularBoundary
public import GeneralMultibrot.PrimitiveFiniteCutSystem

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPrimitiveConnector GeneralMultibrot.CenterPrimitiveAccessExhaustion
open GeneralMultibrot.CenterPrimitiveHullExterior GeneralMultibrot.CenterPrimitiveAngularBoundary
open GeneralMultibrot.CenterPrimitiveVerticalRelation
open GeneralMultibrot.PrimitiveHullExterior GeneralMultibrot.PrimitiveExteriorAccess
open GeneralMultibrot.PrimitiveHorizontalRetraction GeneralMultibrot.PrimitiveFiniteCutSystem GeneralMultibrot.PrimitiveAccessExhaustion

namespace GeneralMultibrot.CenterPrimitiveFiniteCuts
noncomputable section
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false

variable {d p : ℕ} {c : ℂ} (hd : 2≤d) (hc : IsCenter d c p) (M : MarkedCoordinates d p c)
local notation "T" => Tr d c M.φ
local notation "D" => phaseDisks d p c
local notation "F" => criticalIter d c
local notation "L" => closure (U d c 1)
variable (hDisj : ∀ i<p,∀ j<p,i≠j→Disjoint (closure (U d c i)) (closure (U d c j)))
include hd hc M hDisj

/-- The actual primitive finite normalized angles provide pairwise
disjoint genuine exterior vertical rays. -/
theorem actual_primitive_canonical_cuts (X : ActualHullExterior T) :
    (canonicalAngles X.Ψ D).Finite ∧
    (∀ a∈canonicalAngles X.Ψ D,∀ b∈canonicalAngles X.Ψ D,a≠b→
      Disjoint (positiveRay X.Ψ a) (positiveRay X.Ψ b)) ∧
    (∀ a∈canonicalAngles X.Ψ D,
      VerticalArc D (radialAccess X.Ψ a) ∧
      (∀ t∈Ioo (0:ℝ) 1,radialAccess X.Ψ a t∉T) ∧
      radialAccess X.Ψ a '' Ioo (0:ℝ) 1=positiveRay X.Ψ a) := by
  exact ⟨(actual_finite_boundary_angles hd hc M hDisj X).subset (inter_subset_inter_right _ Ico_subset_Icc_self),
    fun a ha b hb hne=>canonical_angle_cut_disjoint X ha hb hne,
    fun a ha=>canonical_vertical_ray X (phaseDisksClosed hd hc M) (phase_union_subset_hull hd hc M) ha⟩

/-- Actual primitive horizontal path avoiding the finite canonical
cut rays retracts through real proper paths, with both endpoints
fixed, into the exact physical hull. At the final slice the path
either stays in the phase disks or is still strictly proper. -/
theorem actual_primitive_horizontal_retraction (X : ActualHullExterior T)
    (b : C(unitInterval,ℂ)) (hb : HorizontalProper D b)
    (hCut : ∀ a∈canonicalAngles X.Ψ D,∀ t : unitInterval,t≠0→t≠1→b t∉positiveRay X.Ψ a) :
    ∃ K : C(unitInterval × unitInterval,ℂ),
      (∀ t,K (0,t)=b t) ∧
      (∀ s,K (s,0)=b 0∧K (s,1)=b 1) ∧
      (∀ s,s≠1→HorizontalProper D (fun t=>K (s,t))) ∧
      (∀ t,K (1,t)∈T) ∧
      ((∀ t,K (1,t)∈D)∨HorizontalProper D (fun t=>K (1,t))) := by
  apply retract_away_angular_boundary (trCompact hd hc M) X
    (phaseDisksClosed hd hc M) (phase_union_subset_hull hd hc M) b hb
  intro θ hθ x hx t ht0 ht1 h
  obtain ⟨a,ha,he⟩ := canonical_angle_rep X.strip hθ
  exact hCut a ha t ht0 ht1 ⟨x,hx,(he x).trans h.symm⟩

/-- The exact finite cut system is generated from any actual vertical
access by genuine iterate lifts and proper homotopies, via the
actual primitive vertical relation. -/
theorem actual_canonical_cut_generated (X : ActualHullExterior T) (hp : 2≤p)
    {γ : ℝ→ℂ} (g : VerticalArc D γ) {θ : ℝ} (hθ : θ∈canonicalAngles X.Ψ D) :
    ∀ N : ℕ,∃ n≥N,∃ m<p,∃ a b a' : HalfRay D,
      (∀ t : Half,F^[n] (a.path t)=g.toHalf.path t) ∧
      a.Homotopic b ∧ b.path halfZero∈L ∧
      (∀ t : Half,0<(t:ℝ)→b.path t∉T) ∧
      (∀ t : Half,F^[m] (a'.path t)=b.path t) ∧
      ∃ v : VerticalArc D (radialAccess X.Ψ θ),a'.Homotopic v.toHalf := by
  obtain ⟨v,hOff,_⟩ := canonical_vertical_ray X (phaseDisksClosed hd hc M)
    (phase_union_subset_hull hd hc M) hθ
  intro N
  obtain ⟨n,hn,m,hm,a,b,a',hLift,hHom,hLeaf,hOff',hLift',hHom'⟩ :=
    actual_primitive_vertical_relation hd hc M hDisj hp g v hOff N
  exact ⟨n,hn,m,hm,a,b,a',hLift,hHom,hLeaf,hOff',hLift',v,hHom'⟩

end
end GeneralMultibrot.CenterPrimitiveFiniteCuts

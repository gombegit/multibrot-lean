/-
SPDX-License-Identifier: Apache-2.0
Full genuine arbitrary-degree primitive center horizontal alternative.
Every phase has an actual canonical boundary ray foot; the generic
all-cut proper-homotopy alternative applies to the actual regulated
center hull. In its cut-free branch, the already-checked genuine
regulated connector homotopy gives alignment (or actual triviality).
-/
module
public import GeneralMultibrot.PrimitiveHorizontalAlternative
public import GeneralMultibrot.CenterPrimitiveGeometryInterface

@[expose] public section
open Set Filter Topology Metric Function
open scoped Classical
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPrimitiveConnector GeneralMultibrot.CenterPrimitiveFiniteCuts
open GeneralMultibrot.CenterPrimitiveVerticalRelation GeneralMultibrot.CenterPrimitiveHullExterior
open GeneralMultibrot.CenterPrimitiveGeometryInterface GeneralMultibrot.CenterPrimitiveAccessExhaustion
open GeneralMultibrot.CenterPhaseJordan GeneralMultibrot.PrimitiveRegulatedCore
open GeneralMultibrot.PrimitiveHullExterior GeneralMultibrot.PrimitiveFiniteCutSystem
open GeneralMultibrot.PrimitiveHorizontalAlternative GeneralMultibrot.PrimitiveHorizontalRetraction
open GeneralMultibrot.PrimitiveHomotopyLiftEnds GeneralMultibrot.PrimitiveExteriorAccess
open GeneralMultibrot.PrimitiveDiskShellCoverage GeneralMultibrot.PrimitiveAccessExhaustion
open GeneralMultibrot.PrimitiveFiniteRegulatedHull GeneralMultibrot.PrimitiveRegulatedTopology

namespace GeneralMultibrot.CenterPrimitiveHorizontalAlternative
noncomputable section
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false

variable {d p : ℕ} {c : ℂ} (hd : 2≤d) (hc : IsCenter d c p) (M : MarkedCoordinates d p c)
local notation "T" => Tr d c M.φ
local notation "D" => phaseDisks d p c
local notation "K" => filledJuliaSet d c
variable (hDisj : ∀ (i : ℕ),i<p→∀ (j : ℕ),j<p→i≠j→Disjoint (closure (U d c i)) (closure (U d c j)))
include hd hc M hDisj

/-- Every actual closed orbit disk has a canonical boundary-angle foot.
Actual outside angle comes from any other physical phase; compact closed
angle sets are disjoint and have true nonempty proper boundary. -/
theorem actual_primitive_each_canonical_foot (hp : 2≤p) (X : ActualHullExterior T) (i : Fin p) :
    ∃ a∈canonicalAngles X.Ψ D,X.Ψ (0,a)∈closure (U d c i) := by
  let C' : Fin p→Set ℂ := fun j=>closure (U d c j)
  have hModel (j : Fin p) : ∃ g : ℂ≃ₜℂ,C' j=g '' closedBall 0 1 := by
    obtain ⟨g,_,_,hg⟩ := center_phase_ambient_disks hd hc j j.isLt
    exact ⟨g,hg.symm⟩
  choose g hg using hModel
  have hd' (j k : Fin p) (h : j≠k) : Disjoint (C' j) (C' k) := hDisj j j.isLt k k.isLt (fun he=>h (Fin.ext he))
  have hIn (j : Fin p) : ∃ θ : ℝ,X.Ψ (0,θ)∈C' j := by
    obtain ⟨z,hz,_⟩ := phase_different_frontier hd hc M j 0
    obtain ⟨θ,hθ⟩ := X.boundary_onto z hz.2
    exact ⟨θ,hθ.symm ▸ hz.1⟩
  have hOut (j : Fin p) : ∃ θ : ℝ,X.Ψ (0,θ)∉C' j := by
    letI : Nontrivial (Fin p) := Fin.nontrivial_iff_two_le.2 hp
    obtain ⟨k,hk⟩ := exists_ne j
    obtain ⟨θ,hθ⟩ := hIn k
    exact ⟨θ,fun h=>disjoint_left.1 (hd' k j hk) hθ h⟩
  exact actual_canonical_foot_each_disk C' g hg hd' X hIn hOut i

/-- Full actual proper horizontal alternative for arbitrary primitive
center degree and period. This directly replaces the binary source's
ArcSysF.Rays.main instance, using the verified real physical cut system. -/
theorem actual_primitive_horizontal_alternative (hp : 2≤p) (X : ActualHullExterior T)
    (b : ContinuousMap unitInterval ℂ) (hb : HorizontalProper D b) :
    (∃ b' : ContinuousMap unitInterval ℂ,HorizontalHomotopic D b b' ∧ HorizontalProper D b' ∧
      ∀ t : unitInterval,t≠0→t≠1→b' t∉⋃ a : canonicalAngles X.Ψ D,positiveRay X.Ψ a.val) ∨
    ∃ a∈canonicalAngles X.Ψ D,∃ v : VerticalArc D (radialAccess X.Ψ a),
      ∀ (b' : ContinuousMap unitInterval ℂ) (v' : HalfRay D),HorizontalHomotopic D b b'→v.toHalf.Homotopic v'→
      ∃ t : unitInterval,∃ u : Half,t≠0∧t≠1∧0<(u:ℝ)∧b' t=v'.path u := by
  let C' : Fin p→Set ℂ := fun j=>closure (U d c j)
  have hModel (j : Fin p) : ∃ g : ℂ≃ₜℂ,C' j=g '' closedBall 0 1 := by
    obtain ⟨g,_,_,hg⟩ := center_phase_ambient_disks hd hc j j.isLt
    exact ⟨g,hg.symm⟩
  choose g hg using hModel
  have hd' (j k : Fin p) (h : j≠k) : Disjoint (C' j) (C' k) := hDisj j j.isLt k k.isLt (fun he=>h (Fin.ext he))
  exact actual_horizontal_alternative C' g hg hd' X (trCompact hd hc M) (phase_union_subset_hull hd hc M)
    (actual_primitive_canonical_cuts hd hc M hDisj X).1 (actual_primitive_each_canonical_foot hd hc M hDisj hp X) b hb

/-- Exact physical Kahn horizontal alignment alternative, including both
possible final cases of the actual connector homotopy. If a proper path
can avoid every actual canonical vertical access (including through
simultaneous homotopies), it is aligned to a genuine physical connector
or contracts within the marked disk set. -/
theorem actual_primitive_connector_alternative (hp : 2≤p) (X : ActualHullExterior T)
    (b : ContinuousMap unitInterval ℂ) (hb : HorizontalProper D b)
    (hAvoid : ∀ a∈canonicalAngles X.Ψ D,∀ v : VerticalArc D (radialAccess X.Ψ a),
      ∃ b' : ContinuousMap unitInterval ℂ,∃ v' : HalfRay D,HorizontalHomotopic D b b' ∧ v.toHalf.Homotopic v' ∧
      ∀ t : unitInterval,t≠0→t≠1→∀ u : Half,0<(u:ℝ)→b' t≠v'.path u) :
    ∃ b' : ContinuousMap unitInterval ℂ,HorizontalHomotopic D b b' ∧
      ∃ H : ContinuousMap (unitInterval×unitInterval) ℂ,
        (∀ t,H (0,t)=b' t)∧(∀ s,H (s,0)=b' 0∧H (s,1)=b' 1)∧
        (∀ s,s≠1→HorizontalProper D (fun t=>H (s,t)))∧
        ((∀ t,H (1,t)∈D)∨
          (Ed K M.φ 0 (orbitVertices d p c) D (b' 0) (b' 1)∧
            HorizontalProper D (fun t=>H (1,t))∧range (fun t : unitInterval=>H (1,t))=seg K M.φ (b' 0) (b' 1))) := by
  rcases actual_primitive_horizontal_alternative hd hc M hDisj hp X b hb with ⟨b',hHom,hP,hCut⟩|⟨a,ha,v,hBlock⟩
  · refine ⟨b',hHom,actual_primitive_horizontal_aligned hd hc M hDisj X b' hP (fun a ha t ht0 ht1 h=>?_ )⟩
    exact hCut t ht0 ht1 (mem_iUnion.2 ⟨⟨a,ha⟩,h⟩)
  · obtain ⟨b',v',hb',hv',hNo⟩ := hAvoid a ha v
    obtain ⟨t,u,ht0,ht1,hu,he⟩ := hBlock b' v' hb' hv'
    exact False.elim (hNo t ht0 ht1 u hu he)

end
end GeneralMultibrot.CenterPrimitiveHorizontalAlternative

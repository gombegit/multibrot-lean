/-
SPDX-License-Identifier: Apache-2.0
Actual finite physical primitive hull access theorem: ordered attachment
model and unique leaf endpoint incidence imply every analytic/topological
chart, collar and proper leaf-homotopy input. Remaining proof obligations
are the dynamical construction of this finite model and width/shrinkage.
-/
module

public import GeneralMultibrot.PrimitiveHullExterior
public import GeneralMultibrot.FiniteLeafRemainder
public import GeneralMultibrot.PhysicalDiskCollar

@[expose] public section

open Set Filter Topology Function Metric Complex
open GeneralMultibrot.PrimitiveExteriorAccess
open GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.PrimitiveHullExterior
open GeneralMultibrot.FiniteLeafRemainder
open GeneralMultibrot.PhysicalDiskCollar
open scoped Classical

namespace GeneralMultibrot.PrimitivePhysicalAccess

noncomputable section

/-- The ordinary one-turn physical circle parametrization. -/
def circleLoop (t : unitInterval) : ℂ := stripExp (0,t)

theorem circleLoop_continuous : Continuous circleLoop :=
  continuous_stripExp.comp (continuous_const.prodMk continuous_subtype_val)

theorem circleLoop_range : range circleLoop=sphere 0 1 := by
  ext z; constructor
  · rintro ⟨t,rfl⟩
    rw [Metric.mem_sphere,dist_zero_right]
    change ‖stripExp (0,t)‖=1
    rw [stripExp_norm,Real.exp_zero]
  · intro hz
    have hn : ‖z‖=1 := by simpa [dist_zero_right] using Metric.mem_sphere.mp hz
    obtain ⟨q,hq,he⟩ := stripExp_onto (norm_pos_iff.mp (by rw [hn]; exact one_pos))
    have hx : q.1=0 := by rw [hq,hn,Real.log_one]
    obtain ⟨n,h₁,h₂⟩ := ExteriorStrip.shifted_fundamental 0 q.2
    let t : unitInterval := ⟨q.2-(n:ℝ),by linarith,by push_cast at h₂; linarith⟩
    refine ⟨t,?_⟩
    change stripExp (0,↑t)=z
    have hperiod := stripExp_period 0 (t:ℝ) n
    change stripExp (0,q.2-(n:ℝ)+(n:ℝ))=stripExp (0,(t:ℝ)) at hperiod
    rw [sub_add_cancel] at hperiod
    rw [←hperiod,←hx,Prod.eta,he]

/-- Boundary parametrization of a physical closed disk is derived
from its actual global planar homeomorphism. -/
def physicalDiskBoundary (e : ℂ≃ₜℂ) (t : unitInterval) : ℂ :=
  e (circleLoop t)

theorem physicalDiskBoundary_continuous (e : ℂ≃ₜℂ) :
    Continuous (physicalDiskBoundary e) := e.continuous.comp circleLoop_continuous

theorem physicalDiskBoundary_range (e : ℂ≃ₜℂ) :
    range (physicalDiskBoundary e)=frontier (e '' closedBall 0 1) := by
  rw [←e.image_frontier,frontier_closedBall _ one_ne_zero,←circleLoop_range]
  exact (range_comp e circleLoop)

theorem physicalDisk_contains_interior (e : ℂ≃ₜℂ) :
    e 0∈interior (e '' closedBall 0 1) := by
  rw [←e.image_interior,interior_closedBall _ one_ne_zero]
  exact ⟨0,mem_ball_self one_pos,rfl⟩

/-- Actual finite regulated hull model. The only assumptions concern
explicit physical disks with global planar homeomorphisms, actual simple
connectors outside all disk interiors, and an ordering of those pieces
in which each noninitial piece attaches at one point. They express the
finite marked geometry; no desired exterior or analytic conclusion is
part of the model. -/
structure FinitePhysicalHull (ι κ : Type*) [Finite ι] [Finite κ] where
  C : ι→Set ℂ
  disk : ι→(ℂ≃ₜℂ)
  diskEq : ∀ i,C i=disk i '' closedBall 0 1
  disjoint : ∀ i j,i≠j→Disjoint (C i) (C j)
  γ : κ→unitInterval→ℂ
  arcCont : ∀ j,Continuous (γ j)
  arcInj : ∀ j,Injective (γ j)
  arcAvoid : ∀ i j,Disjoint (interior (C i)) (range (γ j))
  ordered : ℕ→Set ℂ
  N : ℕ
  orderedEq : initialPieces ordered N=(⋃ i,C i)∪⋃ j,range (γ j)
  orderedPiece : ∀ n<N,(∃ i,ordered n=C i)∨∃ j,ordered n=range (γ j)
  attach : ∀ n<N,0<n → ∃ z : ℂ,initialPieces ordered n∩ordered n={z}

namespace FinitePhysicalHull
variable {ι κ : Type*} [Finite ι] [Finite κ] (H : FinitePhysicalHull ι κ)

def diskUnion : Set ℂ := ⋃ i,H.C i
def hull : Set ℂ := H.diskUnion ∪ ⋃ j,range (H.γ j)

theorem disk_compact (i : ι) : IsCompact (H.C i) := by
  rw [H.diskEq]
  exact (physical_closedDisk_full_piece (H.disk i)).1

theorem disk_connected (i : ι) : IsConnected (H.C i) := by
  rw [H.diskEq]
  exact ⟨⟨H.disk i 0,mem_image_of_mem _ (mem_closedBall_self zero_le_one)⟩,
    (physical_closedDisk_full_piece (H.disk i)).2.1⟩

theorem full_connected :
    IsCompact H.hull ∧ IsPreconnected H.hull ∧ IsPreconnected H.hullᶜ := by
  have hModel : ∀ n<H.N,
      (∃ e : ℂ≃ₜℂ,H.ordered n=e '' closedBall 0 1) ∨
      ∃ γ : unitInterval→ℂ,Continuous γ ∧ Injective γ ∧ H.ordered n=range γ := by
    intro n hn
    rcases H.orderedPiece n hn with ⟨i,hi⟩|⟨j,hj⟩
    · exact Or.inl ⟨H.disk i,hi.trans (H.diskEq i)⟩
    · exact Or.inr ⟨H.γ j,H.arcCont j,H.arcInj j,hj⟩
  have h := ordered_disk_arc_hull_full H.ordered H.N hModel H.attach
  rw [H.orderedEq] at h
  exact h

theorem interior_disk_point (i : ι) : H.disk i 0∈interior H.hull := by
  have hz : H.disk i 0∈interior (H.C i) := by rw [H.diskEq]; exact physicalDisk_contains_interior _
  exact interior_mono ((subset_iUnion H.C i).trans subset_union_left) hz

/-- Actual conformal exterior of the finite physical hull, without
separately supplied compactness, connectedness, fullness, frontier
LC, Riemann, Carathéodory or planar topology assumptions. -/
theorem actual_exterior (i : ι) : Nonempty (ActualHullExterior H.hull) := by
  apply actual_finite_hull_exterior H.C (fun j=>physicalDiskBoundary (H.disk j)) H.γ
    H.disk_compact H.disjoint (fun j=>physicalDiskBoundary_continuous _) _
    H.arcCont H.arcInj H.arcAvoid H.full_connected.2.1 H.full_connected.2.2
    (H.interior_disk_point i)
  intro j
  rw [H.diskEq]
  exact physicalDiskBoundary_range _

/-- Physical lower collar of every separate disk exists by its actual
homeomorphism and finite compact separation from the other disks. -/
theorem actual_collar (i : ι) :
    ∃ N : Set ℂ, Nonempty (PhysicalLowerCollar (H.C i) H.diskUnion N) :=
  exists_physical_lower_collar i H.C H.disk_compact H.disjoint (H.disk i) (H.diskEq i)

/-- The actual finite physical model with its unique disk leaf
has a connected deleted-disk remainder. -/
theorem leaf_remainder {i₀ : ι} {j₀ : κ}
    (hAttach : H.C i₀∩range (H.γ j₀)={H.γ j₀ 0})
    (hOther : ∀ j,j≠j₀→Disjoint (H.C i₀) (range (H.γ j))) :
    IsPreconnected (H.hull\H.C i₀) :=
  connected_finite_hull_leaf_remainder H.C H.γ H.disk_compact H.disk_connected H.disjoint
    H.arcCont H.arcInj H.full_connected.2.1 hAttach hOther

theorem off_disk_boundary {i j : ι} (hij : i≠j) :
    ∃ z∈frontier H.hull,z∉H.C i := by
  apply actual_finite_hull_off_disk_boundary H.C (fun k=>physicalDiskBoundary (H.disk k))
    H.γ H.disk_compact H.disjoint _ H.arcCont H.arcInj H.arcAvoid hij
  intro k
  rw [H.diskEq]
  exact physicalDiskBoundary_range _

/-- Genuine physical proper homotopy of all cut-avoiding accesses at
the leaf disk. The only inputs are the actual finite attachment model,
one marked endpoint contact and its uniqueness, a different disk, and
the two actual rays. No assumed hull-fullness, collar, angular-incidence,
analytic-chart, or general local-connectivity fact remains. -/
theorem leaf_accesses_homotopic {i₀ i₁ : ι} (hij : i₀≠i₁) {j₀ : κ}
    (hAttach : H.C i₀∩range (H.γ j₀)={H.γ j₀ 0})
    (hOther : ∀ j,j≠j₀→Disjoint (H.C i₀) (range (H.γ j)))
    {v v' : ℝ→ℂ} (g : VerticalArc H.diskUnion v) (g' : VerticalArc H.diskUnion v')
    (h₀ : v 0∈H.C i₀) (h₁ : v' 0∈H.C i₀)
    (ha : ∀ t∈Ioo (0:ℝ) 1,v t∉H.hull) (ha' : ∀ t∈Ioo (0:ℝ) 1,v' t∉H.hull) :
    g.toHalf.Homotopic g'.toHalf := by
  obtain ⟨X⟩ := H.actual_exterior i₀
  obtain ⟨N,⟨A⟩⟩ := H.actual_collar i₀
  exact leaf_accesses_from_actual_exterior X A H.full_connected.1.isClosed
    (H.disk_compact i₀) (H.disk_connected i₀).isPreconnected
    (subset_iUnion H.C i₀) subset_union_left (H.leaf_remainder hAttach hOther)
    (H.off_disk_boundary hij) g g' h₀ h₁ ha ha'

end FinitePhysicalHull
end
end GeneralMultibrot.PrimitivePhysicalAccess

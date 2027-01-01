/-
SPDX-License-Identifier: Apache-2.0
Finite physical marked contacts and their inverse under the actual
unicritical polynomial iterate. Local one-sheet disk isolation and
endpoint incidence are explicit physical geometry inputs.
-/
module

public import GeneralMultibrot.PrimitiveCornerAvoidance
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

open Set Filter Topology Function Metric
open GeneralMultibrot.PrimitivePhysicalAccess GeneralMultibrot.PrimitiveExteriorAccess
open GeneralMultibrot.PrimitiveCornerAvoidance
open GeneralMultibrot.PrimitiveAccessExhaustion
open Polynomial
open scoped Classical Polynomial

namespace GeneralMultibrot.PrimitiveMarkedContacts

noncomputable section
set_option linter.style.haveILetI false

/-- Actual boundary contacts of a physical finite hull with one of
its disks. If every simple connector meets that disk in a finite
set, all exterior-hull accumulation points on it are finite. -/
theorem physical_contacts_finite {ι κ : Type*} [Finite ι] [Finite κ]
    (H : FinitePhysicalHull ι κ) (i₀ : ι)
    (hMeet : ∀ j,(H.C i₀∩range (H.γ j)).Finite) :
    (H.C i₀∩closure (H.hull\H.C i₀)).Finite := by
  let A := (⋃ i∈{i : ι | i≠i₀},H.C i)∪⋃ j,range (H.γ j)
  have hA : IsClosed A :=
    ((toFinite {i : ι | i≠i₀}).isClosed_biUnion fun i _=>(H.disk_compact i).isClosed).union
      (isClosed_iUnion_of_finite fun j=>(isCompact_range (H.arcCont j)).isClosed)
  have hsub : H.hull\H.C i₀⊆A := by
    rintro z ⟨hz,hn⟩
    rcases hz with hz|hz
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      exact Or.inl (mem_iUnion₂.mpr ⟨i,fun he=>hn (he ▸ hi),hi⟩)
    · exact Or.inr hz
  have hclosure : closure (H.hull\H.C i₀)⊆A := closure_minimal hsub hA
  have hContact : H.C i₀∩closure (H.hull\H.C i₀)⊆⋃ j,(H.C i₀∩range (H.γ j)) := by
    rintro z ⟨hz,hz'⟩
    rcases hclosure hz' with h|h
    · obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.mp h
      exact (disjoint_left.1 (H.disjoint i i₀ hi) hzi hz).elim
    · obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨j,⟨hz,hj⟩⟩
  exact (finite_iUnion hMeet).subset hContact

/-- The actual map isolates its own disk near every disk boundary
point: a nearby point mapping to the target disk belongs to the source
disk. This is exactly the physical local inverse-sheet property and
not a statement of the desired finite contacts. -/
def DiskLocallyIsolated (F : ℂ→ℂ) (C C' : Set ℂ) : Prop :=
  ∀ x∈frontier C, ∀ᶠ y in 𝓝 x, F y∈C' → y∈C

/-- Finite target contacts pull back to finite unwanted contacts at
the source disk under a continuous map with finite point fibers and
the actual local disk isolation property. -/
theorem inverse_contacts_finite {T C C' : Set ℂ} {F : ℂ→ℂ}
    (hc : Continuous F) (_hC : IsClosed C) (hMap : MapsTo F C C')
    (hIsolation : DiskLocallyIsolated F C C')
    (hFin : (C'∩closure (T\C')).Finite)
    (hFiber : ∀ w : ℂ,(F ⁻¹' {w}).Finite) :
    (C∩closure (F⁻¹' T\C)).Finite := by
  have hSub : C∩closure (F⁻¹' T\C)⊆F⁻¹'(C'∩closure (T\C')) := by
    intro x hx
    have hBdry : x∈frontier C :=
      ⟨subset_closure hx.1,fun hInt=>by
        obtain ⟨y,hy,hz⟩ := mem_closure_iff.1 hx.2 (interior C) isOpen_interior hInt
        exact hz.2 (interior_subset hy)⟩
    refine ⟨hMap hx.1,?_⟩
    rw [mem_closure_iff_nhds]
    intro V hV
    have hVF : F⁻¹' V∈𝓝 x := hc.continuousAt.preimage_mem_nhds hV
    have hBoth : (F⁻¹' V)∩{y | F y∈C' → y∈C}∈𝓝 x :=
      inter_mem hVF (hIsolation x hBdry)
    obtain ⟨y,hy,hz⟩ := mem_closure_iff_nhds.1 hx.2 _ hBoth
    exact ⟨F y,hy.1,⟨hz.1,fun hn=>hz.2 (hy.2 hn)⟩⟩
  have hFinitePre : (F⁻¹'(C'∩closure (T\C'))).Finite := by
    have hEq : F ⁻¹'(C'∩closure (T\C')) = ⋃ w∈C'∩closure (T\C'), F⁻¹' {w} := by
      ext z
      simp only [mem_preimage,mem_iUnion,mem_singleton_iff]
      exact ⟨fun h=>⟨F z,h,rfl⟩,fun ⟨w,hw,he⟩=>he.symm ▸ hw⟩
    rw [hEq]
    exact hFin.biUnion fun w _=>hFiber w
  exact hFinitePre.subset hSub

/-- Every point fiber of the actual nth unicritical polynomial iterate
is finite, including its critical-value fibers. This is proved from the
actual iterated polynomial and surjectivity, not by assuming unramified
fibers. -/
theorem actual_iterate_finite_fiber {d : ℕ} (hd : 2≤d) (c : ℂ) (n : ℕ) (w : ℂ) :
    (((GeneralMultibrot.criticalIter d c)^[n]) ⁻¹' {w}).Finite := by
  let P := GeneralMultibrot.PolynomialCovering.iteratedPolynomial d c n - Polynomial.C w
  have hP : P≠0 := by
    intro hz
    obtain ⟨z,hz'⟩ := (GeneralMultibrot.PolynomialCovering.criticalIter_surjective d
      (by omega) c).iterate n (w+1)
    have he := congrArg (Polynomial.eval z) hz
    simp [P,hz'] at he
  have heq : ((GeneralMultibrot.criticalIter d c)^[n] ⁻¹' {w})={z | Polynomial.IsRoot P z} := by
    ext z
    simp [P,Polynomial.IsRoot,sub_eq_zero]
  rw [heq]
  exact Polynomial.finite_setOfPred_isRoot hP

/-- For the actual iterate, the marked contact set at a disk is finite
as soon as the target connector contacts are finite and the local
physical inverse-sheet condition is verified. -/
theorem actual_inverse_contacts_finite {ι κ : Type*} [Finite ι] [Finite κ]
    (H : FinitePhysicalHull ι κ) {i j : ι} {d : ℕ} (hd : 2≤d) (c : ℂ) (n : ℕ)
    (hMap : MapsTo ((GeneralMultibrot.criticalIter d c)^[n]) (H.C i) (H.C j))
    (hIsolation : DiskLocallyIsolated ((GeneralMultibrot.criticalIter d c)^[n]) (H.C i) (H.C j))
    (hMeet : ∀ l,(H.C j∩range (H.γ l)).Finite) :
    (H.C i∩closure (((GeneralMultibrot.criticalIter d c)^[n])⁻¹' H.hull\H.C i)).Finite := by
  have hc : Continuous (GeneralMultibrot.criticalIter d c) := by
    unfold GeneralMultibrot.criticalIter; fun_prop
  exact inverse_contacts_finite (hc.iterate n) (H.disk_compact i).isClosed hMap hIsolation
    (physical_contacts_finite H j hMeet) (actual_iterate_finite_fiber hd c n)

/-- Local disk isolation composes along actual maps when boundary
points map to boundary points. No higher-iterate isolation is assumed. -/
theorem diskLocallyIsolated_comp {C C' C'' : Set ℂ} {F G : ℂ→ℂ}
    (hF : Continuous F) (hB : MapsTo F (frontier C) (frontier C'))
    (h₁ : DiskLocallyIsolated F C C') (h₂ : DiskLocallyIsolated G C' C'') :
    DiskLocallyIsolated (G∘F) C C'' := by
  intro x hx
  have h₂' := (hF.continuousAt.preimage_mem_nhds (h₂ (F x) (hB hx)))
  filter_upwards [h₁ x hx,h₂'] with y h₁' h₂'
  intro hg
  exact h₁' (h₂' hg)

/-! ## One endpoint per physical boundary attachment -/

/-- A simple compact arc without its final endpoint remains connected. -/
theorem simple_arc_remove_end {X : Type*} [TopologicalSpace X]
    {γ : unitInterval→X} (hc : Continuous γ) (hi : Injective γ) :
    IsPreconnected (range γ\{γ 1}) := by
  have he : range γ\{γ 1}=γ '' Iio (1:unitInterval) := by
    ext z; constructor
    · rintro ⟨⟨t,rfl⟩,hn⟩
      have ht : t≠1 := fun h=>hn (by rw [h]; exact mem_singleton _)
      have hne : (t:ℝ)≠1 := fun he=>ht (Subtype.ext he)
      have ht' : (t:ℝ)<1 := lt_of_le_of_ne (unitInterval.le_one t) hne
      exact ⟨t,show t<(1:unitInterval) from ht',rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨mem_range_self t,fun he=>ne_of_lt (show t<(1:unitInterval) from ht) (hi he)⟩
  rw [he]
  exact isPreconnected_Iio.image _ hc.continuousOn

/-- Connector incidences at a physical disk are single endpoints.
Different connectors can meet the disk at different endpoints, but no
connector contains a nontrivial disk-boundary interval. -/
def SingleEndpointContacts {ι κ : Type*} [Finite ι] [Finite κ]
    (H : FinitePhysicalHull ι κ) (i : ι) : Prop :=
  ∀ j, (H.C i∩range (H.γ j)).Nonempty →
    ∃ t : unitInterval,(t=0∨t=1) ∧ H.C i∩range (H.γ j)={H.γ j t}

/-- At each individual physical boundary point at most one connector
is incident. This is the precise marking condition that supplies local
off-disk connectedness. -/
def UniqueConnectorAt {ι κ : Type*} [Finite ι] [Finite κ]
    (H : FinitePhysicalHull ι κ) (i : ι) : Prop :=
  ∀ x∈H.C i,∀ j k,x∈range (H.γ j)→x∈range (H.γ k)→j=k

theorem singleEndpoint_finite_contacts {ι κ : Type*} [Finite ι] [Finite κ]
    {H : FinitePhysicalHull ι κ} {i : ι} (h : SingleEndpointContacts H i) :
    ∀ j,(H.C i∩range (H.γ j)).Finite := by
  intro j
  by_cases hne : (H.C i∩range (H.γ j)).Nonempty
  · obtain ⟨t,_,he⟩ := h j hne
    rw [he]
    exact finite_singleton _
  · rw [not_nonempty_iff_eq_empty.mp hne]
    exact finite_empty

/-- Actual local branch connectedness follows from finite physical
separation and unique connector at an individual marked point:
all sufficiently near off-disk hull points lie on that same connector,
whose one removed endpoint leaves a connected half-open arc. -/
theorem local_branch_from_unique_connector {ι κ : Type*} [Finite ι] [Finite κ]
    (H : FinitePhysicalHull ι κ) (i : ι)
    (hEnd : SingleEndpointContacts H i) (hUnique : UniqueConnectorAt H i) :
    LocalBranchConnected H.hull (H.C i) := by
  intro x hx
  let B := (⋃ k∈{k : ι | k≠i},H.C k) ∪ ⋃ j∈{j : κ | x∉range (H.γ j)},range (H.γ j)
  have hB : IsClosed B :=
    ((toFinite {k : ι | k≠i}).isClosed_biUnion fun k _=>(H.disk_compact k).isClosed).union
      ((toFinite {j : κ | x∉range (H.γ j)}).isClosed_biUnion
        fun j _=>(isCompact_range (H.arcCont j)).isClosed)
  have hxB : x∉B := by
    rintro (hx'|hx')
    · obtain ⟨k,hk,hxk⟩ := mem_iUnion₂.mp hx'
      exact disjoint_left.1 (H.disjoint k i hk) hxk hx.1
    · obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hx'
      exact hj hxj
  obtain ⟨δ,hδ,hBall⟩ := Metric.isOpen_iff.mp hB.isOpen_compl x hxB
  refine ⟨δ,hδ,fun y hy y' hy' hyNear hyNear'=>?_⟩
  have hchoose (z : ℂ) (hz : z∈H.hull\H.C i) (hNear : dist z x<δ) :
      ∃ j, z∈range (H.γ j) ∧ x∈range (H.γ j) := by
    have hNot := hBall (mem_ball.mpr hNear)
    rcases hz.1 with hdisk|harc
    · obtain ⟨k,hk⟩ := mem_iUnion.mp hdisk
      have hki : k≠i := fun he=>hz.2 (he ▸ hk)
      exact (hNot (Or.inl (mem_iUnion₂.mpr ⟨k,hki,hk⟩))).elim
    · obtain ⟨j,hj⟩ := mem_iUnion.mp harc
      exact ⟨j,hj,not_not.mp fun hn=>hNot
        (Or.inr (mem_iUnion₂.mpr ⟨j,hn,hj⟩))⟩
  obtain ⟨j,hyj,hxj⟩ := hchoose y hy hyNear
  obtain ⟨k,hy'k,hxk⟩ := hchoose y' hy' hyNear'
  have hjk := hUnique x hx.1 j k hxj hxk
  subst k
  obtain ⟨t,ht,hEq⟩ := hEnd j ⟨x,hx.1,hxj⟩
  let Y := range (H.γ j)\H.C i
  have hYeq : Y=range (H.γ j)\{H.γ j t} := by
    ext z; constructor
    · rintro ⟨hz,hn⟩
      exact ⟨hz,fun he=>hn (show z∈H.C i from
        (show z∈H.C i∩range (H.γ j) from hEq.symm ▸ he).1)⟩
    · rintro ⟨hz,hn⟩
      exact ⟨hz,fun he=>hn (hEq ▸ (show z∈H.C i∩range (H.γ j) from ⟨he,hz⟩))⟩
  have hY : IsPreconnected Y := by
    rw [hYeq]
    rcases ht with ht|ht
    · rw [ht]
      exact GeneralMultibrot.FiniteLeafRemainder.simple_arc_remove_start (H.arcCont j) (H.arcInj j)
    · rw [ht]
      exact simple_arc_remove_end (H.arcCont j) (H.arcInj j)
  refine ⟨Y,fun z hz=>⟨Or.inr (mem_iUnion.mpr ⟨j,hz.1⟩),hz.2⟩,hY,
    ⟨hyj,hy.2⟩,⟨hy'k,hy'.2⟩⟩

/-- Every physical disk boundary point belongs to the hull frontier and
admits another distinct point on that disk's boundary, also attained
by a boundary ray of the true exterior chart. -/
theorem disk_boundary_has_other_angle {ι κ : Type*} [Finite ι] [Finite κ]
    (H : FinitePhysicalHull ι κ) (i : ι)
    (X : GeneralMultibrot.PrimitiveHullExterior.ActualHullExterior H.hull) :
    ∀ x∈H.C i∩frontier H.hull, ∃ θ∈boundaryAngles X.Ψ (H.C i), X.Ψ (0,θ)≠x := by
  intro x hx
  have he : frontier (H.C i)=H.disk i '' sphere 0 1 := by
    rw [H.diskEq,←(H.disk i).image_frontier,frontier_closedBall _ one_ne_zero]
  have hP (z : ℂ) (hz : z∈frontier (H.C i)) : z∈frontier H.hull := by
    change z∈frontier ((⋃ k,H.C k)∪⋃ j,range (H.γ j))
    rw [GeneralMultibrot.FiniteHullBoundary.frontier_finite_disk_arc_hull H.C
      (fun j=>range (H.γ j)) (fun k=>(H.disk_compact k).isClosed) H.disjoint
      (fun j=>(isCompact_range (H.arcCont j)).isClosed)
      (fun j=>GeneralMultibrot.FiniteHullBoundary.simple_arc_interior_empty (H.arcCont j) (H.arcInj j)) H.arcAvoid]
    exact Or.inl (mem_iUnion.mpr ⟨i,hz⟩)
  have hdistinct : H.disk i (1:ℂ)≠H.disk i (-1) := fun h=>by
    have he := (H.disk i).injective h
    norm_num at he
  obtain ⟨z,hz,hzx⟩ : ∃ z∈frontier (H.C i),z≠x := by
    by_cases h : H.disk i (1:ℂ)=x
    · refine ⟨H.disk i (-1),?_,fun he=>hdistinct (h.trans he.symm)⟩
      rw [he]
      exact ⟨-1,by simp,rfl⟩
    · refine ⟨H.disk i 1,?_,h⟩
      rw [he]
      exact ⟨1,by simp,rfl⟩
  obtain ⟨θ,ht⟩ := X.boundary_onto z (hP z hz)
  refine ⟨θ,?_,?_⟩
  · change X.Ψ (0,θ)∈H.C i
    rw [ht]
    exact frontier_subset_closure.trans (H.disk_compact i).isClosed.closure_eq.subset hz
  · rw [ht]
    exact hzx


/-- Kahn's actual backward access step at a marked disk. Finite unwanted
contacts, the safe exterior angle, physical lower collar, genuine
exterior covering, and polynomial lifting are all derived. The remaining
inputs are actual finite disk/connector incidence, the local inverse-sheet
condition, and dynamical phase invariance. -/
theorem backward_access_actual_with_branch {ι κ : Type*} [Finite ι] [Finite κ]
    (H : FinitePhysicalHull ι κ) {i j k : ι} (hik : i≠k)
    (hBranch : LocalBranchConnected H.hull (H.C i))
    (hFinite : ∀ l,(H.C j∩range (H.γ l)).Finite)
    {d : ℕ} (hd : 2≤d) (c : ℂ) (n : ℕ)
    (hMap : MapsTo ((GeneralMultibrot.criticalIter d c)^[n]) (H.C i) (H.C j))
    (hBoundary : MapsTo ((GeneralMultibrot.criticalIter d c)^[n])
      (frontier (H.C i)) (frontier (H.C j)))
    (hIsolation : DiskLocallyIsolated ((GeneralMultibrot.criticalIter d c)^[n])
      (H.C i) (H.C j))
    (hFD : MapsTo ((GeneralMultibrot.criticalIter d c)^[n]) H.diskUnion H.diskUnion)
    (hFT : MapsTo ((GeneralMultibrot.criticalIter d c)^[n]) H.hull H.hull)
    (hBad : GeneralMultibrot.PolynomialCovering.criticalValueSet d c n⊆⋃ l,interior (H.C l))
    {γ : ℝ→ℂ} (g : VerticalArc H.diskUnion γ) (h₀ : γ 0∈H.C i)
    (havoid : ∀ t∈Ioo (0:ℝ) 1,γ t∉H.hull) :
    ∃ base lifted : HalfRay H.diskUnion, base.path halfZero∈H.C j ∧
      (∀ t : Half,0<(t:ℝ)→base.path t∉H.hull) ∧
      (∀ t : Half,(GeneralMultibrot.criticalIter d c)^[n] (lifted.path t)=base.path t) ∧
      g.toHalf.Homotopic lifted := by
  let F := (GeneralMultibrot.criticalIter d c)^[n]
  obtain ⟨X⟩ := H.actual_exterior i
  have hCD : H.C i⊆H.diskUnion := subset_iUnion H.C i
  have hLD : H.C j⊆H.diskUnion := subset_iUnion H.C j
  have hDT : H.diskUnion⊆H.hull := subset_union_left
  have hne : ∃ θ,θ∉boundaryAngles X.Ψ (H.C i) := by
    obtain ⟨z,hz,hnot⟩ := H.off_disk_boundary hik
    obtain ⟨θ,hθ⟩ := X.boundary_onto z hz
    refine ⟨θ,?_⟩
    change X.Ψ (0,θ)∉H.C i
    simpa [hθ] using hnot
  obtain ⟨x,y,θ₀,_,hLift⟩ := X.strip.lift_actual_access_to_component g h₀
    (hCD.trans hDT) havoid hne X.onto X.cover
  have hFin : (H.C i∩closure (F⁻¹'H.hull\H.C i)).Finite :=
    actual_inverse_contacts_finite H hd c n hMap hIsolation hFinite
  have hPiece : IsCompact (H.C i) ∧ IsPreconnected (H.C i) ∧ IsPreconnected (H.C i)ᶜ := by
    rw [H.diskEq]
    exact GeneralMultibrot.FiniteLeafRemainder.physical_closedDisk_full_piece (H.disk i)
  let R := GeneralMultibrot.PrimitiveExteriorSeparation.rayModel_of_actual_cover
    X.strip H.full_connected.1.isClosed X.cover X.fibers
  obtain ⟨θ,hAlign,hθSafe⟩ := corner_avoids_finite X.strip R hPiece.1 hPiece.2.1
    hPiece.2.2 (hCD.trans hDT) hBranch
    (disk_boundary_has_other_angle H i X) hne hLift.landing
    (H.C i∩closure (F⁻¹'H.hull\H.C i)) hFin
  have hθ : X.Ψ (0,θ)∈H.C i := hAlign right_mem_uIcc
  have hSafe : X.Ψ (0,θ)∉closure (F⁻¹'H.hull\H.C i) := fun he=>hθSafe ⟨hθ,he⟩
  have hB : X.Ψ (0,θ)∈frontier (H.C i) := by
    refine ⟨subset_closure hθ,fun he=>?_⟩
    exact (exterior_boundary_on_frontier X.strip θ).2 (interior_mono (hCD.trans hDT) he)
  have hLeaf : F (X.Ψ (0,θ))∈H.C j := hMap hθ
  have hLeafB : F (X.Ψ (0,θ))∈frontier (H.C j) := hBoundary hB
  have hLeafU : F (X.Ψ (0,θ))∈(GeneralMultibrot.PolynomialCovering.criticalValueSet d c n)ᶜ := by
    intro h
    obtain ⟨l,hl⟩ := mem_iUnion.mp (hBad h)
    by_cases hlj : j=l
    · subst l
      exact hLeafB.2 hl
    · exact (disjoint_left.1 (H.disjoint j l hlj) hLeaf (interior_subset hl))
  have hBad' : ((GeneralMultibrot.PolynomialCovering.criticalValueSet d c n)ᶜ)ᶜ⊆H.diskUnion := by
    rw [compl_compl]
    intro z hz
    obtain ⟨l,hl⟩ := mem_iUnion.mp (hBad hz)
    exact mem_iUnion.mpr ⟨l,interior_subset hl⟩
  obtain ⟨N,⟨A⟩⟩ := H.actual_collar i
  have hCont : Continuous (GeneralMultibrot.criticalIter d c) := by
    unfold GeneralMultibrot.criticalIter; fun_prop
  exact backward_access_from_safe_angle X.strip A hPiece.1.isClosed hCD hLD hDT hne
    X.onto X.cover X.fibers (hCont.iterate n) hFD hFT
    (GeneralMultibrot.PolynomialCovering.iterate_isCoveringMapOn hd c n).isCoveringMap_restrictPreimage
    hBad' g hLift hAlign hSafe hLeaf hLeafU

/-- Marked backward access with local connectedness obtained directly
from unique finite connector incidence. -/
theorem backward_access_actual_marked {ι κ : Type*} [Finite ι] [Finite κ]
    (H : FinitePhysicalHull ι κ) {i j k : ι} (hik : i≠k)
    (hEnd_i : SingleEndpointContacts H i) (hUnique_i : UniqueConnectorAt H i)
    (hEnd_j : SingleEndpointContacts H j)
    {d : ℕ} (hd : 2≤d) (c : ℂ) (n : ℕ)
    (hMap : MapsTo ((GeneralMultibrot.criticalIter d c)^[n]) (H.C i) (H.C j))
    (hBoundary : MapsTo ((GeneralMultibrot.criticalIter d c)^[n])
      (frontier (H.C i)) (frontier (H.C j)))
    (hIsolation : DiskLocallyIsolated ((GeneralMultibrot.criticalIter d c)^[n])
      (H.C i) (H.C j))
    (hFD : MapsTo ((GeneralMultibrot.criticalIter d c)^[n]) H.diskUnion H.diskUnion)
    (hFT : MapsTo ((GeneralMultibrot.criticalIter d c)^[n]) H.hull H.hull)
    (hBad : GeneralMultibrot.PolynomialCovering.criticalValueSet d c n⊆⋃ l,interior (H.C l))
    {γ : ℝ→ℂ} (g : VerticalArc H.diskUnion γ) (h₀ : γ 0∈H.C i)
    (havoid : ∀ t∈Ioo (0:ℝ) 1,γ t∉H.hull) :
    ∃ base lifted : HalfRay H.diskUnion, base.path halfZero∈H.C j ∧
      (∀ t : Half,0<(t:ℝ)→base.path t∉H.hull) ∧
      (∀ t : Half,(GeneralMultibrot.criticalIter d c)^[n] (lifted.path t)=base.path t) ∧
      g.toHalf.Homotopic lifted := by
  exact backward_access_actual_with_branch H hik
    (local_branch_from_unique_connector H i hEnd_i hUnique_i)
    (singleEndpoint_finite_contacts hEnd_j) hd c n hMap hBoundary hIsolation hFD hFT hBad g h₀ havoid

end
end GeneralMultibrot.PrimitiveMarkedContacts

/-
SPDX-License-Identifier: Apache-2.0
The no-dead-end physical spanning property of a finite contracted
hull tree, with actual connector endpoints. Derived by paths moving
strictly away from a marked disk root and actual connected pieces.
-/
module
public import GeneralMultibrot.PrimitiveAngularBoundary

@[expose] public section

open Set Filter Topology Metric Function SimpleGraph
open GeneralMultibrot.PrimitivePhysicalAccess GeneralMultibrot.PrimitiveMarkedContacts
open GeneralMultibrot.PrimitiveIncidenceOrder GeneralMultibrot.PrimitiveAngularBoundary

namespace GeneralMultibrot.PrimitivePhysicalSpan

noncomputable section

/-- Finite walk in a rooted tree, with each edge going strictly
farther from the fixed root. -/
inductive Away {V : Type*} (G : SimpleGraph V) (r : V) : V→V→Prop
  | refl (v) : Away G r v v
  | step {v w z} (h : Away G r v w) (hwz : G.Adj w z)
      (hd : G.dist r w<G.dist r z) : Away G r v z

theorem away_dist {V : Type*} {G : SimpleGraph V} {r v w : V}
    (h : Away G r v w) : G.dist r v≤G.dist r w := by
  induction h with
  | refl => exact le_rfl
  | step _ _ hd ih => exact ih.trans hd.le

/-- In a finite tree whose non-disk vertices have degree≥2, every
nonroot vertex admits an outward walk to a disk vertex. The proof
uses a maximal depth among all reachable vertices and the unique
closer parent. -/
theorem exists_away_disk {ι V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) (disk : ι↪V)
    (hNoOther : ∀ v : V,v∉range disk→2≤G.degree v)
    (r v : V) (hv : v≠r) :
    ∃ i : ι,Away G r v (disk i) ∧ disk i≠r := by
  classical
  let S := (Finset.univ : Finset V).filter fun w=>Away G r v w
  have hS : S.Nonempty := ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Away.refl _⟩⟩
  obtain ⟨w,hwS,hmax⟩ := S.exists_max_image (G.dist r) hS
  have hwA : Away G r v w := (Finset.mem_filter.mp hwS).2
  have hwPos : 0<G.dist r w := (hG.connected.pos_dist_of_ne hv.symm).trans_le (away_dist hwA)
  have hw : w≠r := fun he=>by simp [he] at hwPos
  have hwd : w∈range disk := by
    by_contra hn
    have hdg := hNoOther w hn
    obtain ⟨u,hu,hUnique⟩ := tree_parent hG r w hw
    have hsub : G.neighborFinset w⊆{u} := by
      intro y hy
      have hy' := (G.mem_neighborFinset w y).mp hy
      by_contra hyu
      have hd : G.dist r w<G.dist r y := by
        rcases hG.dist_eq_dist_add_one_of_adj r hy' with h|h
        · exact (hyu (Finset.mem_singleton.mpr (hUnique y ⟨hy',h.symm⟩))).elim
        · omega
      have hyS : y∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Away.step hwA hy' hd⟩
      exact not_lt_of_ge (hmax y hyS) hd
    have hc := Finset.card_le_card hsub
    rw [G.card_neighborFinset_eq_degree,Finset.card_singleton] at hc
    omega
  obtain ⟨i,rfl⟩ := hwd
  exact ⟨i,hwA,hw⟩

/-- Contracted physical graph model of the marked hull. Disk vertices
carry their true closed disks; other vertices are actual singleton
branch points. Each edge is represented by one of the physical
connector arcs with true endpoint membership. No degree or angular
conclusion is assumed here. -/
structure ContractedHull {ι κ V : Type*} [Finite ι] [Finite κ]
    (H : FinitePhysicalHull ι κ) (G : SimpleGraph V) where
  diskVertex : ι↪V
  piece : V→Set ℂ
  diskEq : ∀ i,piece (diskVertex i)=H.C i
  pointEq : ∀ v∉range diskVertex,∃ z : ℂ,piece v={z}
  pieceDisjoint : ∀ v w,v≠w→Disjoint (piece v) (piece w)
  src : κ→V
  dst : κ→V
  edge : ∀ j,G.Adj (src j) (dst j)
  edgeCovered : ∀ v w,G.Adj v w→
    ∃ j,(src j=v∧dst j=w)∨(src j=w∧dst j=v)
  startMem : ∀ j,H.γ j 0∈piece (src j)
  endMem : ∀ j,H.γ j 1∈piece (dst j)

namespace ContractedHull

variable {ι κ V : Type*} [Finite ι] [Finite κ] {H : FinitePhysicalHull ι κ}
variable {G : SimpleGraph V} (M : ContractedHull H G)

theorem piece_preconnected (v : V) : IsPreconnected (M.piece v) := by
  by_cases hv : v∈range M.diskVertex
  · obtain ⟨i,rfl⟩ := hv
    rw [M.diskEq]
    exact (H.disk_connected i).isPreconnected
  · obtain ⟨z,hz⟩ := M.pointEq v hv
    rw [hz]
    exact isPreconnected_singleton

theorem piece_in_hull {v : V} (hG : G.IsTree) [Nontrivial V] :
    M.piece v⊆H.hull := by
  by_cases hv : v∈range M.diskVertex
  · obtain ⟨i,rfl⟩ := hv
    rw [M.diskEq]
    exact (subset_iUnion H.C i).trans subset_union_left
  · obtain ⟨z,hz⟩ := M.pointEq v hv
    obtain ⟨w,hw⟩ := exists_ne v
    obtain ⟨path,hpath⟩ := (hG.connected v w).exists_walk_length_eq_dist
    have hpos : 0<path.length := hpath.symm ▸ hG.connected.pos_dist_of_ne hw.symm
    revert hpos
    cases path with
    | nil => simp
    | @cons _ q _ hadj path =>
      intro _
      obtain ⟨j,hj⟩ := M.edgeCovered v q hadj
      have hPoint : z∈range (H.γ j) := by
        rcases hj with ⟨hs,_⟩|⟨_,ht⟩
        · have he := M.startMem j
          rw [hs,hz] at he
          exact mem_range.mpr ⟨0,mem_singleton_iff.mp he⟩
        · have he := M.endMem j
          rw [ht,hz] at he
          exact mem_range.mpr ⟨1,mem_singleton_iff.mp he⟩
      rw [hz]
      exact singleton_subset_iff.mpr (Or.inr (mem_iUnion.mpr ⟨j,hPoint⟩))

/-- If a connector meets a disk at a physical endpoint, that endpoint
belongs to the actual corresponding disk vertex (other vertex pieces
are disjoint). This derives physical disk/connector incidence from
endpoint membership and the genuine disjoint vertex pieces. -/
theorem disk_contact_endpoint (hEnd : ∀ i,SingleEndpointContacts H i)
    {i : ι} {j : κ} {x : ℂ} (hx : x∈H.C i∩range (H.γ j)) :
    (x=H.γ j 0 ∧ M.src j=M.diskVertex i)∨
      (x=H.γ j 1 ∧ M.dst j=M.diskVertex i) := by
  obtain ⟨t,ht,he⟩ := hEnd i j ⟨x,hx⟩
  have hEq := mem_singleton_iff.mp (he ▸ hx)
  rcases ht with rfl|rfl
  · refine Or.inl ⟨hEq,?_⟩
    by_contra hn
    exact disjoint_left.mp (M.pieceDisjoint _ _ hn) (M.startMem j)
      (by rw [M.diskEq,←hEq];exact hx.1)
  · refine Or.inr ⟨hEq,?_⟩
    by_contra hn
    exact disjoint_left.mp (M.pieceDisjoint _ _ hn) (M.endMem j)
      (by rw [M.diskEq,←hEq];exact hx.1)

/-- The full physical connector between two nonroot vertices avoids
the given root disk, even if its endpoints are on other disks. -/
theorem connector_avoids_disk (hEnd : ∀ i,SingleEndpointContacts H i)
    {i : ι} {j : κ} (hs : M.src j≠M.diskVertex i) (ht : M.dst j≠M.diskVertex i) :
    range (H.γ j)⊆H.hull\H.C i := by
  intro x hx
  refine ⟨Or.inr (mem_iUnion.mpr ⟨j,hx⟩),?_⟩
  intro hn
  exact (M.disk_contact_endpoint hEnd ⟨hn,hx⟩).elim (fun he=>hs he.2) (fun he=>ht he.2)

/-- A vertex other than the root disk has its whole physical piece
in the deleted-disk hull. -/
theorem piece_avoids_disk (hG : G.IsTree) [Nontrivial V] {i : ι} {v : V}
    (hv : v≠M.diskVertex i) : M.piece v⊆H.hull\H.C i := by
  intro x hx
  refine ⟨M.piece_in_hull hG hx,?_⟩
  intro hn
  exact disjoint_left.mp (M.pieceDisjoint _ _ hv) hx (by rw [M.diskEq];exact hn)


/-- Link a point on a connector to its source endpoint and the entire
source vertex piece, avoiding the chosen disk if that endpoint is
not on the root disk. Only the initial partial connector is used. -/
theorem initial_link_src (hG : G.IsTree) [Nontrivial V]
    (hEnd : ∀ i,SingleEndpointContacts H i) {i : ι} {j : κ} {t : unitInterval}
    (ht : H.γ j t∉H.C i) (hs : M.src j≠M.diskVertex i) :
    ∃ S : Set ℂ,IsPreconnected S ∧ S⊆H.hull\H.C i ∧
      H.γ j t∈S ∧ M.piece (M.src j)⊆S := by
  let A := H.γ j '' Icc (0:unitInterval) t
  have hA : IsPreconnected A := isPreconnected_Icc.image _ (H.arcCont j).continuousOn
  have hAS : A⊆H.hull\H.C i := by
    rintro _ ⟨u,hu,rfl⟩
    refine ⟨Or.inr (mem_iUnion.mpr ⟨j,mem_range_self u⟩),?_⟩
    intro h
    rcases M.disk_contact_endpoint hEnd ⟨h,mem_range_self u⟩ with h0|h1
    · exact hs h0.2
    · have hu1 : u=1 := H.arcInj j h1.1
      have ht1 : t=1 := le_antisymm (by exact t.property.2)
        (by simpa [hu1] using hu.2)
      exact ht (by rw [ht1,←hu1];exact h)
  have hA0 : H.γ j 0∈A := mem_image_of_mem _ ⟨le_rfl,by exact t.property.1⟩
  have hAt : H.γ j t∈A := mem_image_of_mem _ ⟨by exact t.property.1,le_rfl⟩
  exact ⟨A∪M.piece (M.src j),hA.union _ hA0 (M.startMem j) (M.piece_preconnected _),
    union_subset hAS (M.piece_avoids_disk hG hs),Or.inl hAt,subset_union_right⟩

/-- Link a point on a connector to its terminal endpoint and the
entire terminal vertex piece, using only the terminal partial arc. -/
theorem initial_link_dst (hG : G.IsTree) [Nontrivial V]
    (hEnd : ∀ i,SingleEndpointContacts H i) {i : ι} {j : κ} {t : unitInterval}
    (ht : H.γ j t∉H.C i) (hs : M.dst j≠M.diskVertex i) :
    ∃ S : Set ℂ,IsPreconnected S ∧ S⊆H.hull\H.C i ∧
      H.γ j t∈S ∧ M.piece (M.dst j)⊆S := by
  let A := H.γ j '' Icc t (1:unitInterval)
  have hA : IsPreconnected A := isPreconnected_Icc.image _ (H.arcCont j).continuousOn
  have hAS : A⊆H.hull\H.C i := by
    rintro _ ⟨u,hu,rfl⟩
    refine ⟨Or.inr (mem_iUnion.mpr ⟨j,mem_range_self u⟩),?_⟩
    intro h
    rcases M.disk_contact_endpoint hEnd ⟨h,mem_range_self u⟩ with h0|h1
    · have hu0 : u=0 := H.arcInj j h0.1
      have ht0 : t=0 := le_antisymm (by simpa [hu0] using hu.1) (by exact t.property.1)
      exact ht (by rw [ht0,←hu0];exact h)
    · exact hs h1.2
  have hA1 : H.γ j 1∈A := mem_image_of_mem _ ⟨by exact t.property.2,le_rfl⟩
  have hAt : H.γ j t∈A := mem_image_of_mem _ ⟨le_rfl,by exact t.property.2⟩
  exact ⟨A∪M.piece (M.dst j),hA.union _ hA1 (M.endMem j) (M.piece_preconnected _),
    union_subset hAS (M.piece_avoids_disk hG hs),Or.inl hAt,subset_union_right⟩

/-- Extend a physical connected link along an actual outward graph
walk, using full connector arcs and actual vertex pieces. No visited
piece hits the removed root disk. -/
theorem extend_away_link (hG : G.IsTree) [Nontrivial V]
    (hEnd : ∀ i,SingleEndpointContacts H i) {i : ι} {v w : V}
    (hv : v≠M.diskVertex i) {q : ℂ} {S : Set ℂ}
    (hS : IsPreconnected S) (hSub : S⊆H.hull\H.C i) (hq : q∈S)
    (hPiece : M.piece v⊆S) (hWalk : Away G (M.diskVertex i) v w) :
    ∃ R : Set ℂ,IsPreconnected R ∧ R⊆H.hull\H.C i ∧ q∈R ∧ M.piece w⊆R := by
  induction hWalk with
  | refl => exact ⟨S,hS,hSub,hq,hPiece⟩
  | @step a b hw hab hd ih =>
    obtain ⟨R,hRc,hRsub,hRq,hRp⟩ := ih
    have hda : 0<G.dist (M.diskVertex i) a :=
      (hG.connected.pos_dist_of_ne hv.symm).trans_le (away_dist hw)
    have hdb := hda.trans hd
    have ha : a≠M.diskVertex i := fun he=>by simp [he] at hda
    have hb : b≠M.diskVertex i := fun he=>by simp [he] at hdb
    obtain ⟨j,hj⟩ := M.edgeCovered a b hab
    have hγc : IsPreconnected (range (H.γ j)) := isPreconnected_range (H.arcCont j)
    rcases hj with ⟨hs,ht⟩|⟨hs,ht⟩
    · have hγsub := M.connector_avoids_disk hEnd (by rwa [hs]) (by rwa [ht])
      have hR0 : H.γ j 0∈R := hRp (hs ▸ M.startMem j)
      have hP1 : H.γ j 1∈M.piece b := ht ▸ M.endMem j
      exact ⟨R∪range (H.γ j)∪M.piece b,
        (hRc.union _ hR0 (mem_range_self _) hγc).union _ (Or.inr (mem_range_self _)) hP1
          (M.piece_preconnected b),
        union_subset (union_subset hRsub hγsub) (M.piece_avoids_disk hG hb),Or.inl (Or.inl hRq),subset_union_right⟩
    · have hγsub := M.connector_avoids_disk hEnd (by rwa [hs]) (by rwa [ht])
      have hR1 : H.γ j 1∈R := hRp (ht ▸ M.endMem j)
      have hP0 : H.γ j 0∈M.piece b := hs ▸ M.startMem j
      exact ⟨R∪range (H.γ j)∪M.piece b,
        (hRc.union _ hR1 (mem_range_self _) hγc).union _ (Or.inr (mem_range_self _)) hP0
          (M.piece_preconnected b),
        union_subset (union_subset hRsub hγsub) (M.piece_avoids_disk hG hb),Or.inl (Or.inl hRq),subset_union_right⟩

/-- Every marked disk boundary lies on the true finite hull frontier,
not silently on the Julia boundary by a circular LC argument. -/
theorem disk_frontier_in_hull_frontier (i : ι) : frontier (H.C i)⊆frontier H.hull := by
  intro x hx
  change x∈frontier ((⋃ k,H.C k)∪⋃ j,range (H.γ j))
  rw [GeneralMultibrot.FiniteHullBoundary.frontier_finite_disk_arc_hull H.C
    (fun j=>range (H.γ j)) (fun k=>(H.disk_compact k).isClosed) H.disjoint
    (fun j=>(isCompact_range (H.arcCont j)).isClosed)
    (fun j=>GeneralMultibrot.FiniteHullBoundary.simple_arc_interior_empty (H.arcCont j) (H.arcInj j))
    H.arcAvoid]
  exact Or.inl (mem_iUnion.mpr ⟨i,hx⟩)

/-- The no-dead-end physical span is now derived from the same
actual contracted tree whose non-disk nodes are not leaves, and
whose edges are genuine connectors with actual endpoint membership.
For each chosen disk and each offdisk hull point, a connected
physical link avoiding that disk reaches a different disk frontier. -/
theorem no_dead_end (hG : G.IsTree) [Fintype V] [Nontrivial V] [DecidableRel G.Adj]
    (hNoOther : ∀ v : V,v∉range M.diskVertex→2≤G.degree v)
    (hEnd : ∀ i,SingleEndpointContacts H i) : NoDeadEnd H := by
  intro i q hq
  have hqi : q∉H.C i := fun h=>hq.2 (mem_iUnion.mpr ⟨i,h⟩)
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hq.1.resolve_left hq.2)
  obtain ⟨t,ht⟩ := hj
  have hqt : H.γ j t∉H.C i := ht.symm ▸ hqi
  have hStart : ∃ v : V,v≠M.diskVertex i ∧ ∃ S : Set ℂ,IsPreconnected S ∧
      S⊆H.hull\H.C i ∧ q∈S ∧ M.piece v⊆S := by
    rcases hG.dist_eq_dist_add_one_of_adj (M.diskVertex i) (M.edge j) with h|h
    · have hs : M.src j≠M.diskVertex i := fun he=>by rw [he,dist_self] at h;omega
      obtain ⟨S,hSc,hSsub,hSq,hSp⟩ := M.initial_link_src hG hEnd hqt hs
      exact ⟨M.src j,hs,S,hSc,hSsub,ht ▸ hSq,hSp⟩
    · have he : M.dst j≠M.diskVertex i := fun he=>by rw [he,dist_self] at h;omega
      obtain ⟨S,hSc,hSsub,hSq,hSp⟩ := M.initial_link_dst hG hEnd hqt he
      exact ⟨M.dst j,he,S,hSc,hSsub,ht ▸ hSq,hSp⟩
  obtain ⟨v,hv,S,hSc,hSsub,hSq,hSp⟩ := hStart
  obtain ⟨k,hw,hk⟩ := exists_away_disk hG M.diskVertex hNoOther (M.diskVertex i) v hv
  obtain ⟨R,hRc,hRsub,hRq,hRpiece⟩ := M.extend_away_link hG hEnd hv hSc hSsub hSq hSp hw
  have hki : k≠i := fun he=>hk (he ▸ rfl)
  let y := H.disk k (1:ℂ)
  have hy : y∈frontier (H.C k) := by
    rw [H.diskEq,←(H.disk k).image_frontier,frontier_closedBall _ one_ne_zero]
    exact ⟨1,by simp,rfl⟩
  have hyC : y∈H.C k := (H.disk_compact k).isClosed.frontier_subset hy
  have hyi : y∉H.C i := fun he=>disjoint_left.mp (H.disjoint k i hki) hyC he
  exact ⟨y,⟨⟨disk_frontier_in_hull_frontier (H:=H) k hy,mem_iUnion.mpr ⟨k,hyC⟩⟩,hyi⟩,
    R,hRc,hRsub,hRq,hRpiece (by rw [M.diskEq];exact hyC)⟩


/-- The genuine finite angular boundary of actual marked disks, in
one full turn of the true exterior uniformization, follows from the
physical contracted incidence tree and no nondisk leaf condition.
There is no separate angular or no-dead-end assumption. -/
theorem finite_angles_of_contracted_hull (hG : G.IsTree) [Fintype V] [Nontrivial V] [DecidableRel G.Adj]
    (hNoOther : ∀ v : V,v∉range M.diskVertex→2≤G.degree v)
    (hEnd : ∀ i,SingleEndpointContacts H i)
    (X : GeneralMultibrot.PrimitiveHullExterior.ActualHullExterior H.hull) :
    (frontier (GeneralMultibrot.PrimitiveExteriorAccess.boundaryAngles X.Ψ H.diskUnion)∩Icc (0:ℝ) 1).Finite :=
  finite_boundary_angles H X (M.no_dead_end hG hNoOther hEnd) hEnd

end ContractedHull
end
end GeneralMultibrot.PrimitivePhysicalSpan

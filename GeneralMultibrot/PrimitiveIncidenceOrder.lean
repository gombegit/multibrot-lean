/-
SPDX-License-Identifier: Apache-2.0
Construction of the marked physical gluing order from the finite
piece/contact-point incidence tree, with true singleton attachments.
No order or contact-path uniqueness is assumed as a separate input.
-/
module
public import GeneralMultibrot.PrimitiveConnectorBranch
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

open Set Function Metric SimpleGraph
open GeneralMultibrot.PrimitivePhysicalAccess
open GeneralMultibrot.FiniteLeafRemainder
open GeneralMultibrot.PrimitiveConnectorBranch

namespace GeneralMultibrot.PrimitiveIncidenceOrder

noncomputable section

/-- Every nonroot vertex of a tree has one and only one adjacent
vertex closer to the root. This uses the true graph distance and
unique simple path, not a chosen orientation. -/
theorem tree_parent {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (r v : V) (hv : v≠r) :
    ∃! w,G.Adj v w ∧ G.dist r w+1=G.dist r v := by
  obtain ⟨p,hp⟩ := (hG.connected v r).exists_walk_length_eq_dist
  revert hp
  cases p with
  | nil => exact (hv rfl).elim
  | @cons _ w _ hadj q =>
    intro hp
    have hq : q.length+1=G.dist v r := by simpa [Nat.add_comm] using hp
    have hclose : G.dist r w+1=G.dist r v := by
      have h1 := G.dist_le q
      rw [show G.dist w r=G.dist r w from G.dist_comm] at h1
      rw [show G.dist v r=G.dist r v from G.dist_comm] at hq
      have h2 := hG.dist_eq_dist_add_one_of_adj r hadj
      omega
    refine ⟨w,⟨hadj,hclose⟩,?_⟩
    intro w' hw'
    obtain ⟨q',hq'⟩ := (hG.connected w' r).exists_walk_length_eq_dist
    have hq'' : (Walk.cons hw'.1 q').length=G.dist v r := by
      rw [Walk.length_cons,hq',show G.dist w' r=G.dist r w' from G.dist_comm,
        show G.dist v r=G.dist r v from G.dist_comm]
      omega
    have hpath : (Walk.cons hadj q).IsPath := (Walk.cons hadj q).isPath_of_length_eq_dist hp
    have hpath' : (Walk.cons hw'.1 q').IsPath := (Walk.cons hw'.1 q').isPath_of_length_eq_dist hq''
    have hEq : Walk.cons hw'.1 q'=Walk.cons hadj q := by
      exact Subtype.mk.inj ((hG.isAcyclic.subsingleton_path v r).elim ⟨_,hpath'⟩ ⟨_,hpath⟩)
    simpa only [Walk.snd_cons] using congrArg Walk.snd hEq

/-- Every finite family can be enumerated by nondecreasing values
of an arbitrary natural-valued depth map, with no duplicate labels.
Ties are resolved by the canonical finite enumeration. -/
theorem finite_depth_order {α : Type*} [Fintype α] (depth : α→ℕ) :
    ∃ N : ℕ,∃ e : Fin N≃α,∀ a b : Fin N,a.val≤b.val→depth (e a)≤depth (e b) := by
  classical
  let key : α→(ℕ×ₗFin (Fintype.card α)) := fun a=>toLex (depth a,Fintype.equivFin α a)
  have hKey : Injective key := by
    intro a b he
    exact (Fintype.equivFin α).injective (congrArg (fun x=> (ofLex x).2) he)
  let : LinearOrder α := LinearOrder.lift' key hKey
  let L := (Finset.univ : Finset α).sort (·≤·)
  have hL : ∀ a : α,a∈L := by intro a; simp [L]
  let e := List.Nodup.getEquivOfForallMemList L (Finset.sort_nodup _ _) hL
  refine ⟨L.length,e,fun a b hab=>?_⟩
  have hp : L.Pairwise (·≤·) := Finset.pairwise_sort _ _
  have h := hp.rel_get_of_le (show a≤b from hab)
  change key (e a)≤key (e b) at h
  exact (Prod.Lex.toLex_le_toLex'.mp h).1


/-- Physical incidence data: a genuine finite tree whose piece
vertices carry their actual planar compacta, and point vertices
record every physical piece intersection. The graph's bipartite
adjacency is exactly physical contact membership, not a presumed
gluing order. -/
structure PointIncidence {σ P : Type*} (A : σ→Set ℂ) (z : P→ℂ) where
  G : SimpleGraph (σ⊕P)
  tree : G.IsTree
  adj_left (a b : σ) : ¬ G.Adj (Sum.inl a) (Sum.inl b)
  adj_right (x y : P) : ¬ G.Adj (Sum.inr x) (Sum.inr y)
  adj_iff (a : σ) (x : P) : G.Adj (Sum.inl a) (Sum.inr x) ↔ z x∈A a
  all_contacts : ∀ a b : σ,a≠b→∀ w∈A a∩A b,∃ x : P,z x=w

namespace PointIncidence

variable {σ P : Type*} {A : σ→Set ℂ} {z : P→ℂ}
variable (I : PointIncidence A z)

/-- A nonroot piece has one actual predecessor contact point.
Every other distinct piece of no greater depth can intersect the
piece only at that point. A piece of strictly smaller depth actually
contains that contact point. -/
theorem depth_attachment (r a : σ) (hra : a≠r) :
    ∃ x : P,(z x∈A a) ∧
      (∃ b : σ,I.G.dist (Sum.inl r) (Sum.inl b)<I.G.dist (Sum.inl r) (Sum.inl a) ∧ z x∈A b) ∧
      ∀ b : σ,b≠a→I.G.dist (Sum.inl r) (Sum.inl b)≤I.G.dist (Sum.inl r) (Sum.inl a)→
        A a∩A b⊆{z x} := by
  have ha : (Sum.inl a:σ⊕P)≠Sum.inl r := fun h=>hra (Sum.inl.inj h)
  obtain ⟨v,hv,hUnique⟩ := tree_parent I.tree (Sum.inl r) (Sum.inl a) ha
  rcases v with v|x
  · exact (I.adj_left a v hv.1).elim
  have hx : z x∈A a := (I.adj_iff a x).mp hv.1
  obtain ⟨w,hw,_⟩ := tree_parent I.tree (Sum.inl r) (Sum.inr x) (by simp)
  rcases w with b|y
  · refine ⟨x,hx,⟨b,by omega,(I.adj_iff b x).mp hw.1.symm⟩,?_⟩
    intro b' hb' hb'd w' hw'
    obtain ⟨y,hy⟩ := I.all_contacts a b' hb'.symm w' hw'
    have hay := (I.adj_iff a y).mpr (hy.symm ▸ hw'.1)
    have hby := (I.adj_iff b' y).mpr (hy.symm ▸ hw'.2)
    have he : y=x := by
      rcases I.tree.dist_eq_dist_add_one_of_adj (Sum.inl r) hay with h|h
      · have hev := hUnique (Sum.inr y) ⟨hay,h.symm⟩
        exact Sum.inr.inj hev
      · rcases I.tree.dist_eq_dist_add_one_of_adj (Sum.inl r) hby with h'|h'
        · omega
        · have ⟨w,_,hu⟩ := tree_parent I.tree (Sum.inl r) (Sum.inr y) (by simp)
          have he1 := hu (Sum.inl a) ⟨hay.symm,h.symm⟩
          have he2 := hu (Sum.inl b') ⟨hby.symm,h'.symm⟩
          exact (hb' (Sum.inl.inj (he2.trans he1.symm))).elim
    exact mem_singleton_iff.mpr (hy.symm.trans (congrArg z he))
  · exact (I.adj_right x y hw.1).elim

include I in
/-- Construct an actual finite gluing-order family from the physical
incidence tree. Every added piece attaches to previous union in
exactly one point and every label occupies a unique position. -/
theorem exists_gluing_order [Fintype σ] (r : σ) :
    ∃ N : ℕ,∃ e : Fin N≃σ,∃ ordered : ℕ→Set ℂ,
      (∀ n : Fin N,ordered n=A (e n)) ∧
      initialPieces ordered N=⋃ a,A a ∧
      ∀ n<N,0<n→∃ w : ℂ,initialPieces ordered n∩ordered n={w} := by
  classical
  obtain ⟨N,e,he⟩ := finite_depth_order (fun a : σ=>I.G.dist (Sum.inl r) (Sum.inl a))
  let ordered := fun n : ℕ=>if hn : n<N then A (e ⟨n,hn⟩) else ∅
  have hOrd (n : Fin N) : ordered n=A (e n) := by simp [ordered,n.isLt]
  refine ⟨N,e,ordered,hOrd,?_ ,?_⟩
  · ext w; constructor
    · intro hw
      obtain ⟨n,hn,hnw⟩ := mem_iUnion₂.mp hw
      let ni : Fin N := ⟨n,Finset.mem_range.mp hn⟩
      exact mem_iUnion.mpr ⟨e ni,(hOrd ni) ▸ hnw⟩
    · intro hw
      obtain ⟨a,ha⟩ := mem_iUnion.mp hw
      let n := e.symm a
      exact mem_iUnion₂.mpr ⟨n,Finset.mem_range.mpr n.isLt,(hOrd n).symm ▸ (show w∈A (e n) by simpa [n] using ha)⟩
  · intro n hn hn0
    let ni : Fin N := ⟨n,hn⟩
    let a := e ni
    have hNe : a≠r := by
      intro h
      let b : Fin N := ⟨0,by omega⟩
      have hle := he b ni (by exact Nat.zero_le n)
      change I.G.dist (Sum.inl r) (Sum.inl (e b))≤I.G.dist (Sum.inl r) (Sum.inl a) at hle
      rw [h,SimpleGraph.dist_self] at hle
      have hebr : e b=r := Sum.inl.inj ((I.tree.connected.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hle)).symm)
      have hbni : b=ni := e.injective (hebr.trans h.symm)
      have he0 : 0=n := congrArg Fin.val hbni
      omega
    obtain ⟨x,hxa,⟨b,hbd,hxb⟩,hUnique⟩ := I.depth_attachment r a hNe
    let bi := e.symm b
    have hbi : bi.val<n := by
      by_contra! h
      have h' := he ni bi h
      change I.G.dist (Sum.inl r) (Sum.inl a)≤I.G.dist (Sum.inl r) (Sum.inl (e bi)) at h'
      rw [show e bi=b from e.apply_symm_apply b] at h'
      omega
    refine ⟨z x,?_⟩
    ext w; constructor
    · rintro ⟨hwPrev,hwA⟩
      obtain ⟨m,hm,hmw⟩ := mem_iUnion₂.mp hwPrev
      have hm' := Finset.mem_range.mp hm
      let mi : Fin N := ⟨m,by omega⟩
      have hma : e mi≠a := fun hh=>by
        have heq := e.injective hh
        have hv := congrArg Fin.val heq
        change m=n at hv
        omega
      have hmd := he mi ni (by exact hm'.le)
      exact hUnique (e mi) hma hmd ⟨(hOrd ni) ▸ hwA,(hOrd mi) ▸ hmw⟩
    · intro hw
      have hw' := mem_singleton_iff.mp hw
      subst w
      refine ⟨mem_iUnion₂.mpr ⟨bi,Finset.mem_range.mpr hbi,?_⟩,(hOrd ni).symm ▸ hxa⟩
      exact (hOrd bi).symm ▸ (show z x∈A (e bi) by simpa [bi] using hxb)

end PointIncidence

/-- Construct the exact finite physical hull used in actual access
exhaustion directly from actual pieces and their genuine incidence
tree. Neither the gluing ordering nor the connector ranks are input. -/
theorem finite_physical_hull_from_incidence {ι κ P : Type*}
    [Fintype ι] [Fintype κ] [Nonempty ι]
    (C : ι→Set ℂ) (disk : ι→(ℂ≃ₜℂ))
    (diskEq : ∀ i,C i=disk i '' closedBall 0 1)
    (hDisj : ∀ i j,i≠j→Disjoint (C i) (C j))
    (γ : κ→unitInterval→ℂ) (hCont : ∀ j,Continuous (γ j))
    (hInj : ∀ j,Injective (γ j))
    (hAvoid : ∀ i j,Disjoint (interior (C i)) (range (γ j)))
    {z : P→ℂ} (I : PointIncidence (Sum.elim C (fun j=>range (γ j))) z) :
    ∃ H : FinitePhysicalHull ι κ,
      (∀ i,H.C i=C i) ∧ (∀ j,H.γ j=γ j) ∧
      ∃ rank : κ↪ℕ,∀ a,rank a<H.N ∧ H.ordered (rank a)=range (H.γ a) := by
  classical
  let A : ι⊕κ→Set ℂ := Sum.elim C (fun j=>range (γ j))
  obtain ⟨N,e,ordered,hOrd,hEq,hAttach⟩ := I.exists_gluing_order (Sum.inl (Classical.choice ‹Nonempty ι›))
  have hEq' : initialPieces ordered N=(⋃ i,C i)∪⋃ j,range (γ j) := by
    rw [hEq]
    ext w; constructor
    · intro hw
      obtain ⟨i,hi⟩ := mem_iUnion.mp hw
      rcases i with i|j
      · exact Or.inl (mem_iUnion.mpr ⟨i,hi⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨j,hi⟩)
    · intro hw
      rcases hw with h|h
      · obtain ⟨i,hi⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨Sum.inl i,hi⟩
      · obtain ⟨j,hj⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨Sum.inr j,hj⟩
  have hPiece : ∀ n<N,(∃ i,ordered n=C i)∨∃ j,ordered n=range (γ j) := by
    intro n hn
    have h := hOrd ⟨n,hn⟩
    rcases he : e ⟨n,hn⟩ with i|j
    · exact Or.inl ⟨i,by simpa only [he,Sum.elim_inl] using h⟩
    · exact Or.inr ⟨j,by simpa only [he,Sum.elim_inr] using h⟩
  let H : FinitePhysicalHull ι κ := ⟨C,disk,diskEq,hDisj,γ,hCont,hInj,hAvoid,ordered,N,hEq',hPiece,hAttach⟩
  let rank : κ↪ℕ := ⟨fun j=>(e.symm (Sum.inr j)).val,fun a b hab=>Sum.inr.inj
    (e.symm.injective (Fin.ext hab))⟩
  refine ⟨H,fun _=>rfl,fun _=>rfl,rank,fun j=>⟨(e.symm (Sum.inr j)).isLt,?_⟩⟩
  exact (hOrd (e.symm (Sum.inr j))).trans (by rw [e.apply_symm_apply];rfl)


/-- A genuine finite contracted primitive incidence tree has a
physical one-connector disk leaf if nondisk vertices are not leaves
and degree is actual connector incidence. This gives the actual
physical endpoint (0 or 1) and rules out every other connector. -/
theorem exists_physical_leaf_endpoint {ι κ V : Type*} [Finite ι] [Fintype κ]
    [Fintype V] [Nontrivial V] (H : FinitePhysicalHull ι κ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTree : G.IsTree)
    (diskVertex : ι↪V)
    (hDegree : ∀ i,∃ s : Finset κ,s.card=G.degree (diskVertex i) ∧
      ∀ j,j∈s ↔ (H.C i∩range (H.γ j)).Nonempty)
    (hNoOther : ∀ v : V,v∉range diskVertex→2≤G.degree v)
    (hEndpoints : ∀ i,GeneralMultibrot.PrimitiveMarkedContacts.SingleEndpointContacts H i) :
    ∃ i j,∃ t : unitInterval,(t=0∨t=1) ∧
      H.C i∩range (H.γ j)={H.γ j t} ∧
      ∀ k,k≠j→Disjoint (H.C i) (range (H.γ k)) := by
  classical
  obtain ⟨v,hv⟩ := hTree.exists_vert_degree_one_of_nontrivial
  have hvd : v∈range diskVertex := by
    by_contra h
    have h2 := hNoOther v h
    omega
  obtain ⟨i,rfl⟩ := hvd
  obtain ⟨s,hs,hMem⟩ := hDegree i
  rw [hv] at hs
  obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp hs
  obtain ⟨t,ht,hAttach⟩ := hEndpoints i j ((hMem j).mp (Finset.mem_singleton_self j))
  refine ⟨i,j,t,ht,hAttach,?_⟩
  intro k hk
  exact disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp (fun h=>hk
    (Finset.mem_singleton.mp ((hMem k).mpr h))))


open GeneralMultibrot.PrimitiveMarkedContacts

/-- Reorient the single marked leaf connector if needed, without
altering any disk, any connector range, the actual physical hull,
or the gluing order and ranks. Endpoint-only contact of every disk
is preserved. -/
theorem orient_physical_leaf {ι κ : Type*} [Finite ι] [Finite κ]
    (H : FinitePhysicalHull ι κ) (leaf : ι) (j₀ : κ)
    {t : unitInterval} (ht : t=0∨t=1)
    (hAttach : H.C leaf∩range (H.γ j₀)={H.γ j₀ t})
    (hOther : ∀ j,j≠j₀→Disjoint (H.C leaf) (range (H.γ j)))
    (hEnd : ∀ i,SingleEndpointContacts H i)
    (rank : κ↪ℕ) (hRank : ∀ a,rank a<H.N ∧ H.ordered (rank a)=range (H.γ a)) :
    ∃ H' : FinitePhysicalHull ι κ,
      H'.C=H.C ∧ (∀ j,range (H'.γ j)=range (H.γ j)) ∧
      H'.diskUnion=H.diskUnion ∧ H'.hull=H.hull ∧
      H'.C leaf∩range (H'.γ j₀)={H'.γ j₀ 0} ∧
      (∀ j,j≠j₀→Disjoint (H'.C leaf) (range (H'.γ j))) ∧
      (∀ i,SingleEndpointContacts H' i) ∧
      (∀ a,rank a<H'.N ∧ H'.ordered (rank a)=range (H'.γ a)) := by
  classical
  rcases ht with rfl|rfl
  · exact ⟨H,rfl,fun _=>rfl,rfl,rfl,hAttach,hOther,hEnd,hRank⟩
  let γ := fun j=>if j=j₀ then H.γ j∘unitInterval.symm else H.γ j
  have hRange (j : κ) : range (γ j)=range (H.γ j) := by
    by_cases h : j=j₀
    · simp [γ,h,range_comp,unitInterval.symm_bijective.surjective.range_eq]
    · simp [γ,h]
  have hCont (j : κ) : Continuous (γ j) := by
    by_cases h : j=j₀
    · simpa [γ,h] using (H.arcCont j).comp unitInterval.continuous_symm
    · simpa [γ,h] using H.arcCont j
  have hInj (j : κ) : Injective (γ j) := by
    by_cases h : j=j₀
    · simpa [γ,h] using (H.arcInj j).comp unitInterval.symm_bijective.injective
    · simpa [γ,h] using H.arcInj j
  have hAvoid (i : ι) (j : κ) : Disjoint (interior (H.C i)) (range (γ j)) := by rw [hRange];exact H.arcAvoid i j
  have hEq : initialPieces H.ordered H.N=(⋃ i,H.C i)∪⋃ j,range (γ j) := by
    simp_rw [hRange]
    exact H.orderedEq
  have hPiece : ∀ n<H.N,(∃ i,H.ordered n=H.C i)∨∃ j,H.ordered n=range (γ j) := by
    simp_rw [hRange]
    exact H.orderedPiece
  let H' : FinitePhysicalHull ι κ :=
    ⟨H.C,H.disk,H.diskEq,H.disjoint,γ,hCont,hInj,hAvoid,H.ordered,H.N,hEq,hPiece,H.attach⟩
  have hHull : H'.hull=H.hull := by
    change H.diskUnion∪(⋃ j,range (γ j))=H.hull
    simp_rw [hRange]
    rfl
  have hAttach' : H'.C leaf∩range (H'.γ j₀)={H'.γ j₀ 0} := by
    change H.C leaf∩range (γ j₀)={γ j₀ 0}
    rw [hRange]
    simpa [γ] using hAttach
  have hOther' : ∀ j,j≠j₀→Disjoint (H'.C leaf) (range (H'.γ j)) := by
    intro j h
    change Disjoint (H.C leaf) (range (γ j))
    rw [hRange]
    exact hOther j h
  have hEnd' : ∀ i,SingleEndpointContacts H' i := by
    intro i j hj
    change (H.C i∩range (γ j)).Nonempty at hj
    rw [hRange] at hj
    obtain ⟨u,hu,hEq⟩ := hEnd i j hj
    by_cases h : j=j₀
    · refine ⟨unitInterval.symm u,?_,?_⟩
      · rcases hu with rfl|rfl <;> simp
      · change H.C i∩range (γ j)={γ j (unitInterval.symm u)}
        rw [hRange]
        simpa [γ,h] using hEq
    · refine ⟨u,hu,?_⟩
      change H.C i∩range (γ j)={γ j u}
      rw [hRange]
      simpa [γ,h] using hEq
  refine ⟨H',rfl,hRange,rfl,hHull,hAttach',hOther',hEnd',fun a=>⟨(hRank a).1,?_⟩⟩
  change H.ordered (rank a)=range (γ a)
  rw [hRange]
  exact (hRank a).2


open GeneralMultibrot.PrimitiveExteriorAccess GeneralMultibrot.PrimitiveAccessReach

/-- Access reach depends only on the actual obstacle set. -/
theorem transport_access_reach {F : ℂ→ℂ} {D D' : Set ℂ} (hD : D'=D)
    {γ₀ γ : ℝ→ℂ} (g₀ : VerticalArc D γ₀) (g : VerticalArc D γ)
    (g₀' : VerticalArc D' γ₀) (g' : VerticalArc D' γ)
    (h : AccessReach F D' g₀'.toHalf g'.toHalf) :
    AccessReach F D g₀.toHalf g.toHalf := by
  subst D'
  exact h


/-- Actual cut-free access exhaustion with the material leaf found
by the contracted incidence tree, rather than selected as a geometric
hypothesis. The orientation of its edge is harmlessly normalized. -/
theorem actual_access_exhaustion_from_contracted_tree {p : ℕ} [NeZero p]
    {κ V : Type*} [Fintype κ] [Fintype V] [Nontrivial V]
    (H : FinitePhysicalHull (ZMod p) κ) (hp : 2≤p)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hTree : G.IsTree)
    (diskVertex : ZMod p↪V)
    (hDegree : ∀ i,∃ s : Finset κ,s.card=G.degree (diskVertex i) ∧
      ∀ j,j∈s ↔ (H.C i∩range (H.γ j)).Nonempty)
    (hNoOther : ∀ v : V,v∉range diskVertex→2≤G.degree v)
    {d : ℕ} (hd : 2≤d) (c : ℂ)
    (hEnd : ∀ i,SingleEndpointContacts H i)
    (rank : κ↪ℕ) (hRank : ∀ a,rank a<H.N ∧ H.ordered (rank a)=range (H.γ a))
    (hMap : ∀ i : ZMod p,MapsTo (GeneralMultibrot.criticalIter d c) (H.C i) (H.C (i+1)))
    (hOnto : ∀ i : ZMod p,SurjOn (GeneralMultibrot.criticalIter d c) (H.C i) (H.C (i+1)))
    (hB : ∀ i : ZMod p,MapsTo (GeneralMultibrot.criticalIter d c)
      (frontier (H.C i)) (frontier (H.C (i+1))))
    (hFT : MapsTo (GeneralMultibrot.criticalIter d c) H.hull H.hull)
    (hFin : (range fun j=>GeneralMultibrot.criticalOrbit d c j).Finite)
    (hPO : ∀ j,GeneralMultibrot.criticalOrbit d c j∈⋃ l,interior (H.C l))
    (hJ : ∀ i,frontier (H.C i)⊆frontier (GeneralMultibrot.filledJuliaSet d c))
    {γ₀ γ : ℝ→ℂ} (g₀ : VerticalArc H.diskUnion γ₀) (g : VerticalArc H.diskUnion γ)
    (hoff : ∀ t∈Ioo (0:ℝ) 1,γ t∉H.hull) :
    AccessReach (GeneralMultibrot.criticalIter d c) H.diskUnion g₀.toHalf g.toHalf := by
  obtain ⟨leaf,j₀,t,ht,hAttach,hOther⟩ :=
    exists_physical_leaf_endpoint H G hTree diskVertex hDegree hNoOther hEnd
  obtain ⟨H',hC,hRange,hD,hH,hAttach',hOther',hEnd',hRank'⟩ :=
    orient_physical_leaf H leaf j₀ ht hAttach hOther hEnd rank hRank
  have hMap' : ∀ i : ZMod p,MapsTo (GeneralMultibrot.criticalIter d c) (H'.C i) (H'.C (i+1)) := by
    rw [hC];exact hMap
  have hOnto' : ∀ i : ZMod p,SurjOn (GeneralMultibrot.criticalIter d c) (H'.C i) (H'.C (i+1)) := by
    rw [hC];exact hOnto
  have hB' : ∀ i : ZMod p,MapsTo (GeneralMultibrot.criticalIter d c)
      (frontier (H'.C i)) (frontier (H'.C (i+1))) := by rw [hC];exact hB
  have hFT' : MapsTo (GeneralMultibrot.criticalIter d c) H'.hull H'.hull := by rw [hH];exact hFT
  have hPO' : ∀ j,GeneralMultibrot.criticalOrbit d c j∈⋃ l,interior (H'.C l) := by rw [hC];exact hPO
  have hJ' : ∀ i,frontier (H'.C i)⊆frontier (GeneralMultibrot.filledJuliaSet d c) := by rw [hC];exact hJ
  have g₀' : VerticalArc H'.diskUnion γ₀ := by rw [hD];exact g₀
  have g' : VerticalArc H'.diskUnion γ := by rw [hD];exact g
  have ho' : ∀ t∈Ioo (0:ℝ) 1,γ t∉H'.hull := by rw [hH];exact hoff
  have h := actual_access_exhaustion_from_leaf H' hp hd c leaf j₀ hAttach' hOther'
    hEnd' rank hRank' hMap' hOnto' hB' hFT' hFin hPO' hJ' g₀' g' ho'
  exact transport_access_reach hD g₀ g g₀' g' h

end
end GeneralMultibrot.PrimitiveIncidenceOrder

/-
Adapted from Kaarel Kurik, mandelbrot-mlc, MLC/Fibers.lean §§1–2,
MLC/Pseudo.lean (closure_comp, compl_comp_preconn), and the formulation
of Janiszewski in MLC/Sides.lean, pinned commit
1927e00ddc59c199d6968d699b3ab8f20c5e8296. Apache-2.0; original
LICENSE is in the accompanying reference checkout. Generalized to an
arbitrary ambient locally connected Hausdorff space and compact continuum.
-/
module

public import GeneralMultibrot.FinalTopology

@[expose] public section

/-! # Closed-cut geometry of compact continua

An actual degree-d Multibrot set must still be shown compact and connected,
and its parameter cuts must satisfy the one-point intersection and
separation hypotheses proved elsewhere. No local connectedness of M is
assumed in these proofs. In particular, finite closed-side intersections
are proved connected, not taken as an axiom or hypothesis.
-/

open Set Filter Topology

namespace GeneralMultibrot.CutTopology

variable {X : Type*} [TopologicalSpace X]

/-- A closed piece of a connected set which meets the closed rest at
one point is preconnected. -/
lemma conn_of_cut {K A B : Set X} {v : X}
    (hK : IsPreconnected K) (hA : IsClosed A) (hB : IsClosed B)
    (h : K = A ∪ B) (hv : A ∩ B = {v}) :
    IsPreconnected A := by
  have hvA : v ∈ A := (hv.symm.subset rfl).1
  have key : ∀ t t' : Set X, IsClosed t → IsClosed t' → A ⊆ t ∪ t' →
      (A ∩ t').Nonempty → v ∈ t → (A ∩ (t ∩ t')).Nonempty := by
    intro t t' ht ht' hs hn hvt
    obtain ⟨w, hw, hw1, hw2⟩ := isPreconnected_closed_iff.1 hK
      ((A ∩ t) ∪ B) (A ∩ t') ((hA.inter ht).union hB) (hA.inter ht')
      (by
        rw [h]; rintro x (hx | hx)
        · rcases hs hx with h1 | h1
          exacts [Or.inl (Or.inl ⟨hx, h1⟩), Or.inr ⟨hx, h1⟩]
        · exact Or.inl (Or.inr hx))
      ⟨v, h ▸ Or.inl hvA, Or.inl ⟨hvA, hvt⟩⟩
      (hn.mono fun x hx => ⟨h ▸ Or.inl (And.left hx), hx⟩)
    refine ⟨w, hw2.1, ?_, hw2.2⟩
    rcases hw1 with h1 | h1
    · exact h1.2
    · have : w ∈ ({v} : Set X) := hv ▸ ⟨hw2.1, h1⟩
      rw [mem_singleton_iff.1 this]; exact hvt
  rw [isPreconnected_closed_iff]
  intro t t' ht ht' hs hn hn'
  rcases hs hvA with h1 | h1
  · exact key t t' ht ht' hs hn' h1
  · rw [inter_comm t t']; exact key t' t ht' ht (by rwa [union_comm]) hn h1

/-- A parameter cut is a closed ambient set meeting M in precisely one
point. A ray pair or finite ray star is an example once its actual landing
and disjointness from M away from v have been proved. -/
def Line (M L : Set X) (v : X) : Prop :=
  IsClosed L ∧ M ∩ L = {v}

/-- The closed side of a cut containing the parameter c. -/
noncomputable def side (L : Set X) (c : X) : Set X :=
  connectedComponentIn Lᶜ c ∪ L

section AmbientLocallyConnected

variable [LocallyConnectedSpace X]

/-- A complementary component can accumulate outside itself only on the
closed cut. The ambient locally connected space is X, not M. -/
lemma closure_comp {G : Set X} (hG : IsClosed G) (u : X) :
    closure (connectedComponentIn Gᶜ u) ⊆ connectedComponentIn Gᶜ u ∪ G :=
  fun x hx => by
    by_contra h
    rw [mem_union, not_or] at h
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hx _
      (hG.isOpen_compl.connectedComponentIn (x := x)) (mem_connectedComponentIn h.2)
    refine h.1 ?_
    rw [connectedComponentIn_eq hw2, ← connectedComponentIn_eq hw1]
    exact mem_connectedComponentIn h.2

lemma isClosed_side {L : Set X} (hL : IsClosed L) (c : X) :
    IsClosed (side L c) := by
  refine isClosed_of_closure_subset ?_
  rw [side, closure_union, hL.closure_eq]
  exact union_subset (closure_comp hL c) subset_union_right

/-- Intersecting a closed connected subset of M with the closed side of
a one-point cut through M preserves preconnectedness. -/
lemma cut_conn {M K L : Set X} {v c : X}
    (hKM : K ⊆ M) (hK : IsPreconnected K) (hKc : IsClosed K)
    (hL : Line M L v) (hc : c ∈ K) :
    IsPreconnected (K ∩ side L c) := by
  have hKL : ∀ x ∈ K, x ∈ L → x = v := fun x hx h => by
    have : x ∈ M ∩ L := ⟨hKM hx, h⟩
    rw [hL.2] at this; exact this
  by_cases hv : v ∈ K
  · have hvL : v ∈ L := (hL.2.symm.subset rfl).2
    refine conn_of_cut (B := K \ connectedComponentIn Lᶜ c) (v := v)
      hK (hKc.inter (isClosed_side hL.1 c))
      (hKc.sdiff hL.1.isOpen_compl.connectedComponentIn) ?_ ?_
    · ext x; simp only [side, mem_union, mem_inter_iff, Set.mem_sdiff]; tauto
    · ext x; simp only [side, mem_union, mem_inter_iff, Set.mem_sdiff, mem_singleton_iff]
      constructor
      · rintro ⟨⟨h1, h2 | h2⟩, h3⟩
        exacts [absurd h2 h3.2, hKL x h1 h2]
      · rintro rfl
        exact ⟨⟨hv, Or.inr hvL⟩, hv, fun h => connectedComponentIn_subset _ _ h hvL⟩
  · have h1 : K ⊆ connectedComponentIn Lᶜ c :=
      hK.subset_connectedComponentIn hc fun x hx h => hv (hKL x hx h ▸ hx)
    have h2 : K ⊆ side L c := h1.trans subset_union_left
    rwa [inter_eq_left.2 h2]

/-- Any finite intersection of closed cut sides, inside a closed
preconnected M, is closed and preconnected. This is genuine finite-cut
connectedness; no such conclusion is assumed. -/
lemma sides_conn {M : Set X} {c : X}
    (hM : IsPreconnected M) (hMc : IsClosed M) (hc : c ∈ M)
    {ι : Type*} (s : Finset ι) (L : ι → Set X) (v : ι → X)
    (h : ∀ i ∈ s, Line M (L i) (v i) ∧ c ∉ L i) :
    IsPreconnected (M ∩ ⋂ i ∈ s, side (L i) c) ∧
      IsClosed (M ∩ ⋂ i ∈ s, side (L i) c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ⟨hM, hMc⟩
  | insert i s hi ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨h3, -⟩ := h i (Finset.mem_insert_self _ _)
    have e : M ∩ ⋂ j ∈ insert i s, side (L j) c =
        (M ∩ ⋂ j ∈ s, side (L j) c) ∩ side (L i) c := by
      rw [Finset.set_biInter_insert]; ext x; simp only [mem_inter_iff]; tauto
    rw [e]
    refine ⟨cut_conn inter_subset_left h1 h2 h3
      ⟨hc, mem_iInter₂.2 fun j hj => Or.inl ?_⟩,
      h2.inter (isClosed_side h3.1 c)⟩
    exact mem_connectedComponentIn (h j (Finset.mem_insert_of_mem hj)).2

end AmbientLocallyConnected

section Fiber

variable [LocallyConnectedSpace X] [T2Space X]

/-- The closed-cut fiber of c: those points in M that no cut in the
family separates from c. The family may be infinite. -/
noncomputable def closedCutFiber (M : Set X) (𝓛 : Set (Set X)) (c : X) : Set X :=
  M ∩ ⋂ L ∈ 𝓛, side L c

omit [LocallyConnectedSpace X] [T2Space X] in
lemma mem_closedCutFiber {M : Set X} {c : X} (hc : c ∈ M)
    {𝓛 : Set (Set X)} (h𝓛 : ∀ L ∈ 𝓛, c ∉ L) :
    c ∈ closedCutFiber M 𝓛 c :=
  ⟨hc, mem_iInter₂.2 fun L hL => Or.inl (mem_connectedComponentIn (h𝓛 L hL))⟩

/-- A full infinite closed-cut fiber of a compact preconnected set
is preconnected. Compactness reduces any alleged separation to
finitely many cut sides. -/
theorem fiber_conn {M : Set X} {c : X}
    (hM : IsPreconnected M) (hMcompact : IsCompact M) (hc : c ∈ M)
    (𝓛 : Set (Set X))
    (h𝓛 : ∀ L ∈ 𝓛, c ∉ L ∧ ∃ v, Line M L v) :
    IsPreconnected (closedCutFiber M 𝓛 c) := by
  classical
  choose! hcL v hv using h𝓛
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro t t' ht ht' hs hd
  set F := closedCutFiber M 𝓛 c with hF
  have hFc : IsCompact F := hMcompact.of_isClosed_subset
    (hMcompact.isClosed.inter (isClosed_biInter fun L hL => isClosed_side (hv L hL).1 c))
    inter_subset_left
  have hdis : Disjoint (F ∩ t) (F ∩ t') := by
    rw [Set.disjoint_iff_inter_eq_empty, ← hd]; ext x; simp only [mem_inter_iff]; tauto
  obtain ⟨O, O', hO, hO', h1, h2, h3⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hFc.inter_right ht) (hFc.inter_right ht') hdis
  obtain ⟨s, hs'⟩ : ∃ s : Finset 𝓛,
      (M ∩ ⋂ L ∈ s, side (L : Set X) c) ⊆ O ∪ O' := by
    have h4 : (M \ (O ∪ O')) ∩ ⋂ L : 𝓛, side (L : Set X) c = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro x ⟨⟨hx1, hx2⟩, hx3⟩
      have hxF : x ∈ F :=
        ⟨hx1, mem_iInter₂.2 fun L hL => mem_iInter.1 hx3 ⟨L, hL⟩⟩
      rcases hs hxF with h | h
      exacts [hx2 (Or.inl (h1 ⟨hxF, h⟩)), hx2 (Or.inr (h2 ⟨hxF, h⟩))]
    obtain ⟨s, h5⟩ := (hMcompact.diff (hO.union hO')).elim_finite_subfamily_closed
      (fun L : 𝓛 => side (L : Set X) c)
      (fun L => isClosed_side (hv L L.2).1 c) (Set.disjoint_iff_inter_eq_empty.2 h4)
    refine ⟨s, fun x hx => ?_⟩
    by_contra h6
    exact Set.disjoint_left.1 h5 ⟨hx.1, h6⟩ hx.2
  obtain ⟨k1, -⟩ := sides_conn hM hMcompact.isClosed hc s
    (fun L : 𝓛 => (L : Set X)) (fun L => v L L.2) fun L _ => ⟨hv L L.2, hcL L L.2⟩
  have hFs : F ⊆ M ∩ ⋂ L ∈ s, side (L : Set X) c :=
    fun x hx => ⟨hx.1, mem_iInter₂.2 fun L _ => mem_iInter₂.1 hx.2 L L.2⟩
  have hOO : M ∩ (⋂ L ∈ s, side (L : Set X) c) ∩ (O ∩ O') = ∅ := by
    rw [Set.disjoint_iff_inter_eq_empty.1 h3, inter_empty]
  rcases (isPreconnected_iff_subset_of_disjoint.1 k1) O O' hO hO' hs' hOO with h | h
  · left; intro x hx
    rcases hs hx with h6 | h6
    · exact h6
    · exact absurd (h2 ⟨hx, h6⟩) fun h7 => Set.disjoint_left.1 h3 (h (hFs hx)) h7
  · right; intro x hx
    rcases hs hx with h6 | h6
    · exact absurd (h1 ⟨hx, h6⟩) fun h7 => Set.disjoint_left.1 h3 h7 (h (hFs hx))
    · exact h6

/-- If closed one-point cuts separate c from every other point of a
compact preconnected M, then c has connected neighborhoods in the
relative topology on M. Finite closed sides form the neighborhoods;
their connectedness was proved by sides_conn, not hypothesized. -/
theorem connectedNeighborhoods_of_separating_lines {M : Set X} {c : X}
    (hM : IsPreconnected M) (hMcompact : IsCompact M) (hc : c ∈ M)
    (h : ∀ y ∈ M, y ≠ c → ∃ L v, Line M L v ∧ c ∉ L ∧ y ∉ side L c) :
    ConnectedNeighborhoods (⟨c, hc⟩ : M) := by
  classical
  intro U hU
  obtain ⟨W, hW, hcW, hWU⟩ :
      ∃ W : Set X, IsOpen W ∧ c ∈ W ∧ ∀ x : M, (x : X) ∈ W → x ∈ U := by
    obtain ⟨t, ht, h2⟩ := mem_nhds_subtype _ _ _ |>.1 hU
    obtain ⟨W, h3, h4, h5⟩ := mem_nhds_iff.1 ht
    exact ⟨W, h4, h5, fun x hx => h2 (h3 hx)⟩
  choose! L v h1 h2 h3 using h
  have hK : IsCompact (M \ W) := hMcompact.diff hW
  obtain ⟨s, hs, hs'⟩ := hK.elim_nhds_subcover (fun y => (side (L y) c)ᶜ)
    fun y hy => (isClosed_side (h1 y hy.1 fun e => hy.2 (e ▸ hcW)).1 c).isOpen_compl.mem_nhds
      (h3 y hy.1 fun e => hy.2 (e ▸ hcW))
  have hsc : ∀ y ∈ s, Line M (L y) (v y) ∧ c ∉ L y := fun y hy =>
    have hne : y ≠ c := fun e => (hs y hy).2 (e ▸ hcW)
    ⟨h1 y (hs y hy).1 hne, h2 y (hs y hy).1 hne⟩
  obtain ⟨k1, -⟩ := sides_conn hM hMcompact.isClosed hc s L v hsc
  refine ⟨Subtype.val ⁻¹' (M ∩ ⋂ i ∈ s, side (L i) c), ?_, ?_, fun x hx => hWU x ?_⟩
  · have h4 : (⋂ y ∈ s, connectedComponentIn (L y)ᶜ c) ∈ 𝓝 c :=
      (Filter.biInter_finset_mem s).2 fun y hy =>
        ((hsc y hy).1.1.isOpen_compl.connectedComponentIn).mem_nhds
          (mem_connectedComponentIn (hsc y hy).2)
    refine mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds h4)
      fun x hx => ⟨x.2, ?_⟩
    exact mem_iInter₂.2 fun y hy => Or.inl (mem_iInter₂.1 hx y hy)
  · rw [← Topology.IsInducing.subtypeVal.isPreconnected_image,
      Subtype.image_preimage_coe, ← inter_assoc, inter_self]
    exact k1
  · by_contra hxW
    obtain ⟨y, hy, hy'⟩ := mem_iUnion₂.1 (hs' ⟨x.2, hxW⟩)
    exact hy' (mem_iInter₂.1 hx.2 y hy)

/-- A singleton closed-cut fiber yields the actual local-connectivity
condition on the compact parameter subtype. This proves the final
singleton-fiber-to-neighborhood implication for bona fide one-point
cuts and does not assume connected finite open sides or Janiszewski. -/
theorem connectedNeighborhoods_of_singleton_closedCutFiber {M : Set X} {c : X}
    (hM : IsPreconnected M) (hMcompact : IsCompact M) (hc : c ∈ M)
    (𝓛 : Set (Set X))
    (h𝓛 : ∀ L ∈ 𝓛, c ∉ L ∧ ∃ v, Line M L v)
    (hfiber : closedCutFiber M 𝓛 c ⊆ {c}) :
    ConnectedNeighborhoods (⟨c, hc⟩ : M) := by
  classical
  apply connectedNeighborhoods_of_separating_lines hM hMcompact hc
  intro y hy hyne
  by_contra hno
  have hyF : y ∈ closedCutFiber M 𝓛 c := by
    refine ⟨hy, mem_iInter₂.2 fun L hL => ?_⟩
    by_contra hside
    obtain ⟨hcL, v, hv⟩ := h𝓛 L hL
    exact hno ⟨L, v, hv, hcL, hside⟩
  exact hyne (mem_singleton_iff.1 (hfiber hyF))

/-- When every point of a compact preconnected M has a singleton
closed-cut fiber, the parameter subtype is locally connected. This is
a conditional dynamical reduction with genuine topology fully proved. -/
theorem locallyConnectedSpace_of_singleton_closedCutFibers {M : Set X}
    (hM : IsPreconnected M) (hMcompact : IsCompact M)
    (𝓛 : M → Set (Set X))
    (h𝓛 : ∀ c : M, ∀ L ∈ 𝓛 c, (c : X) ∉ L ∧ ∃ v, Line M L v)
    (hfiber : ∀ c : M, closedCutFiber M (𝓛 c) c ⊆ {(c : X)}) :
    LocallyConnectedSpace M := by
  apply locallyConnectedSpace_of_connectedNeighborhoods
  intro c
  exact connectedNeighborhoods_of_singleton_closedCutFiber hM hMcompact c.2
    (𝓛 c) (h𝓛 c) (hfiber c)

end Fiber

/-! # Open-cut geometry (adapted from Kurik, Fibers.lean §2)

The closed-cut development above already suffices for the local connectivity
criterion. For open relative neighborhoods one additionally needs a
non-separation theorem such as planar Janiszewski. The precise classical
topological theorem is an explicit input here, not an axiom. The finite
open-cut induction is then proved below. -/

/-- Janiszewski's second theorem, stated in the exact abstract form used
by the finite open-cut proof. For the plane this is a theorem of topology,
provided in the pinned Tau Ceti source; that library is not imported here. -/
def Janiszewski (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ P Q : Set X, IsCompact P → IsCompact Q →
    IsPreconnected P → IsPreconnected Q →
    IsPreconnected (P ∪ Q)ᶜ → IsPreconnected (P ∩ Q)

section ComplementComponents

variable [LocallyConnectedSpace X] [PreconnectedSpace X]

/-- The complement of a complementary component of a connected closed set is connected. -/
lemma compl_comp_preconn {G : Set X} (hG : IsClosed G) (hGc : IsConnected G) (u : X) : IsPreconnected (connectedComponentIn Gᶜ u)ᶜ := by
  obtain ⟨g₀, hg₀⟩ := hGc.nonempty
  set W := connectedComponentIn Gᶜ u with hW
  have hGW : G ⊆ Wᶜ := fun w hw h => connectedComponentIn_subset _ _ h hw
  refine isPreconnected_of_forall g₀ fun x hx => ?_
  by_cases hxG : x ∈ G
  · exact ⟨G, hGW, hg₀, hxG, hGc.isPreconnected⟩
  set C := connectedComponentIn Gᶜ x with hC
  have hxC : x ∈ C := mem_connectedComponentIn hxG
  have hCW : C ⊆ Wᶜ := fun w hw h => hx (by
    rw [hW, connectedComponentIn_eq h, ← connectedComponentIn_eq hw]; exact mem_connectedComponentIn hxG)
  have hmeet : (closure C ∩ G).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have h1 : closure C ⊆ C := fun w hw => (closure_comp hG x hw).resolve_right fun h2 => by
      have : w ∈ closure C ∩ G := ⟨hw, h2⟩
      rw [h] at this; exact this
    have h2 : C = univ := IsClopen.eq_univ ⟨isClosed_of_closure_subset h1, hG.isOpen_compl.connectedComponentIn⟩ ⟨x, hxC⟩
    exact connectedComponentIn_subset _ _ (h2 ▸ mem_univ g₀ : g₀ ∈ C) hg₀
  obtain ⟨w, hw1, hw2⟩ := hmeet
  exact ⟨closure C ∪ G, union_subset ((closure_comp hG x).trans (union_subset hCW hGW)) hGW, Or.inr hg₀, Or.inl (subset_closure hxC),
    isPreconnected_connectedComponentIn.closure.union w hw1 hw2 hGc.isPreconnected⟩


end ComplementComponents

section OpenCut

variable [LocallyConnectedSpace X] [PreconnectedSpace X] [T2Space X] [DecidableEq X]
    {M : Set X} (hJ : Janiszewski X) (hM : IsConnected M)
    (hMcompact : IsCompact M) (hMc : IsPreconnected Mᶜ)
    {c : X} (hc : c ∈ M) {L : X → Set X}
include hJ hM hMcompact hMc hc

omit hc in
/-- the inductive step of `open_conn`: all the points `v` lie inside, so that the outer sides are pairwise disjoint -/
lemma open_step {F : Finset X} (hF : F.Nontrivial) (hL : ∀ v ∈ F, Line M (L v) v ∧ c ∉ L v ∧ IsConnected (L v)) (hd : ∀ v ∈ F, ∀ u ∈ F, u ≠ v → Disjoint (L v) (L u))
    (hin : ∀ v ∈ F, ∀ u ∈ F, u ≠ v → v ∈ connectedComponentIn (L u)ᶜ c)
    (ih : ∀ v ∈ F, IsPreconnected (M ∩ ⋂ u ∈ F.erase v, connectedComponentIn (L u)ᶜ c)) :
    IsPreconnected (M ∩ ⋂ u ∈ F, connectedComponentIn (L u)ᶜ c) := by
  classical
  set D : X → Set X := fun u => connectedComponentIn (L u)ᶜ c with hD
  have hDo : ∀ u ∈ F, IsOpen (D u) := fun u hu => (hL u hu).1.1.isOpen_compl.connectedComponentIn
  have hvL : ∀ v ∈ F, v ∈ M ∧ v ∈ L v := fun v hv => (hL v hv).1.2.symm.subset rfl
  have hvD : ∀ v ∈ F, v ∉ D v := fun v hv h => connectedComponentIn_subset _ _ h (hvL v hv).2
  -- the outer sides
  have hout : ∀ v ∈ F, ∀ u ∈ F, u ≠ v → (D v)ᶜ ⊆ D u := fun v hv u hu huv => by
    have h1 : L u ⊆ D v := by
      rw [hD]; simp only
      rw [connectedComponentIn_eq (hin u hu v hv huv.symm)]
      exact (hL u hu).2.2.isPreconnected.subset_connectedComponentIn (hvL u hu).2 (hd u hu v hv huv.symm).subset_compl_right
    have h2 : IsPreconnected (D v)ᶜ := compl_comp_preconn (hL v hv).1.1 (hL v hv).2.2 c
    have h3 := h2.subset_connectedComponentIn (F := (L u)ᶜ) (hvD v hv) fun x hx hxu => hx (h1 hxu)
    rwa [← connectedComponentIn_eq (hin v hv u hu huv)] at h3
  set N : X → Set X := fun v => M \ D v with hN
  have hNc : ∀ v ∈ F, IsPreconnected (N v) := fun v hv => by
    refine conn_of_cut (K := M) (B := M ∩ side (L v) c) (v := v) hM.isPreconnected (hMcompact.isClosed.sdiff (hDo v hv)) (hMcompact.isClosed.inter (isClosed_side (hL v hv).1.1 c)) ?_ ?_
    · ext x; simp only [hN, side, mem_union, mem_inter_iff, Set.mem_sdiff, hD]; tauto
    · ext x; simp only [hN, side, mem_union, mem_inter_iff, Set.mem_sdiff, hD, mem_singleton_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, -, h3 | h3⟩
        · exact absurd h3 h2
        · have : x ∈ M ∩ L v := ⟨h1, h3⟩
          rw [(hL v hv).1.2] at this; exact this
      · rintro rfl; exact ⟨⟨(hvL x hv).1, hvD x hv⟩, (hvL x hv).1, Or.inr (hvL x hv).2⟩
  set E := M ∩ ⋂ u ∈ F, D u with hE
  set NN := ⋃ v ∈ F, N v with hNN
  have hMEN : ∀ x ∈ M, x ∈ E ∨ x ∈ NN := fun x hx => by
    by_cases h : ∀ u ∈ F, x ∈ D u
    · exact Or.inl ⟨hx, mem_iInter₂.2 h⟩
    · push Not at h; obtain ⟨u, hu, h⟩ := h; exact Or.inr (mem_iUnion₂.2 ⟨u, hu, hx, h⟩)
  have hEN : ∀ x ∈ E, x ∉ NN := fun x hx h => by
    obtain ⟨u, hu, h⟩ := mem_iUnion₂.1 h; exact h.2 (mem_iInter₂.1 hx.2 u hu)
  have hGo : IsOpen (⋂ u ∈ F, D u) := isOpen_biInter_finset hDo
  -- each part of a partition of `E` touches each outer side
  have touch : ∀ U V : Set X, IsOpen U → IsOpen V → E ⊆ U ∪ V → E ∩ (U ∩ V) = ∅ → (E ∩ U).Nonempty → ∀ v ∈ F, ∀ O : Set X, IsOpen O → N v ⊆ O → (E ∩ U ∩ O).Nonempty := by
    intro U V hU hV hs hdUV hne v hv O hO hNO
    by_contra hcon
    have hY : M ∩ ⋂ u ∈ F.erase v, D u = E ∪ N v := by
      ext x; constructor
      · rintro ⟨h1, h2⟩
        by_cases h3 : x ∈ D v
        · refine Or.inl ⟨h1, mem_iInter₂.2 fun u hu => ?_⟩
          by_cases huv : u = v
          · rw [huv]; exact h3
          · exact mem_iInter₂.1 h2 u (Finset.mem_erase.2 ⟨huv, hu⟩)
        · exact Or.inr ⟨h1, h3⟩
      · rintro (h | h)
        · exact ⟨h.1, mem_iInter₂.2 fun u hu => mem_iInter₂.1 h.2 u (Finset.mem_of_mem_erase hu)⟩
        · exact ⟨h.1, mem_iInter₂.2 fun u hu => hout v hv u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu) h.2⟩
    have hYc := ih v hv
    rw [hY] at hYc
    obtain ⟨x, hx1, hx2, hx3⟩ := hYc (U ∩ ⋂ u ∈ F, D u) (V ∪ O) (hU.inter hGo) (hV.union hO)
      (by
        rintro x (h | h)
        · rcases hs h with h1 | h1
          exacts [Or.inl ⟨h1, h.2⟩, Or.inr (Or.inl h1)]
        · exact Or.inr (Or.inr (hNO h)))
      (hne.mono fun x (hx : x ∈ E ∩ U) => ⟨Or.inl hx.1, hx.2, hx.1.2⟩)
      ⟨v, Or.inr ⟨(hvL v hv).1, hvD v hv⟩, Or.inr (hNO ⟨(hvL v hv).1, hvD v hv⟩)⟩
    have hxE : x ∈ E := by
      rcases hx1 with h | h
      · exact h
      · exact absurd (mem_iInter₂.1 hx2.2 v hv) h.2
    rcases hx3 with h | h
    · have : x ∈ E ∩ (U ∩ V) := ⟨hxE, hx2.1, h⟩
      rw [hdUV] at this; exact this
    · exact hcon ⟨x, ⟨hxE, hx2.1⟩, h⟩
  -- a part of a partition together with the outer sides is a continuum
  have cont : ∀ U V : Set X, IsOpen U → IsOpen V → E ⊆ U ∪ V → E ∩ (U ∩ V) = ∅ → (E ∩ U).Nonempty → IsPreconnected (E ∩ U ∪ NN) := by
    intro U V hU hV hs hdUV hne O O' hO hO' hs' hn hn'
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    obtain ⟨v₀, hv₀⟩ := hF.nonempty
    -- if the part in `O₁` is nonempty, all outer sides are in `O₁`
    have aux : ∀ O₁ O₂ : Set X, IsOpen O₁ → IsOpen O₂ → E ∩ U ∪ NN ⊆ O₁ ∪ O₂ → (E ∩ U ∪ NN) ∩ (O₁ ∩ O₂) = ∅ → (E ∩ U ∩ O₁).Nonempty → NN ∩ O₂ = ∅ := by
      intro O₁ O₂ h1 h2 h3 h4 h5
      rw [eq_empty_iff_forall_notMem]
      rintro x ⟨hx, hx2⟩
      obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.1 hx
      have hNv : N v ⊆ NN := fun y hy => mem_iUnion₂.2 ⟨v, hv, hy⟩
      have h6 : N v ⊆ O₂ := by
        rcases isPreconnected_iff_subset_of_disjoint.1 (hNc v hv) O₁ O₂ h1 h2 (fun y hy => h3 (Or.inr (hNv hy)))
          (by rw [eq_empty_iff_forall_notMem] at h4 ⊢; exact fun y hy => h4 y ⟨Or.inr (hNv hy.1), hy.2⟩) with h | h
        · exact absurd (h4 ▸ ⟨Or.inr hx, h hxv, hx2⟩ : x ∈ (∅ : Set X)) (notMem_empty x)
        · exact h
      obtain ⟨y, ⟨hy1, hy2, hy3⟩, hy4⟩ := touch (U ∩ O₁) (V ∪ O₂) (hU.inter h1) (hV.union h2)
        (fun y hy => by
          rcases hs hy with h | h
          · rcases h3 (Or.inl ⟨hy, h⟩) with h' | h'
            exacts [Or.inl ⟨h, h'⟩, Or.inr (Or.inr h')]
          · exact Or.inr (Or.inl h))
        (by
          rw [eq_empty_iff_forall_notMem] at h4 hdUV ⊢
          rintro y ⟨hy, ⟨hy1, hy2⟩, hy3 | hy3⟩
          exacts [hdUV y ⟨hy, hy1, hy3⟩, h4 y ⟨Or.inl ⟨hy, hy1⟩, hy2, hy3⟩])
        (h5.mono fun y (hy : y ∈ E ∩ U ∩ O₁) => ⟨hy.1.1, hy.1.2, hy.2⟩) v hv O₂ h2 h6
      have : y ∈ (E ∩ U ∪ NN) ∩ (O₁ ∩ O₂) := ⟨Or.inl ⟨hy1, hy2⟩, hy3, hy4⟩
      rw [h4] at this; exact this
    have hNNv : v₀ ∈ NN := mem_iUnion₂.2 ⟨v₀, hv₀, (hvL v₀ hv₀).1, hvD v₀ hv₀⟩
    have hs'' : E ∩ U ∪ NN ⊆ O' ∪ O := fun x hx => (hs' hx).symm
    have hcon' : (E ∩ U ∪ NN) ∩ (O' ∩ O) = ∅ := by rwa [inter_comm O' O]
    by_cases h1 : (E ∩ U ∩ O).Nonempty <;> by_cases h2 : (E ∩ U ∩ O').Nonempty
    · have k1 := aux O O' hO hO' hs' hcon h1
      have k2 := aux O' O hO' hO hs'' hcon' h2
      rcases hs' (Or.inr hNNv) with h | h
      · exact absurd (k2 ▸ ⟨hNNv, h⟩ : v₀ ∈ (∅ : Set X)) (notMem_empty _)
      · exact absurd (k1 ▸ ⟨hNNv, h⟩ : v₀ ∈ (∅ : Set X)) (notMem_empty _)
    · have k1 := aux O O' hO hO' hs' hcon h1
      obtain ⟨x, hx | hx, hx'⟩ := hn'
      · exact h2 ⟨x, hx, hx'⟩
      · exact absurd (k1 ▸ ⟨hx, hx'⟩ : x ∈ (∅ : Set X)) (notMem_empty _)
    · have k1 := aux O' O hO' hO hs'' hcon' h2
      obtain ⟨x, hx | hx, hx'⟩ := hn
      · exact h1 ⟨x, hx, hx'⟩
      · exact absurd (k1 ▸ ⟨hx, hx'⟩ : x ∈ (∅ : Set X)) (notMem_empty _)
    · obtain ⟨x, hx⟩ := hne
      rcases hs' (Or.inl hx) with h | h
      exacts [h1 ⟨x, hx, h⟩, h2 ⟨x, hx, h⟩]
  -- Janiszewski
  rw [isPreconnected_iff_subset_of_disjoint]
  intro U V hU hV hs hdUV
  by_contra hcon
  rw [not_or, not_subset, not_subset] at hcon
  obtain ⟨⟨x, hx, hxU⟩, y, hy, hyV⟩ := hcon
  have hxV := (hs hx).resolve_left hxU
  have hyU := (hs hy).resolve_right hyV
  have hs' : E ⊆ V ∪ U := by rwa [union_comm]
  have hdVU : E ∩ (V ∩ U) = ∅ := by rwa [inter_comm V U]
  have cl : ∀ U V : Set X, IsOpen V → E ⊆ U ∪ V → E ∩ (U ∩ V) = ∅ → IsCompact (E ∩ U ∪ NN) := by
    intro U V hV hs hd
    have : E ∩ U ∪ NN = M \ (V ∩ ⋂ u ∈ F, D u) := by
      ext w; constructor
      · rintro (h | h)
        · exact ⟨h.1.1, fun h' => (eq_empty_iff_forall_notMem.1 hd w) ⟨h.1, h.2, h'.1⟩⟩
        · obtain ⟨u, hu, h1, h2⟩ := mem_iUnion₂.1 h
          exact ⟨h1, fun h' => h2 (mem_iInter₂.1 h'.2 u hu)⟩
      · rintro ⟨h1, h2⟩
        rcases hMEN w h1 with h | h
        · exact Or.inl ⟨h, (hs h).resolve_right fun h3 => h2 ⟨h3, h.2⟩⟩
        · exact Or.inr h
    rw [this]; exact hMcompact.diff (hV.inter hGo)
  have hP := cl U V hV hs hdUV
  have hQ := cl V U hU hs' hdVU
  have hPQ : E ∩ U ∪ NN ∪ (E ∩ V ∪ NN) = M := by
    ext w; constructor
    · rintro ((h | h) | (h | h))
      · exact h.1.1
      · obtain ⟨u, -, h1, -⟩ := mem_iUnion₂.1 h; exact h1
      · exact h.1.1
      · obtain ⟨u, -, h1, -⟩ := mem_iUnion₂.1 h; exact h1
    · intro h
      rcases hMEN w h with h1 | h1
      · rcases hs h1 with h2 | h2
        exacts [Or.inl (Or.inl ⟨h1, h2⟩), Or.inr (Or.inl ⟨h1, h2⟩)]
      · exact Or.inl (Or.inr h1)
  have hNNc := hJ _ _ hP hQ (cont U V hU hV hs hdUV ⟨y, hy, hyU⟩) (cont V U hV hU hs' hdVU ⟨x, hx, hxV⟩) (by rwa [hPQ])
  have hPN : (E ∩ U ∪ NN) ∩ (E ∩ V ∪ NN) = NN := by
    ext w; constructor
    · rintro ⟨h | h, h' | h'⟩
      · exact absurd (⟨h.1, h.2, h'.2⟩ : w ∈ E ∩ (U ∩ V)) (eq_empty_iff_forall_notMem.1 hdUV w)
      all_goals assumption
    · exact fun h => ⟨Or.inr h, Or.inr h⟩
  rw [hPN] at hNNc
  obtain ⟨v, hv, u, hu, huv⟩ := hF
  -- `NN` is the disjoint union of the closed sets `N v` and the rest
  obtain ⟨w, hw, hw1, hw2⟩ := hNNc (D v) (⋂ u ∈ F.erase v, D u) (hDo v hv) (isOpen_biInter_finset fun u hu => hDo u (Finset.mem_of_mem_erase hu))
    (fun w hw => by
      obtain ⟨u', hu', h1, h2⟩ := mem_iUnion₂.1 hw
      by_cases h3 : u' = v
      · right; subst h3
        exact mem_iInter₂.2 fun u hu => hout u' hu' u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu) h2
      · left; exact hout u' hu' v hv (Ne.symm h3) h2)
    ⟨u, mem_iUnion₂.2 ⟨u, hu, (hvL u hu).1, hvD u hu⟩, hin u hu v hv huv⟩
    ⟨v, mem_iUnion₂.2 ⟨v, hv, (hvL v hv).1, hvD v hv⟩, mem_iInter₂.2 fun u hu => hin v hv u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu)⟩
  obtain ⟨u', hu', h1, h2⟩ := mem_iUnion₂.1 hw
  by_cases h3 : u' = v
  · exact h2 (h3 ▸ hw1)
  · exact h2 (mem_iInter₂.1 hw2 u' (Finset.mem_erase.2 ⟨h3, hu'⟩))

/-- If no single line disconnects the part of `M` on the open side of `c`, then finitely many of them do not either. -/
theorem open_conn (F : Finset X) (hL : ∀ v ∈ F, Line M (L v) v ∧ c ∉ L v ∧ IsConnected (L v)) (hd : ∀ v ∈ F, ∀ u ∈ F, u ≠ v → Disjoint (L v) (L u))
    (h1 : ∀ v ∈ F, IsPreconnected (M ∩ connectedComponentIn (L v)ᶜ c)) : IsPreconnected (M ∩ ⋂ u ∈ F, connectedComponentIn (L u)ᶜ c) := by
  classical
  induction F using Finset.strongInduction with
  | H F ih =>
  have ih' : ∀ v ∈ F, IsPreconnected (M ∩ ⋂ u ∈ F.erase v, connectedComponentIn (L u)ᶜ c) := fun v hv =>
    ih _ (Finset.erase_ssubset hv) (fun u hu => hL u (Finset.mem_of_mem_erase hu))
      (fun u hu w hw => hd u (Finset.mem_of_mem_erase hu) w (Finset.mem_of_mem_erase hw)) fun u hu => h1 u (Finset.mem_of_mem_erase hu)
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simpa using hM.isPreconnected
  by_cases hin : ∀ v ∈ F, v ∈ ⋂ u ∈ F.erase v, connectedComponentIn (L u)ᶜ c
  · rcases Finset.eq_singleton_or_nontrivial hne.choose_spec with h | h
    · rw [h]; simpa using h1 _ hne.choose_spec
    · exact open_step hJ hM hMcompact hMc h hL hd (fun v hv u hu huv => mem_iInter₂.1 (hin v hv) u (Finset.mem_erase.2 ⟨huv, hu⟩)) ih'
  · push Not at hin
    obtain ⟨v, hv, hv'⟩ := hin
    have h2 : M ∩ ⋂ u ∈ F, connectedComponentIn (L u)ᶜ c = M ∩ ⋂ u ∈ F.erase v, connectedComponentIn (L u)ᶜ c := by
      refine Subset.antisymm (fun x hx => ⟨hx.1, mem_iInter₂.2 fun u hu => mem_iInter₂.1 hx.2 u (Finset.mem_of_mem_erase hu)⟩) fun x hx => ⟨hx.1, mem_iInter₂.2 fun u hu => ?_⟩
      by_cases huv : u = v
      · subst huv
        refine (ih' u hv).subset_connectedComponentIn (F := (L u)ᶜ) ⟨hc, mem_iInter₂.2 fun w hw => mem_connectedComponentIn (hL w (Finset.mem_of_mem_erase hw)).2.1⟩ (fun y hy hyL => hv' ?_) hx
        have : y ∈ M ∩ L u := ⟨hy.1, hyL⟩
        rw [(hL u hv).1.2, mem_singleton_iff] at this
        exact this ▸ hy.2
      · exact mem_iInter₂.1 hx.2 u (Finset.mem_erase.2 ⟨huv, hu⟩)
    rw [h2]; exact ih' v hv

/-- Open version of the singleton-fiber criterion. The actual cuts are
indexed by their distinct intersection points in M. Given the standard
Janiszewski theorem and connected individual open cut sides, finite open
intersections are proved preconnected by open_conn, so the resulting
relative connected neighborhoods can be taken open in M. -/
theorem openNeighborhoods_of_singleton_star_fiber
    (V : Set X)
    (hL : ∀ v ∈ V, Line M (L v) v ∧ c ∉ L v ∧ IsConnected (L v))
    (hd : ∀ v ∈ V, ∀ u ∈ V, u ≠ v → Disjoint (L v) (L u))
    (h1 : ∀ v ∈ V, IsPreconnected (M ∩ connectedComponentIn (L v)ᶜ c))
    (hfiber : (M ∩ ⋂ v ∈ V, side (L v) c) ⊆ {c}) :
    ∀ U ∈ 𝓝 c, ∃ O : Set X, IsOpen O ∧ c ∈ O ∧
      M ∩ O ⊆ U ∧ IsPreconnected (M ∩ O) := by
  classical
  intro U hU
  obtain ⟨W, hWU, hW, hcW⟩ := mem_nhds_iff.mp hU
  have hdis : Disjoint (M \ W) (⋂ v : V, side (L v) c) := by
    refine Set.disjoint_left.mpr ?_
    intro y hy hyC
    have hyf : y ∈ M ∩ ⋂ v ∈ V, side (L v) c :=
      ⟨hy.1, mem_iInter₂.mpr fun v hv => mem_iInter.mp hyC ⟨v, hv⟩⟩
    exact hy.2 ((mem_singleton_iff.mp (hfiber hyf)).symm ▸ hcW)
  obtain ⟨s, hs⟩ := (hMcompact.diff hW).elim_finite_subfamily_closed
    (fun v : V => side (L v) c) (fun v => isClosed_side (hL v v.2).1.1 c) hdis
  let F : Finset X := s.image Subtype.val
  have hFV : ∀ v ∈ F, v ∈ V := fun v hv => by
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hv
    exact z.2
  have hFinL : ∀ v ∈ F, Line M (L v) v ∧ c ∉ L v ∧ IsConnected (L v) :=
    fun v hv => hL v (hFV v hv)
  refine ⟨⋂ v ∈ F, connectedComponentIn (L v)ᶜ c,
    isOpen_biInter_finset fun v hv => (hFinL v hv).1.1.isOpen_compl.connectedComponentIn,
    mem_iInter₂.mpr fun v hv => mem_connectedComponentIn (hFinL v hv).2.1,
    ?_, open_conn hJ hM hMcompact hMc hc F hFinL
      (fun v hv u hu huv => hd v (hFV v hv) u (hFV u hu) huv)
      (fun v hv => h1 v (hFV v hv))⟩
  intro y hy
  apply hWU
  by_contra hyW
  exact Set.disjoint_left.mp hs ⟨hy.1, hyW⟩
    (mem_iInter₂.mpr fun v hv =>
      Or.inl (mem_iInter₂.mp hy.2 v (Finset.mem_image_of_mem Subtype.val hv)))

end OpenCut
end GeneralMultibrot.CutTopology

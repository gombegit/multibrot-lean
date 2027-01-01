/-
SPDX-License-Identifier: Apache-2.0
Local connectedness of the actual finite regulated hull boundary.
This is a finite physical topology theorem, not a local-connectedness
assumption on the Julia or Multibrot parameter set.
-/
module

public import GeneralMultibrot.FinalTopology
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

open Set Filter Topology Function
open scoped Classical

namespace GeneralMultibrot.FiniteHullBoundary

noncomputable section

set_option linter.style.haveILetI false

/-- Quotient images of locally connected spaces are locally connected.
The inverse image of a component of an open set is a union of open
components; this does not require injectivity on an arc's endpoints. -/
theorem locallyConnected_of_quotient {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [LocallyConnectedSpace X] {f : X→Y}
    (hf : IsQuotientMap f) : LocallyConnectedSpace Y := by
  apply locallyConnectedSpace_iff_connectedComponentIn_open.mpr
  intro U hU y hy
  rw [←hf.isCoinducing.isOpen_preimage]
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hx' : f x∈connectedComponentIn U y := hx
  have hxU : x∈f⁻¹' U := connectedComponentIn_subset U y hx'
  let W := connectedComponentIn (f⁻¹' U) x
  have hWopen : IsOpen W := (hU.preimage hf.continuous).connectedComponentIn
  have hWx : x∈W := mem_connectedComponentIn hxU
  have hP : IsPreconnected (f '' W) := isPreconnected_connectedComponentIn.image _
    hf.continuous.continuousOn
  have hs : f '' W⊆U := by
    rintro _ ⟨z,hz,rfl⟩
    exact connectedComponentIn_subset (f⁻¹' U) x hz
  have hsub : f '' W⊆connectedComponentIn U (f x) :=
    hP.subset_connectedComponentIn (mem_image_of_mem f hWx) hs
  rw [←connectedComponentIn_eq hx'] at hsub
  exact mem_of_superset (hWopen.mem_nhds hWx)
    (fun z hz=>hsub (mem_image_of_mem f hz))

theorem locallyConnected_of_compact_surjection {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace X] [T2Space Y] [LocallyConnectedSpace X]
    {f : X→Y} (hc : Continuous f) (hs : Surjective f) : LocallyConnectedSpace Y :=
  locallyConnected_of_quotient (hc.isClosedMap.isQuotientMap hc hs)

/-- The image of a compact locally connected parametrizing space in a
Hausdorff ambient space is locally connected in its actual subtype topology. -/
theorem locallyConnected_range {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace X] [T2Space Y] [LocallyConnectedSpace X]
    {f : X→Y} (hc : Continuous f) : LocallyConnectedSpace (range f) := by
  let g : X → range f := fun x=>⟨f x,mem_range_self x⟩
  have hg : Continuous g := hc.subtype_mk _
  have hs : Surjective g := by
    rintro ⟨y,⟨x,rfl⟩⟩; exact ⟨x,rfl⟩
  exact locallyConnected_of_compact_surjection hg hs

/-- In particular a physical continuous parametrized compact arc or
closed loop has locally connected image. -/
theorem locallyConnected_parametrized_interval {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f : unitInterval→Y} (hc : Continuous f) : LocallyConnectedSpace (range f) := by
  letI : LocallyPathConnectedSpace unitInterval :=
    Convex.locallyPathConnectedSpace ℝ (convex_Icc (0:ℝ) 1)
  exact locallyConnected_range hc

/-- Finite closed covers by locally connected pieces yield local
connectedness. Inactive pieces are excluded by a common open
neighborhood; connected neighborhoods in active pieces all share x. -/
theorem locallyConnected_finite_closed_cover {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (A : ι→Set X) (hA : ∀ i, IsClosed (A i)) (hcover : (⋃ i,A i)=univ)
    (hLC : ∀ i, LocallyConnectedSpace (A i)) : LocallyConnectedSpace X := by
  apply GeneralMultibrot.locallyConnectedSpace_of_connectedNeighborhoods
  intro x U hU
  have hxU := mem_of_mem_nhds hU
  have hlocal (i : ι) : ∃ O V : Set X, IsOpen O ∧ x∈O ∧ IsPreconnected V ∧ x∈V ∧
      V⊆U ∧ O∩A i⊆V := by
    by_cases hx : x∈A i
    · let y : A i := ⟨x,hx⟩
      letI := hLC i
      have hUy : Subtype.val ⁻¹' U ∈ 𝓝 y :=
        continuous_subtype_val.continuousAt hU
      obtain ⟨W,hW,hWp,hWU⟩ :=
        (GeneralMultibrot.locallyConnectedSpace_iff_connectedNeighborhoods (X:=A i)).mp
          (hLC i) y _ hUy
      obtain ⟨O',hO',hO'W⟩ := (mem_nhds_subtype (A i) y W).mp hW
      obtain ⟨O,hOO',hOp,hxO⟩ := mem_nhds_iff.mp hO'
      refine ⟨O,Subtype.val '' W,hOp,hxO,
        hWp.image _ continuous_subtype_val.continuousOn,
        ⟨y,mem_of_mem_nhds hW,rfl⟩,?_,?_⟩
      · rintro _ ⟨z,hz,rfl⟩
        exact hWU hz
      · intro z hz
        exact ⟨⟨z,hz.2⟩,hO'W (hOO' hz.1),rfl⟩
    · refine ⟨(A i)ᶜ,{x},(hA i).isOpen_compl,hx,isPreconnected_singleton,rfl,
        singleton_subset_iff.mpr hxU,?_⟩
      intro z hz
      exact (hz.1 hz.2).elim
  choose O V hO hOx hVp hVx hVU hOV using hlocal
  have hAll : IsOpen (⋂ i,O i) := isOpen_iInter_of_finite hO
  have hAllx : x∈⋂ i,O i := mem_iInter.mpr hOx
  have hsub : (⋂ i,O i) ⊆ ⋃ i,V i := by
    intro z hz
    have hzA : z∈⋃ i,A i := hcover.symm ▸ mem_univ z
    obtain ⟨i,hi⟩ := mem_iUnion.mp hzA
    exact mem_iUnion.mpr ⟨i,hOV i ⟨mem_iInter.mp hz i,hi⟩⟩
  exact ⟨⋃ i,V i,mem_of_superset (hAll.mem_nhds hAllx) hsub,
    isPreconnected_iUnion ⟨x,mem_iInter.mpr hVx⟩ hVp,iUnion_subset hVU⟩

/-- A closed piece of a cover, regarded inside the union, has exactly
its original ambient subtype topology. -/
def coverPieceHomeo {X : Type*} [TopologicalSpace X] {A T : Set X} (h : A⊆T) :
    {z : T // z.val∈A} ≃ₜ A where
  toFun z := ⟨z.val.val,z.property⟩
  invFun z := ⟨⟨z.val,h z.property⟩,z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- A finite union of closed locally connected pieces is locally
connected in the ambient subtype topology; disjointness is not needed. -/
theorem locallyConnected_finite_closed_union {X ι : Type*}
    [TopologicalSpace X] [Finite ι] (A : ι→Set X) (hA : ∀ i,IsClosed (A i))
    (hLC : ∀ i,LocallyConnectedSpace (A i)) : LocallyConnectedSpace (⋃ i,A i) := by
  let T := ⋃ i,A i
  let B (i : ι) : Set T := Subtype.val ⁻¹' A i
  have hB : ∀ i,IsClosed (B i) := fun i=>(hA i).preimage continuous_subtype_val
  have hBc : (⋃ i,B i)=univ := by
    ext z
    simp only [mem_iUnion,mem_univ,iff_true]
    obtain ⟨i,hi⟩ := mem_iUnion.mp z.property
    exact ⟨i,hi⟩
  have hBLC (i : ι) : LocallyConnectedSpace (B i) := by
    letI := hLC i
    exact (coverPieceHomeo (subset_iUnion A i)).locallyConnectedSpace
  exact locallyConnected_finite_closed_cover B hB hBc hBLC

/-- The interior of finitely many pairwise disjoint closed sets is the
union of their interiors. This excludes any "new" hidden interior at
a junction of distinct physical disks. -/
theorem interior_disjoint_closed_union {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (A : ι→Set X) (hA : ∀ i,IsClosed (A i))
    (hd : ∀ i j, i≠j → Disjoint (A i) (A j)) :
    interior (⋃ i,A i)=⋃ i,interior (A i) := by
  letI := Fintype.ofFinite ι
  have h (s : Finset ι) : interior (⋃ i∈s,A i)=⋃ i∈s,interior (A i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha hs =>
      simp only [Finset.set_biUnion_insert]
      have hclosed : IsClosed (⋃ i∈s,A i) := s.finite_toSet.isClosed_biUnion
        (fun i _=>hA i)
      have hdisj : Disjoint (A a) (⋃ i∈s,A i) :=
        disjoint_iUnion₂_right.mpr fun i hi=>hd a i (fun h=>ha (h.symm ▸ hi))
      rw [interior_union_of_disjoint_closure
        (by rwa [(hA a).closure_eq,hclosed.closure_eq]),hs]
  simpa using h Finset.univ

/-- A finite union of closed sets with empty interiors still has empty
interior (no Baire theorem or measure hypothesis is needed). -/
theorem interior_thin_closed_union {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (L : ι→Set X) (hL : ∀ i,IsClosed (L i)) (hE : ∀ i,interior (L i)=∅) :
    interior (⋃ i,L i)=∅ := by
  letI := Fintype.ofFinite ι
  have h (s : Finset ι) : interior (⋃ i∈s,L i)=∅ := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha hs =>
      rw [Finset.set_biUnion_insert,interior_union_isClosed_of_interior_empty (hL a) hs,hE a]
  simpa using h Finset.univ

/-- Exact physical frontier of a finite regulated hull made of
pairwise disjoint closed disks and finitely many closed thin connector
arcs outside the disk interiors. -/
theorem frontier_finite_disk_arc_hull {X ι κ : Type*} [TopologicalSpace X]
    [Finite ι] [Finite κ] (C : ι→Set X) (L : κ→Set X)
    (hC : ∀ i,IsClosed (C i)) (hd : ∀ i j,i≠j→Disjoint (C i) (C j))
    (hL : ∀ j,IsClosed (L j)) (hE : ∀ j,interior (L j)=∅)
    (hAvoid : ∀ i j,Disjoint (interior (C i)) (L j)) :
    frontier ((⋃ i,C i)∪⋃ j,L j)=(⋃ i,frontier (C i))∪⋃ j,L j := by
  have hCc : IsClosed (⋃ i,C i) := isClosed_iUnion_of_finite hC
  have hLc : IsClosed (⋃ j,L j) := isClosed_iUnion_of_finite hL
  have hInt := interior_thin_closed_union L hL hE
  rw [frontier, (hCc.union hLc).closure_eq,
    interior_union_isClosed_of_interior_empty hCc hInt,interior_disjoint_closed_union C hC hd]
  ext x
  constructor
  · rintro ⟨(hx|hx),hn⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact Or.inl (mem_iUnion.mpr ⟨i,by
        rw [frontier,(hC i).closure_eq]
        exact ⟨hi,fun h=>hn (mem_iUnion.mpr ⟨i,h⟩)⟩⟩)
    · exact Or.inr hx
  · intro hx
    rcases hx with hx|hx
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      rw [frontier,(hC i).closure_eq] at hi
      refine ⟨Or.inl (mem_iUnion.mpr ⟨i,hi.1⟩),?_⟩
      intro bad
      obtain ⟨k,hk⟩ := mem_iUnion.mp bad
      by_cases he : k=i
      · exact hi.2 (he ▸ hk)
      · exact disjoint_left.1 (hd k i he) (interior_subset hk) hi.1
    · refine ⟨Or.inr hx,?_⟩
      intro bad
      obtain ⟨i,hi⟩ := mem_iUnion.mp bad
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact disjoint_left.1 (hAvoid i j) hi hj

/-- The actual finite regulated hull frontier is locally connected as
soon as its constituent physical disk boundaries and external arcs
are locally connected. No connectedness theorem for the Julia set is used. -/
theorem locallyConnected_frontier_finite_disk_arc_hull {X ι κ : Type*} [TopologicalSpace X]
    [Finite ι] [Finite κ] (C : ι→Set X) (L : κ→Set X)
    (hC : ∀ i,IsClosed (C i)) (hd : ∀ i j,i≠j→Disjoint (C i) (C j))
    (hL : ∀ j,IsClosed (L j)) (hE : ∀ j,interior (L j)=∅)
    (hAvoid : ∀ i j,Disjoint (interior (C i)) (L j))
    (hLC : ∀ i,LocallyConnectedSpace (frontier (C i)))
    (hLL : ∀ j,LocallyConnectedSpace (L j)) :
    LocallyConnectedSpace (frontier ((⋃ i,C i)∪⋃ j,L j)) := by
  rw [frontier_finite_disk_arc_hull C L hC hd hL hE hAvoid]
  let A : ι⊕κ→Set X := Sum.elim (fun i=>frontier (C i)) L
  have hEq : (⋃ k,A k)=(⋃ i,frontier (C i))∪⋃ j,L j := by
    ext x; constructor
    · intro h
      obtain ⟨k,hk⟩ := mem_iUnion.mp h
      cases k with
      | inl i => exact Or.inl (mem_iUnion.mpr ⟨i,hk⟩)
      | inr j => exact Or.inr (mem_iUnion.mpr ⟨j,hk⟩)
    · rintro (h|h)
      · obtain ⟨i,hi⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨Sum.inl i,hi⟩
      · obtain ⟨j,hj⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨Sum.inr j,hj⟩
  rw [←hEq]
  letI := Fintype.ofFinite ι
  letI := Fintype.ofFinite κ
  apply locallyConnected_finite_closed_union A
  · intro k
    cases k with
    | inl i => exact isClosed_frontier
    | inr j => exact hL j
  · intro k
    cases k with
    | inl i => exact hLC i
    | inr j => exact hLL j

/-- A simple actual planar arc has empty interior. If an interior
parameter landed at the centre of a disk in its image, a small circle
would have connected preimage meeting both sides of that parameter
but omitting the parameter itself, impossible by the intermediate
value property. No planar arc-thinness or measure-zero assumption. -/
theorem simple_arc_interior_empty {γ : unitInterval→ℂ}
    (hc : Continuous γ) (hi : Injective γ) : interior (range γ)=∅ := by
  have hRank : 1<Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
  have hNo (t : unitInterval) (ht₀ : (0:unitInterval)<t) (ht₁ : t<1) :
      γ t∉interior (range γ) := by
    intro hbad
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.1 isOpen_interior (γ t) hbad
    let g : unitInterval→ℝ := fun u=>dist (γ u) (γ t)
    have hg : Continuous g := hc.dist continuous_const
    have hg₀ : 0<g 0 := dist_pos.mpr (fun he=>ht₀.ne (hi he))
    have hg₁ : 0<g 1 := dist_pos.mpr (fun he=>ht₁.ne (hi he).symm)
    have hgt : g t=0 := dist_self _
    let ρ := min (ε/2) (min (g 0/2) (g 1/2))
    have hρ : 0<ρ := lt_min (half_pos hε) (lt_min (half_pos hg₀) (half_pos hg₁))
    have hρε : ρ<ε := by dsimp [ρ]; linarith [min_le_left (ε/2) (min (g 0/2) (g 1/2))]
    have hρ₀ : ρ<g 0 := by
      dsimp [ρ]
      linarith [(min_le_right (ε/2) (min (g 0/2) (g 1/2))).trans (min_le_left (g 0/2) (g 1/2))]
    have hρ₁ : ρ<g 1 := by
      dsimp [ρ]
      linarith [(min_le_right (ε/2) (min (g 0/2) (g 1/2))).trans (min_le_right (g 0/2) (g 1/2))]
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc' ht₀.le hg.continuousOn
      (show ρ∈Icc (g t) (g 0) from ⟨hgt.symm ▸ hρ.le,hρ₀.le⟩)
    obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc ht₁.le hg.continuousOn
      (show ρ∈Icc (g t) (g 1) from ⟨hgt.symm ▸ hρ.le,hρ₁.le⟩)
    have hs : Metric.sphere (γ t) ρ⊆range γ := fun z hz=>
      interior_subset (hball (Metric.mem_ball.mpr ((Metric.mem_sphere.mp hz).trans_lt hρε)))
    have hpre : IsPreconnected (γ ⁻¹' Metric.sphere (γ t) ρ) :=
      (isPreconnected_sphere hRank (γ t) ρ).preimage_of_isClosedMap hi hc.isClosedMap hs
    have htu : t∈Icc u v := ⟨hu.2,hv.1⟩
    have hm := hpre.ordConnected.out
      (show u∈γ⁻¹' Metric.sphere (γ t) ρ from Metric.mem_sphere.mpr he)
      (show v∈γ⁻¹' Metric.sphere (γ t) ρ from Metric.mem_sphere.mpr hv') htu
    have hz : dist (γ t) (γ t)=ρ := Metric.mem_sphere.mp hm
    rw [dist_self] at hz
    exact hρ.ne' hz.symm
  have hsub : interior (range γ)⊆{γ 0,γ 1} := by
    intro z hz
    obtain ⟨t,rfl⟩ := interior_subset hz
    have ht₀ : (0:unitInterval)≤t := unitInterval.nonneg t
    have ht₁ : t≤1 := unitInterval.le_one t
    rcases ht₀.eq_or_lt with h|h
    · exact Or.inl (by rw [←h])
    · rcases ht₁.eq_or_lt with h'|h'
      · exact Or.inr (by rw [h']; exact mem_singleton _)
      · exact (hNo t h h' hz).elim
  have hpair : interior ({γ 0,γ 1}:Set ℂ)=∅ := by
    rw [interior_eq_compl_closure_compl,((toFinite ({γ 0,γ 1}:Set ℂ)).countable.dense_compl ℝ).closure_eq]
    exact compl_univ
  have hp := interior_mono hsub
  rw [isOpen_interior.interior_eq,hpair] at hp
  exact subset_empty_iff.mp hp

/-- The finite physical model supplies simple actual parameterized arcs
and closed disk boundary loops. Their local connectedness and arc
thinness are all proved, so the finite model's frontier is locally
connected without a standalone topological assumption. -/
theorem locallyConnected_frontier_parametrized_hull {ι κ : Type*} [Finite ι] [Finite κ]
    (C : ι→Set ℂ) (b : ι→unitInterval→ℂ) (γ : κ→unitInterval→ℂ)
    (hC : ∀ i,IsClosed (C i)) (hd : ∀ i j,i≠j→Disjoint (C i) (C j))
    (hb : ∀ i,Continuous (b i)) (hbRange : ∀ i,range (b i)=frontier (C i))
    (hγ : ∀ j,Continuous (γ j)) (hi : ∀ j,Injective (γ j))
    (hAvoid : ∀ i j,Disjoint (interior (C i)) (range (γ j))) :
    LocallyConnectedSpace (frontier ((⋃ i,C i)∪⋃ j,range (γ j))) := by
  apply locallyConnected_frontier_finite_disk_arc_hull C (fun j=>range (γ j)) hC hd
    (fun j=>(isCompact_range (hγ j)).isClosed)
    (fun j=>simple_arc_interior_empty (hγ j) (hi j)) hAvoid _ _
  · intro i
    rw [←hbRange i]
    exact locallyConnected_parametrized_interval (hb i)
  · exact fun j=>locallyConnected_parametrized_interval (hγ j)

/-- A finite closed cover of a connected set has a connected contact
graph (closed-set version). This is proved by the separation induced
by a putative disconnected graph, rather than by assuming incidence. -/
theorem finite_closed_contacts_connected {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (A : ι→Set X) (hA : ∀ i,IsClosed (A i)) (hne : ∀ i,(A i).Nonempty)
    (hConn : IsPreconnected (⋃ i,A i)) (i j : ι) :
    Relation.ReflTransGen (fun a b=>(A a∩A b).Nonempty) i j := by
  by_contra hNo
  let S : Set ι := {k | Relation.ReflTransGen (fun a b=>(A a∩A b).Nonempty) i k}
  let U : Set X := ⋃ k∈S,A k
  let V : Set X := ⋃ k∈Sᶜ,A k
  have hSplit : (⋃ k,A k)=U∪V := iSup_split A (·∈S)
  have hU : IsClosed U := (toFinite S).isClosed_biUnion fun k _=>hA k
  have hV : IsClosed V := (toFinite Sᶜ).isClosed_biUnion fun k _=>hA k
  obtain ⟨x,hx⟩ := hne i
  obtain ⟨y,hy⟩ := hne j
  have hSi : i∈S := Relation.ReflTransGen.refl
  have hSj : j∈Sᶜ := hNo
  obtain ⟨z,_,hzU,hzV⟩ := isPreconnected_closed_iff.1 hConn U V hU hV
    hSplit.le ⟨x,mem_iUnion_of_mem i hx,mem_iUnion₂_of_mem hSi hx⟩
    ⟨y,mem_iUnion_of_mem j hy,mem_iUnion₂_of_mem hSj hy⟩
  obtain ⟨k,hk,hzk⟩ := mem_iUnion₂.mp hzU
  obtain ⟨l,hl,hzl⟩ := mem_iUnion₂.mp hzV
  exact hl (hk.tail ⟨z,hzk,hzl⟩)

/-- Replacing the closed pieces of a preconnected finite cover by
preconnected boundary pieces which retain every contact also retains
preconnectedness of the whole union. -/
theorem connected_union_of_contact_preservation {X ι : Type*}
    [TopologicalSpace X] [Finite ι] {A B : ι→Set X}
    (hA : ∀ i,IsClosed (A i)) (hne : ∀ i,(A i).Nonempty)
    (hConn : IsPreconnected (⋃ i,A i)) (hBp : ∀ i,IsPreconnected (B i))
    (hPres : ∀ i j,(A i∩A j).Nonempty → (B i∩B j).Nonempty) :
    IsPreconnected (⋃ i,B i) := by
  apply IsPreconnected.iUnion_of_reflTransGen hBp
  intro i j
  exact (Relation.ReflTransGen.mono (fun a b=>hPres a b)) i j
    (finite_closed_contacts_connected A hA hne hConn i j)

/-- For the actual finite regulated hull, replacing each pairwise
disjoint physical closed disk by its connected boundary retains every
intersection with the connectors (which avoid all disk interiors).
Hence a connected hull has connected frontier. -/
theorem preconnected_frontier_disk_arc_hull {X ι κ : Type*} [TopologicalSpace X]
    [Finite ι] [Finite κ] (C : ι→Set X) (L : κ→Set X)
    (hC : ∀ i,IsClosed (C i)) (hd : ∀ i j,i≠j→Disjoint (C i) (C j))
    (hL : ∀ j,IsClosed (L j)) (hE : ∀ j,interior (L j)=∅)
    (hAvoid : ∀ i j,Disjoint (interior (C i)) (L j))
    (hBdry : ∀ i,IsConnected (frontier (C i))) (hArc : ∀ j,IsConnected (L j))
    (hConn : IsPreconnected ((⋃ i,C i)∪⋃ j,L j)) :
    IsPreconnected (frontier ((⋃ i,C i)∪⋃ j,L j)) := by
  rw [frontier_finite_disk_arc_hull C L hC hd hL hE hAvoid]
  letI := Fintype.ofFinite ι
  letI := Fintype.ofFinite κ
  let A : ι⊕κ→Set X := Sum.elim C L
  let B : ι⊕κ→Set X := Sum.elim (fun i=>frontier (C i)) L
  have hunion {F : ι→Set X} {G : κ→Set X} :
      (⋃ k,Sum.elim F G k)=(⋃ i,F i)∪⋃ j,G j := by
    ext x
    constructor
    · intro h
      obtain ⟨k,hk⟩ := mem_iUnion.mp h
      cases k with
      | inl i => exact Or.inl (mem_iUnion.mpr ⟨i,hk⟩)
      | inr j => exact Or.inr (mem_iUnion.mpr ⟨j,hk⟩)
    · rintro (h|h)
      · obtain ⟨i,hi⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨Sum.inl i,hi⟩
      · obtain ⟨j,hj⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨Sum.inr j,hj⟩
  have hAc (k : ι⊕κ) : IsClosed (A k) := by cases k with | inl i=>exact hC i | inr j=>exact hL j
  have hAne (k : ι⊕κ) : (A k).Nonempty := by
    cases k with
    | inl i => exact (hBdry i).nonempty.mono (frontier_subset_closure.trans (hC i).closure_eq.subset)
    | inr j => exact (hArc j).nonempty
  have hBp (k : ι⊕κ) : IsPreconnected (B k) := by
    cases k with
    | inl i => exact (hBdry i).isPreconnected
    | inr j => exact (hArc j).isPreconnected
  have hAconn : IsPreconnected (⋃ k,A k) := by simpa [A,hunion] using hConn
  have hPres (a b : ι⊕κ) (h : (A a∩A b).Nonempty) : (B a∩B b).Nonempty := by
    rcases a with i|i <;> rcases b with j|j
    · by_cases hij : i=j
      · subst j
        exact (hBdry i).nonempty.mono (fun x hx=>⟨hx,hx⟩)
      · obtain ⟨x,hx,hy⟩ := h
        exact (disjoint_left.1 (hd i j hij) hx hy).elim
    · obtain ⟨x,hx,hy⟩ := h
      exact ⟨x, (show x∈frontier (C i) from by
        rw [frontier,(hC i).closure_eq]; exact ⟨hx,fun hn=>disjoint_left.1 (hAvoid i j) hn hy⟩),hy⟩
    · obtain ⟨x,hx,hy⟩ := h
      exact ⟨x,hx,(show x∈frontier (C j) from by
        rw [frontier,(hC j).closure_eq]; exact ⟨hy,fun hn=>disjoint_left.1 (hAvoid j i) hn hx⟩)⟩
    · exact h
  have hBconn := connected_union_of_contact_preservation hAc hAne hAconn hBp hPres
  simpa [B,hunion] using hBconn

end
end GeneralMultibrot.FiniteHullBoundary

/-
SPDX-License-Identifier: Apache-2.0
Finite disk-cut subdivision of genuine regulated arcs, by endpoints of
their exact closed interval preimages. Independent of the degree and
without a finite physical graph assumption.
-/
module
public import GeneralMultibrot.PrimitiveRegulatedCore
public import GeneralMultibrot.FiniteHullBoundary

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.PrimitiveRegulatedCore
open GeneralMultibrot.FiniteHullBoundary
open scoped Classical

namespace GeneralMultibrot.PrimitiveArcTrim
noncomputable section
set_option maxHeartbeats 5000000

/-- A physical regulated arc meets a genuine closed Fatou phase in
a compact connected interval of its own parameter. -/
theorem closed_phase_parameter_interval {K : Set ℂ} {φ : Set ℂ→ℂ→ℂ}
    (H : Cont K φ) {V : Set ℂ} (hV : Comp K V)
    {γ : ℝ→ℂ} {a b : ℝ} (hab : a≤b) (hc : ContinuousOn γ (Icc a b))
    (hi : InjOn γ (Icc a b)) (hK : MapsTo γ (Icc a b) K) :
    ∃ u∈Icc a b,∃ v∈Icc a b,
      Icc a b∩γ ⁻¹' closure V=∅ ∨ Icc a b∩γ ⁻¹' closure V=Icc u v := by
  let J := Icc a b∩γ ⁻¹' closure V
  by_cases hne : J.Nonempty
  · have hJ : IsCompact J := isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closure) inter_subset_left
    obtain ⟨u,hu,huMin⟩ := hJ.exists_isLeast hne
    obtain ⟨v,hv,hvMax⟩ := hJ.exists_isGreatest hne
    refine ⟨u,hu.1,v,hv.1,Or.inr ?_⟩
    ext t
    constructor
    · intro ht
      exact ⟨huMin ht,hvMax ht⟩
    · intro ht
      have htAB : t∈Icc a b := ⟨hu.1.1.trans ht.1,ht.2.trans hv.1.2⟩
      exact ⟨htAB,H.ordConn hV hc hi hK hu.1 hv.1 hu.2 hv.2 ht.1 ht.2⟩
  · exact ⟨a,left_mem_Icc.2 hab,b,right_mem_Icc.2 hab,Or.inl (not_nonempty_iff_eq_empty.1 hne)⟩

/-- A finite set of interval endpoints provides a finite actual
subarc family avoiding interiors of all the specified closed disks.
The original arc is covered by these subarcs together with the disks. -/
theorem finite_trimmed_subarcs {ι : Type*} [Finite ι] {K : Set ℂ}
    {φ : Set ℂ→ℂ→ℂ} (H : Cont K φ) {x y : ℂ} {A : Set ℂ}
    (hA : Arc x y A) (hAK : A⊆K) (V : ι→Set ℂ) (hV : ∀ i,Comp K (V i)) :
    ∃ L : Set (Set ℂ),L.Finite ∧
      (∀ B∈L,B⊆A ∧ (∀ i,Disjoint (interior (closure (V i))) B) ∧ ∃ s t : ℂ,Arc s t B) ∧
      A⊆(⋃ i,closure (V i))∪⋃ B∈L,B := by
  obtain ⟨γ,a,b,hab,hc,hi,rfl,rfl,rfl⟩ := hA
  let J : ι→Set ℝ := fun i=>Icc a b∩γ ⁻¹' closure (V i)
  have hK : MapsTo γ (Icc a b) K := fun t ht=>hAK (mem_image_of_mem γ ht)
  have hJ : ∀ i,∃ s∈Icc a b,∃ t∈Icc a b,J i=∅∨J i=Icc s t := fun i=>
    closed_phase_parameter_interval H (hV i) hab hc hi hK
  choose lo hlo up hup hEq using hJ
  let E : Set ℝ := ({a,b}:Set ℝ)∪⋃ i,({lo i,up i}:Set ℝ)
  have hEf : E.Finite := (finite_singleton _ |>.insert _).union
    (finite_iUnion fun i=>(finite_singleton (up i)).insert (lo i))
  have hEAB : E⊆Icc a b := by
    rintro t (h|h)
    · simp only [mem_insert_iff,mem_singleton_iff] at h
      rcases h with rfl|rfl
      · exact left_mem_Icc.2 hab
      · exact right_mem_Icc.2 hab
    · obtain ⟨i,hi'⟩ := mem_iUnion.1 h
      simp only [mem_insert_iff,mem_singleton_iff] at hi'
      rcases hi' with rfl|rfl
      · exact hlo i
      · exact hup i
  have haE : a∈E := Or.inl (Or.inl rfl)
  have hbE : b∈E := Or.inl (Or.inr rfl)
  have hloE (i : ι) : lo i∈E := Or.inr (mem_iUnion.2 ⟨i,Or.inl rfl⟩)
  have hupE (i : ι) : up i∈E := Or.inr (mem_iUnion.2 ⟨i,Or.inr rfl⟩)
  let C : Set (ℝ×ℝ) := {uv | uv.1∈E ∧ uv.2∈E ∧ uv.1≤uv.2 ∧
    ∀ i,Disjoint (interior (closure (V i))) (γ '' Icc uv.1 uv.2)}
  let L := (fun uv : ℝ×ℝ=>γ '' Icc uv.1 uv.2) '' C
  have hCf : C.Finite := (hEf.prod hEf).subset fun uv h=>⟨h.1,h.2.1⟩
  refine ⟨L,hCf.image _,?_,?_⟩
  · rintro B ⟨⟨s,t⟩,hs, rfl⟩
    have hsAB := hEAB hs.1
    have htAB := hEAB hs.2.1
    refine ⟨image_mono (Icc_subset_Icc hsAB.1 htAB.2),hs.2.2.2,γ s,γ t,
      Arc.of_param hc hi hsAB.1 hs.2.2.1 htAB.2⟩
  · rintro w ⟨r,hr,rfl⟩
    by_cases hin : γ r∈⋃ i,closure (V i)
    · exact Or.inl hin
    · apply Or.inr
      have hnJ (i : ι) : r∉J i := fun h=>hin (mem_iUnion.2 ⟨i,h.2⟩)
      by_cases hrE : r∈E
      · have hC : (r,r)∈C := ⟨hrE,hrE,le_rfl,fun i=>Set.disjoint_left.2 (by
          intro z hz hz'
          obtain ⟨v,hv,rfl⟩ := hz'
          have he : v=r := le_antisymm hv.2 hv.1
          subst v
          exact hnJ i ⟨hr,(show γ r∈closure (V i) from interior_subset hz)⟩)⟩
        exact mem_iUnion₂.2 ⟨_,⟨(r,r),hC,rfl⟩,mem_image_of_mem γ ⟨le_rfl,le_rfl⟩⟩
      · have hE1 : (E∩Iic r).Nonempty := ⟨a,haE,hr.1⟩
        have hE2 : (E∩Ici r).Nonempty := ⟨b,hbE,hr.2⟩
        obtain ⟨s,hs,hsmax⟩ := (hEf.subset inter_subset_left).isCompact.exists_isGreatest hE1
        obtain ⟨t,ht,htmin⟩ := (hEf.subset inter_subset_left).isCompact.exists_isLeast hE2
        have hsr : s<r := lt_of_le_of_ne hs.2 (fun h=>hrE (h ▸ hs.1))
        have hrt : r<t := lt_of_le_of_ne ht.2 (fun h=>hrE (h ▸ ht.1))
        have hstAB : Icc s t⊆Icc a b := Icc_subset_Icc (hEAB hs.1).1 (hEAB ht.1).2
        have hNo : ∀ v∈Ioo s t,∀ i,v∉J i := by
          intro v hv i hvi
          rcases hEq i with he|he
          · rw [he] at hvi;exact hvi
          · rw [he] at hvi
            by_cases hvr : v≤r
            · have hUp : up i<r := by
                by_contra! hu
                apply hnJ i
                rw [he]
                exact ⟨hvi.1.trans hvr,hu⟩
              exact (not_le_of_gt hv.1) (hvi.2.trans (hsmax ⟨hupE i,hUp.le⟩))
            · have hLo : r<lo i := by
                by_contra! hl
                apply hnJ i
                rw [he]
                exact ⟨hl,(le_of_lt (lt_of_not_ge hvr)).trans hvi.2⟩
              exact (not_le_of_gt hv.2) ((htmin ⟨hloE i,hLo.le⟩).trans hvi.1)
        have hAvoid : ∀ i,Disjoint (interior (closure (V i))) (γ '' Icc s t) := by
          intro i
          apply Set.disjoint_left.2
          rintro z hz ⟨v,hv,rfl⟩
          have hO : IsOpen (interior (closure (V i))) := isOpen_interior
          have hcont := (hc.mono hstAB) v hv
          have hN : γ ⁻¹' interior (closure (V i))∈𝓝[Icc s t] v :=
            hcont.preimage_mem_nhdsWithin (hO.mem_nhds hz)
          have hcl : v∈closure (Ioo s t) := by rw [closure_Ioo (hsr.trans hrt).ne];exact hv
          have hn : (γ ⁻¹' interior (closure (V i))∩Icc s t)∈𝓝[Ioo s t] v :=
            nhdsWithin_mono _ Ioo_subset_Icc_self (inter_mem hN self_mem_nhdsWithin)
          have hvF := mem_closure_iff_frequently.1 hcl
          obtain ⟨v',hv',hvO⟩ := (hvF.and_eventually (eventually_nhdsWithin_iff.1 hn)).exists
          exact hNo v' hv' i ⟨hstAB (Ioo_subset_Icc_self hv'),(show γ v'∈closure (V i) from interior_subset ((hvO hv').1))⟩
        have hC : (s,t)∈C := ⟨hs.1,ht.1,(hsr.trans hrt).le,hAvoid⟩
        exact mem_iUnion₂.2 ⟨_,⟨(s,t),hC,rfl⟩,mem_image_of_mem γ ⟨hs.2,ht.2⟩⟩

end
end GeneralMultibrot.PrimitiveArcTrim

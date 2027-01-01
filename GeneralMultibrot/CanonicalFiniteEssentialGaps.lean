/-
Private general-degree Multibrot. AL4.3's finiteness of essential
contact gaps: positive-length gaps cannot occur infinitely many times,
and small actual physical path excursions are confined to one chosen
hole collar. This is a continuous-path statement, not a count of
assumed combinatorial pieces, and allows infinitely many tiny gaps.
-/
module
public import GeneralMultibrot.CanonicalFanExcursions
public import GeneralMultibrot.CanonicalShortConnectedExcursion

@[expose] public section
open Set Filter Topology Metric Function Complex unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
set_option maxHeartbeats 1800000

def actualContactGaps (C : Set I) : Set (I×I) :=
  {st | st.1∈C ∧ st.2∈C ∧ st.1<st.2 ∧ ∀ u∈Ioo st.1 st.2,u∉C}

lemma actual_gaps_same_start {C : Set I} {a b : I×I}
    (ha : a∈actualContactGaps C) (hb : b∈actualContactGaps C) (he : a.1=b.1) : a=b := by
  apply Prod.ext he
  rcases lt_trichotomy a.2 b.2 with h|h|h
  · exact False.elim (hb.2.2.2 a.2 ⟨he ▸ ha.2.2.1,h⟩ ha.2.1)
  · exact h
  · exact False.elim (ha.2.2.2 b.2 ⟨he.symm ▸ hb.2.2.1,h⟩ hb.2.1)

lemma actual_gaps_ordered {C : Set I} {a b : I×I}
    (ha : a∈actualContactGaps C) (hb : b∈actualContactGaps C) (he : a.1<b.1) :
    a.2≤b.1 := by
  by_contra! hn
  exact ha.2.2.2 b.1 ⟨he,hn⟩ hb.1

/-- Exact finiteness of genuinely long distinct consecutive-contact
gaps, by their normalized integer start bin. No closedness hypothesis
is needed even for this count. -/
theorem actual_finite_long_contact_gaps (C : Set I) {δ : ℝ} (hδ : 0<δ) :
    {st : I×I | st∈actualContactGaps C∧δ≤(st.2:ℝ)-(st.1:ℝ)}.Finite := by
  let L : Set (I×I) := {st | st∈actualContactGaps C∧δ≤(st.2:ℝ)-(st.1:ℝ)}
  let f : I×I→ℤ := fun st=>⌊(st.1:ℝ)/δ⌋
  have hf : MapsTo f L (Icc 0 ⌊(1:ℝ)/δ⌋) := by
    intro st hst
    refine ⟨Int.floor_nonneg.mpr (div_nonneg st.1.2.1 hδ.le),?_⟩
    exact Int.floor_mono (div_le_div_of_nonneg_right st.1.2.2 hδ.le)
  have hlt {a b : I×I} (ha : a∈L) (hb : b∈L) (he : a.1<b.1) : f a<f b := by
    have hab : (a.2:ℝ)≤(b.1:ℝ) := actual_gaps_ordered ha.1 hb.1 he
    have h : (a.1:ℝ)/δ+1≤(b.1:ℝ)/δ := by
      rw [show (a.1:ℝ)/δ+1=((a.1:ℝ)+δ)/δ by field_simp]
      exact div_le_div_of_nonneg_right (by linarith [ha.2]) hδ.le
    have hF := Int.floor_mono h
    rw [Int.floor_add_one] at hF
    change ⌊(a.1:ℝ)/δ⌋<⌊(b.1:ℝ)/δ⌋
    omega
  have hI : InjOn f L := by
    intro a ha b hb he
    rcases lt_trichotomy a.1 b.1 with h|h|h
    · exact False.elim ((hlt ha hb h).ne he)
    · exact actual_gaps_same_start ha.1 hb.1 h
    · exact False.elim ((hlt hb ha h).ne he.symm)
  exact (finite_Icc 0 ⌊(1:ℝ)/δ⌋).of_injOn hf hI

/-- A finite family of true compact marked islands has a common
physical excursion truncation threshold for any chosen open
neighborhoods of the whole islands. A sufficiently short excursion
starting on one island stays in its chosen neighborhood. -/
theorem actual_uniform_path_collar {m : ℕ} (K O : Fin m→Set ℂ)
    (hK : ∀ i,IsCompact (K i)) (hO : ∀ i,IsOpen (O i)) (hKO : ∀ i,K i⊆O i)
    (γ : C(I,ℂ)) :
    ∃ δ>0,∀ (i : Fin m) (s t : I),s≤t→(t:ℝ)-(s:ℝ)<δ→γ s∈K i→∀ u∈Icc s t,γ u∈O i := by
  classical
  by_cases hm : 0<m
  · have hR (i : Fin m) : ∃ r>0,Metric.thickening r (K i)⊆O i :=
      (hK i).exists_thickening_subset_open (hO i) (hKO i)
    choose r hr hsub using hR
    have hDn : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,by simp⟩
    obtain ⟨j,_,hmin⟩ := Finset.exists_min_image Finset.univ r hDn
    obtain ⟨δ,hδ,hUC⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous γ.continuous)
      (r j) (hr j)
    refine ⟨δ,hδ,fun i s t hst hLen hs u hu=>hsub i (Metric.mem_thickening_iff.mpr ⟨γ s,hs,?_⟩)⟩
    have hD : dist u s<δ := by
      change dist (u:ℝ) (s:ℝ)<δ
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show (s:ℝ)≤(u:ℝ) from hu.1))]
      linarith [show (u:ℝ)≤(t:ℝ) from hu.2]
    exact (hUC hD).trans_le (hmin _ (Finset.mem_univ _))
  · exact ⟨1,one_pos,fun i=>False.elim (hm (Nat.zero_lt_of_lt i.isLt))⟩

/-- A short excursion wholly outside the union in open times and
starting on one compact hole has both ends on the same hole, stays in
the actual chosen collar, and has arbitrarily small ordinary
coordinate oscillation if each collar is chosen sufficiently small
at the starting contact. -/
theorem actual_short_gap_same_island {m : ℕ} (K O : Fin m→Set ℂ)
    (hK : ∀ i,IsCompact (K i)) (hO : ∀ i,IsOpen (O i)) (hKO : ∀ i,K i⊆O i)
    (hDis : ∀ i j,i≠j→Disjoint (O i) (K j))
    (γ : C(I,ℂ)) :
    ∃ δ>0,∀ st∈actualContactGaps (γ⁻¹' (⋃ i,K i)),
      (st.2:ℝ)-(st.1:ℝ)<δ→
      ∃ i,γ st.1∈K i∧γ st.2∈K i∧
        ∀ u∈Ioo st.1 st.2,γ u∈O i\K i := by
  obtain ⟨δ,hδ,hSmall⟩ := actual_uniform_path_collar K O hK hO hKO γ
  refine ⟨δ,hδ,fun st hst hLen=>?_⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (show γ st.1∈⋃ i,K i from hst.1)
  obtain ⟨j,hj⟩ := mem_iUnion.mp (show γ st.2∈⋃ i,K i from hst.2.1)
  have hInside := hSmall i st.1 st.2 hst.2.2.1.le hLen hi
  have he : i=j := by
    by_contra hn
    exact disjoint_left.mp (hDis i j hn) (hInside _ ⟨hst.2.2.1.le,le_rfl⟩) hj
  refine ⟨i,hi,he.symm ▸ hj,fun u hu=>⟨hInside u ⟨hu.1.le,hu.2.le⟩,?_⟩⟩
  exact fun h=>hst.2.2.2 u hu (mem_iUnion.mpr ⟨i,h⟩)

/-- If all sufficiently short physical contact gaps have been shown
side-trivial by actual marked access comparison, then all nontrivial
gaps form a genuinely finite set; unlimited tiny excursions remain
allowed. -/
theorem actual_finite_nontrivial_contact_gaps {C : Set I} {Essential : Set (I×I)}
    (hE : Essential⊆actualContactGaps C) {δ : ℝ} (hδ : 0<δ)
    (hShort : ∀ st∈actualContactGaps C,(st.2:ℝ)-(st.1:ℝ)<δ→st∉Essential) :
    Essential.Finite :=
  (actual_finite_long_contact_gaps C hδ).subset fun st ht=>⟨hE ht,le_of_not_gt fun h=>hShort st (hE ht) h ht⟩

end GeneralMultibrot.CanonicalFullContinuum

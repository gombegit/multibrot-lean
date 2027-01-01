/-
SPDX-License-Identifier: Apache-2.0
Uniform physical endpoint collar control for genuine proper
homotopies on the open interval. Compact escape is uniform over the
homotopy parameter; disjoint open end collars force the same end
throughout the whole homotopy.
-/
module
public import GeneralMultibrot.RouteArcCountB

@[expose] public section
open Set Filter Topology Function
open GeneralMultibrot.RouteArcCount
open scoped unitInterval Classical
namespace GeneralMultibrot.PrimitiveProperHomotopyTails
noncomputable section
set_option maxHeartbeats 3000000
abbrev J := Ioo (0:ℝ) 1

/-- The inverse image of a compact core under a proper homotopy
has time coordinates bounded away from both missing endpoints. -/
theorem proper_avoids_core {Y : Type} [TopologicalSpace Y]
    {H : unitInterval×J→Y} (hp : IsProperMap H) {K : Set Y} (hK : IsCompact K) :
    ∃ ε>0,∀ s : unitInterval,∀ t : J, (t:ℝ)<ε∨1-ε<(t:ℝ)→H (s,t)∉K := by
  let S : Set J := Prod.snd '' (H ⁻¹' K)
  have hs : IsCompact S := (hp.isCompact_preimage hK).image continuous_snd
  rcases Set.eq_empty_or_nonempty S with hS|hS
  · refine ⟨1,one_pos,fun s t _ ht=>?_⟩
    have hm : t∈S := ⟨(s,t),ht,rfl⟩
    rw [hS] at hm
    exact hm
  · obtain ⟨a,ha,hMin⟩ := hs.exists_isMinOn hS continuous_subtype_val.continuousOn
    obtain ⟨b,hb,hMax⟩ := hs.exists_isMaxOn hS continuous_subtype_val.continuousOn
    let ε := min (a:ℝ) (1-(b:ℝ))
    have hε : 0<ε := lt_min a.2.1 (sub_pos.2 b.2.2)
    refine ⟨ε,hε,fun s t ht hTK=>?_⟩
    have htS : t∈S := ⟨(s,t),hTK,rfl⟩
    rcases ht with ht|ht
    · exact not_lt_of_ge (hMin htS) (ht.trans_le (min_le_left _ _))
    · have hE : ε≤1-(b:ℝ) := min_le_right _ _
      have hB := hMax htS
      change (t:ℝ)≤(b:ℝ) at hB
      linarith

/-- Every low-time slice of a genuine proper homotopy belongs to the
same actual open collar, if the initial proper path approaches that
collar. The compact core contains exactly the complement of the
disjoint actual collar union. -/
theorem proper_uniform_low {Y ι : Type} [TopologicalSpace Y]
    (O : ι→Set Y) (hO : ∀ i,IsOpen (O i)) (hd : Pairwise (Disjoint on O))
    {K : Set Y} (hK : IsCompact K) (hcov : Kᶜ⊆⋃ i,O i)
    {H : unitInterval×J→Y} (hp : IsProperMap H) (e : ι)
    (hInit : ∃ δ>0,∀ t : J,(t:ℝ)<δ→H (0,t)∈O e) :
    ∃ δ>0,∀ s : unitInterval,∀ t : J,(t:ℝ)<δ→H (s,t)∈O e := by
  obtain ⟨ε,hε,hE⟩ := proper_avoids_core hp hK
  obtain ⟨δ,hδ,hD⟩ := hInit
  let T : Set J := {t | (t:ℝ)<min ε δ}
  let S : Set (unitInterval×J) := univ×ˢ T
  have hTc : IsPreconnected T := by
    rw [←IsInducing.subtypeVal.isPreconnected_image]
    have he : Subtype.val '' T=Ioo 0 (min 1 (min ε δ)) := by
      ext z
      constructor
      · rintro ⟨t,ht,rfl⟩;exact ⟨t.2.1,lt_min t.2.2 ht⟩
      · intro hz;exact ⟨⟨z,hz.1,hz.2.trans_le (min_le_left _ _)⟩,hz.2.trans_le (min_le_right _ _),rfl⟩
    rw [he];exact isPreconnected_Ioo
  have hSc : IsPreconnected (H '' S) :=
    (isPreconnected_univ.prod hTc).image _ hp.continuous.continuousOn
  have hSub : H '' S⊆⋃ i,O i := by
    rintro _ ⟨⟨s,t⟩,ht,rfl⟩
    exact hcov (hE s t (Or.inl (ht.2.trans_le (min_le_left _ _))))
  let t₀ : J := ⟨min 1 (min ε δ)/2,half_pos (lt_min one_pos (lt_min hε hδ)),by
    have h := min_le_left (1:ℝ) (min ε δ);linarith⟩
  have ht₀ : (t₀:ℝ)<min ε δ := by
    change min 1 (min ε δ)/2<min ε δ
    have h := min_le_right (1:ℝ) (min ε δ)
    linarith [lt_min hε hδ]
  have hmeet : (H '' S∩O e).Nonempty :=
    ⟨H (0,t₀),⟨(0,t₀),⟨trivial,ht₀⟩,rfl⟩,hD t₀ (ht₀.trans_le (min_le_right _ _))⟩
  let W : Set Y := ⋃ i : {i : ι // i≠e},O i.val
  have hW : IsOpen W := isOpen_iUnion fun i=>hO i.val
  have hDisj : Disjoint (O e) W := by
    rw [Set.disjoint_left]
    intro z hz hw
    obtain ⟨i,hi⟩ := mem_iUnion.1 hw
    exact Set.disjoint_left.1 (hd i.2.symm) hz hi
  have hCover : H '' S⊆O e∪W := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.1 (hSub hz)
    by_cases he : i=e
    · exact Or.inl (he ▸ hi)
    · exact Or.inr (mem_iUnion.2 ⟨⟨i,he⟩,hi⟩)
  exact ⟨min ε δ,lt_min hε hδ,fun s t ht=>
    hSc.subset_left_of_subset_union (hO e) hW hDisj hCover hmeet ⟨(s,t),⟨trivial,ht⟩,rfl⟩⟩

/-- Uniform high-time tail by reversing the true open interval while
preserving properness. -/
theorem proper_uniform_high {Y ι : Type} [TopologicalSpace Y]
    (O : ι→Set Y) (hO : ∀ i,IsOpen (O i)) (hd : Pairwise (Disjoint on O))
    {K : Set Y} (hK : IsCompact K) (hcov : Kᶜ⊆⋃ i,O i)
    {H : unitInterval×J→Y} (hp : IsProperMap H) (e : ι)
    (hInit : ∃ δ>0,∀ t : J,1-δ<(t:ℝ)→H (0,t)∈O e) :
    ∃ δ>0,∀ s : unitInterval,∀ t : J,1-δ<(t:ℝ)→H (s,t)∈O e := by
  let R : unitInterval×J ≃ₜ unitInterval×J := (Homeomorph.refl _).prodCongr revH
  have hR : IsProperMap (H ∘ R) := hp.comp R.isProperMap
  obtain ⟨δ,hδ,hI⟩ := hInit
  obtain ⟨ε,hε,hE⟩ := proper_uniform_low O hO hd hK hcov hR e
    ⟨δ,hδ,fun t ht=>hI (rev t) (by change 1-δ<1-(t:ℝ);linarith)⟩
  exact ⟨ε,hε,fun s t ht=>by
    have he := hE s (rev t) (by change 1-(t:ℝ)<ε;linarith)
    change H (s,rev (rev t))∈O e at he
    rwa [rev_rev] at he⟩

end
end GeneralMultibrot.PrimitiveProperHomotopyTails

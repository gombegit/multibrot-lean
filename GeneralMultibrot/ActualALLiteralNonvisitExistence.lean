/-
A literal completed path with two different actual compact
contact labels has a genuine cross-island contact gap. All
same-island lower-lower gaps (including essential peripheral
nonhop classes) may be uncounted as star visits, but their
proper lower-end witnesses are retained. No finiteness of
the full compact contact set. Source only.
-/
module
public import GeneralMultibrot.ActualALFirstOtherStarGap
@[expose] public section
noncomputable section
open Set Function Topology unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.ActualALFirstOtherStarGap
namespace GeneralMultibrot.ActualALFirstOtherStarGap
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem actual_different_physical_labels_have_counted_gap
    {n:ℕ}{Star:Type}{Y:Set ℂ}
    (K:Fin n→Set ℂ)(hK:∀i,IsCompact (K i))(hDis:Pairwise fun i j=>Disjoint (K i) (K j))
    {P:Fin n→ℂ→ℂ}{h:Fin n→ℝ}(AFs:∀i,AF Y (𝓝ˢ (K i)) (P i) (h i))
    (γ:C(I,ℂ))(tag:I×I→Option Star){i j:Fin n}
    (h0:γ 0∈K i)(h1:γ 1∈K j)(hne:i≠j)
    (hNone:∀st∈actualContactGaps (γ⁻¹'(⋃i,K i)),tag st=none→
      ∃k:Fin n,∃β:ProperIdealPath (h k) 0 0 univ univ,
        ∀t∈Ioo (0:I) 1,(literalGap γ st) t=P k (β.path t)):
    ∃st∈actualContactGaps (γ⁻¹'(⋃i,K i)),tag st≠none:=by
  classical
  let A:=γ⁻¹'K i
  let B:=γ⁻¹'(⋃k∈Finset.univ.erase i,K k)
  let C:=γ⁻¹'(⋃i,K i)
  have hA:IsClosed A:=(hK i).isClosed.preimage γ.continuous
  have hB:IsClosed B:=(((Finset.univ.erase i).finite_toSet.isCompact_biUnion fun k _=>hK k).isClosed).preimage γ.continuous
  have h0A:(0:I)∈A:=h0
  have h1B:(1:I)∈B:=mem_iUnion₂.2 ⟨j,Finset.mem_erase.2 ⟨hne.symm,Finset.mem_univ _⟩,h1⟩
  have hAB:A∪B=C:=by
    ext t;constructor
    · rintro (ht|ht)
      · exact mem_iUnion.2 ⟨i,ht⟩
      · obtain ⟨k,_,hk⟩:=mem_iUnion₂.1 ht
        exact mem_iUnion.2 ⟨k,hk⟩
    · intro ht
      obtain ⟨k,hk⟩:=mem_iUnion.1 ht
      by_cases he:k=i
      · exact Or.inl (show γ t∈K i from he ▸ hk)
      · exact Or.inr (mem_iUnion₂.2 ⟨k,Finset.mem_erase.2 ⟨he,Finset.mem_univ _⟩,hk⟩)
  have hDA:Disjoint A B:=by
    rw [disjoint_left]
    intro t ht hb
    obtain ⟨k,hk,htK⟩:=mem_iUnion₂.1 hb
    exact disjoint_left.1 (hDis (Ne.symm (Finset.mem_erase.1 hk).1)) ht htK
  obtain ⟨t,ht,htMin⟩:=hB.isCompact.exists_isMinOn ⟨1,h1B⟩ continuous_subtypeVal.continuousOn
  have ht0:(0:I)<t:=lt_of_le_of_ne t.2.1 (fun h=>disjoint_left.1 hDA h0A (h.symm ▸ ht))
  obtain ⟨s,hs,hsMax⟩:=(hA.inter isClosed_Iic).isCompact.exists_isMaxOn
    ⟨0,h0A,ht0.le⟩ continuous_subtypeVal.continuousOn
  have hst:s<t:=lt_of_le_of_ne hs.2 (fun h=>disjoint_left.1 hDA hs.1 (h.symm ▸ ht))
  have hGap:(s,t)∈actualContactGaps C:=by
    refine ⟨hAB ▸ (show s∈A∪B from Or.inl hs.1),hAB ▸ (show t∈A∪B from Or.inr ht),hst,?_⟩
    intro v hv hvC
    rcases (show v∈A∪B from hAB.symm ▸ hvC) with hVa|hVb
    · exact (not_le_of_gt hv.1) (hsMax ⟨hVa,hv.2.le⟩)
    · exact (not_le_of_gt hv.2) (htMin hVb)
  refine ⟨(s,t),hGap,?_⟩
  intro hNo
  obtain ⟨k,hk,htK⟩:=mem_iUnion₂.1 ht
  have he:i=k:=actual_trivial_gap_same_physical_label K hK hDis AFs γ (st:=(s,t)) hs.1 htK (hNone _ hGap hNo)
  exact (Finset.mem_erase.1 hk).1 he.symm

end GeneralMultibrot.ActualALFirstOtherStarGap

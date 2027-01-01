/- AL10.1: genuine first other-star gap starts on one of the
finite main-star incident fine holes. Arbitrarily many trivial/
hop excursions are allowed; there is no illicit finite contact
partition. Their real endpoints stay on the same compact hole
by the actual proper AF certificate. The minimum is over the
genuine finite essential-gap set. Source-only recovery. -/
module
public import GeneralMultibrot.ActualALLiteralContactRegistry
public import GeneralMultibrot.CanonicalActualTrivialHopEndpoints
public import GeneralMultibrot.CanonicalActualALRealizationStep
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex unitInterval
open scoped Classical ENNReal
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.CanonicalActualTrivialHopEndpoints
namespace GeneralMultibrot.ActualALFirstOtherStarGap
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {m:ℕ}{Star:Type}{Y:Set ℂ}
variable (K:Fin m→Set ℂ)(hK:∀i,IsCompact (K i))(hDis:Pairwise (Disjoint on K))
variable {P:Fin m→ℂ→ℂ}{h:Fin m→ℝ}
variable (AFs:∀i,AF Y (𝓝ˢ (K i)) (P i) (h i))
variable (γ:C(I,ℂ))(J:Finset (Fin m))(tag:I×I→Option Star)(x:Star)
local notation "C"=>γ⁻¹'(⋃i,K i)
local notation "A"=>γ⁻¹'(⋃i∈J,K i)
local notation "B"=>γ⁻¹'(⋃i∈Finset.univ\J,K i)

def Other:Set (I×I):={st|st∈actualContactGaps C∧tag st≠none∧tag st≠some x}

include hK hDis AFs

/-- Genuine lower--lower physical representative of a trivial
or hop interval implies both exact compact labels coincide.
Use this on the selected local fine-end AF system, not a
global returned path whose endpoint islands could coincide
only after a many-to-one return. -/
theorem actual_trivial_gap_same_physical_label {st:I×I}{i j:Fin m}
    (hi:γ st.1∈K i)(hj:γ st.2∈K j)
    (hHop:∃k:Fin m,∃β:ProperIdealPath (h k) 0 0 univ univ,
      ∀t∈Ioo (0:I) 1,(literalGap γ st) t=P k (β.path t)):
    i=j:=by
  obtain ⟨k,β,hβ⟩:=hHop
  obtain ⟨hk0,hk1⟩:=actual_lower_lower_physical_endpoints (hK k).isClosed (AFs k) β (literalGap γ st) hβ
  have h0:γ st.1∈K k:=(actualContactSubpath γ st).source ▸ hk0
  have h1:γ st.2∈K k:=(actualContactSubpath γ st).target ▸ hk1
  have hki:k=i:=by
    by_contra hn
    exact disjoint_left.1 (hDis hn) h0 hi
  have hkj:k=j:=by
    by_contra hn
    exact disjoint_left.1 (hDis hn) h1 hj
  exact hki.symm.trans hkj

/-- The first genuine non-main essential piece exists whenever
the original leaf has such an excursion. Its lower endpoint
belongs to a main-incident actual fine hole. If there were an
earlier contact outside that palette, first bad compact contact
and last preceding good compact contact would produce an
earlier genuine non-main gap. -/
theorem actual_first_other_gap
    (h0:∃i∈J,γ 0∈K i)
    (hFinite:{st:I×I|st∈actualContactGaps C∧tag st≠none}.Finite)
    (hTriv:∀st∈actualContactGaps C,tag st=none→
      ∃k:Fin m,∃β:ProperIdealPath (h k) 0 0 univ univ,
        ∀t∈Ioo (0:I) 1,(literalGap γ st) t=P k (β.path t))
    (hMain:∀st∈actualContactGaps C,tag st=some x→∃j∈J,γ st.2∈K j)
    (hOther:(Other K γ tag x).Nonempty):
    ∃st∈Other K γ tag x,(∀ab∈Other K γ tag x,st.1≤ab.1)∧
      ∃i∈J,γ st.1∈K i:=by
  classical
  have hA:IsClosed A:=(isClosed_biUnion_finset (fun i _=>(hK i).isClosed)).preimage γ.continuous
  have hB:IsClosed B:=(isClosed_biUnion_finset (fun i _=>(hK i).isClosed)).preimage γ.continuous
  have hAB:A∪B=C:=by
    ext t;constructor
    · rintro (ht|ht)
      · obtain ⟨i,_,hi⟩:=mem_iUnion₂.1 ht
        exact mem_iUnion.2 ⟨i,hi⟩
      · obtain ⟨i,_,hi⟩:=mem_iUnion₂.1 ht
        exact mem_iUnion.2 ⟨i,hi⟩
    · intro ht
      obtain ⟨i,hi⟩:=mem_iUnion.1 ht
      by_cases hj:i∈J
      · exact Or.inl (mem_iUnion₂.2 ⟨i,hj,hi⟩)
      · exact Or.inr (mem_iUnion₂.2 ⟨i,Finset.mem_sdiff.2 ⟨Finset.mem_univ _,hj⟩,hi⟩)
  have hDisAB:Disjoint A B:=by
    apply disjoint_left.2
    intro t ht ht'
    obtain ⟨i,hi,hTi⟩:=mem_iUnion₂.1 ht
    obtain ⟨j,hj,hTj⟩:=mem_iUnion₂.1 ht'
    have hij:i≠j:=fun he=> (Finset.mem_sdiff.1 hj).2 (he ▸ hi)
    exact disjoint_left.1 (hDis hij) hTi hTj
  have hzero:(0:I)∈A:=by obtain ⟨i,hi,hiK⟩:=h0; exact mem_iUnion₂.2 ⟨i,hi,hiK⟩
  have hFin:(Other K γ tag x).Finite:=hFinite.subset (fun _ he=>⟨he.1,he.2.1⟩)
  obtain ⟨st,hst,hmin⟩:=hFin.isCompact.exists_isMinOn hOther
    (continuous_subtype_val.comp continuous_fst).continuousOn
  have hMin:∀ab∈Other K γ tag x,st.1≤ab.1:=fun ab hab=>hmin hab
  refine ⟨st,hst,hMin,?_⟩
  by_contra hNo
  have hstC:st.1∈C:=hst.1.1
  have hstA:st.1∉A:=fun he=>hNo (by obtain ⟨i,hi,hiK⟩:=mem_iUnion₂.1 he; exact ⟨i,hi,hiK⟩)
  have hstB:st.1∈B:=((hAB.symm ▸ hstC):st.1∈A∪B).resolve_left hstA
  obtain ⟨t,ht,htmin⟩:=hB.isCompact.exists_isMinOn ⟨st.1,hstB⟩ continuous_subtype_val.continuousOn
  have hts:t≤st.1:=htmin hstB
  have ht0:(0:I)<t:=lt_of_le_of_ne t.2.1 (fun e=>disjoint_left.1 hDisAB hzero (e.symm ▸ ht))
  obtain ⟨s,hs,hsmax⟩:=(hA.inter isClosed_Iic).isCompact.exists_isMaxOn
    ⟨0,hzero,ht0.le⟩ continuous_subtype_val.continuousOn
  have hst':s<t:=lt_of_le_of_ne hs.2 (fun he=>disjoint_left.1 hDisAB hs.1 (he.symm ▸ ht))
  have hGap:(s,t)∈actualContactGaps C:=by
    refine ⟨hAB ▸ (show s∈A∪B from Or.inl hs.1),hAB ▸ (show t∈A∪B from Or.inr ht),hst',?_⟩
    intro u hu huc
    rcases (show u∈A∪B from hAB.symm ▸ huc) with hU|hU
    · exact (not_le_of_gt hu.1) (hsmax ⟨hU,hu.2.le⟩)
    · exact (not_le_of_gt hu.2) (htmin hU)
  obtain ⟨i,hi,hsi⟩:=mem_iUnion₂.1 hs.1
  obtain ⟨j,hj,htj⟩:=mem_iUnion₂.1 ht
  have hNoTriv:tag (s,t)≠none:=by
    intro he
    have hij:=actual_trivial_gap_same_physical_label K hK hDis AFs γ hsi htj (hTriv _ hGap he)
    exact (Finset.mem_sdiff.1 hj).2 (hij ▸ hi)
  have hNoMain:tag (s,t)≠some x:=by
    intro he
    obtain ⟨j,hj,hjK⟩:=hMain _ hGap he
    exact disjoint_left.1 hDisAB (show t∈A from mem_iUnion₂.2 ⟨j,hj,hjK⟩) ht
  have hO:(s,t)∈Other K γ tag x:=⟨hGap,hNoTriv,hNoMain⟩
  exact (not_le_of_gt (hst'.trans_le hts)) (hMin _ hO)

/-- The excursion unit gain is on a single actual affine
gap of the same original lifted leaf, selected by the true compact
contact order. This is the existential auxiliary gain required
by DepthTest (not a bound on all later distant sheets). -/
theorem actual_first_other_gap_literal_gain
    {n:ℕ}{X:Fin n→ℝ}{q:Fin n→ℂ→ℂ}{ι:ℂ→ℂ}{D:Set ℂ}
    (L:∀i,GeneralMultibrot.CanonicalJointOpenLift.MarkedInitialLift (X i) (q i) ι D)
    (ell:Fin n×ℝ){ρ:ℂ→ℝ≥0∞}
    (h0:∃i∈J,γ 0∈K i)
    (hFinite:{st:I×I|st∈actualContactGaps C∧tag st≠none}.Finite)
    (hTriv:∀st∈actualContactGaps C,tag st=none→
      ∃k:Fin m,∃β:ProperIdealPath (h k) 0 0 univ univ,
        ∀t∈Ioo (0:I) 1,(literalGap γ st) t=P k (β.path t))
    (hMain:∀st∈actualContactGaps C,tag st=some x→∃j∈J,γ st.2∈K j)
    (hOther:(Other K γ tag x).Nonempty)
    (gain:∀st∈Other K γ tag x,∀i∈J,γ st.1∈K i→
      GeneralMultibrot.ActualALLiteralDepthMetricTests.gapUnit L ρ ell
        (GeneralMultibrot.ActualALLiteralContactRegistry.realGap st)):
    ∃st∈Other K γ tag x,
      GeneralMultibrot.ActualALLiteralDepthMetricTests.gapUnit L ρ ell
        (GeneralMultibrot.ActualALLiteralContactRegistry.realGap st):=by
  obtain ⟨st,hst,_,i,hi,hγ⟩:=actual_first_other_gap K hK hDis AFs γ J tag x h0 hFinite hTriv hMain hOther
  exact ⟨st,hst,gain st hst i hi hγ⟩

end GeneralMultibrot.ActualALFirstOtherStarGap

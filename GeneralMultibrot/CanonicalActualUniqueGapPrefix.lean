/-
Private general-degree Multibrot AL10.2. A completed physical
leaf with exactly one nontrivial contact-gap class cannot visit
another compact island in the prefix or suffix. Closed real
contact times give an earlier/later nontrivial gap if it does;
infinitely many flower-trivial excursions require no enumeration.
The exact physical prefix is attached to its ORIGINAL periodic
compact island, as required for the DL marked bridge.
-/
module
public import GeneralMultibrot.CanonicalFiniteEssentialGaps

@[expose] public section
open Set Filter Topology Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum
noncomputable section
namespace GeneralMultibrot.CanonicalActualUniqueGapPrefix
set_option maxHeartbeats 1400000

/-- First different closed-label contact before a prescribed time. -/
theorem actual_closed_contact_prefix_transition {A B:Set I}(hA:IsClosed A)(hB:IsClosed B)
    (hD:Disjoint A B)(h0:(0:I)∈A){u:I}(hu:u∈B):
    ∃st∈actualContactGaps (A∪B),st.1∈A∧st.2∈B∧st.2≤u:=by
  let B₀:=B∩Iic u
  have hBc:IsClosed B₀:=hB.inter isClosed_Iic
  obtain ⟨t,ht,hmin⟩:=hBc.isCompact.exists_isLeast ⟨u,hu,le_rfl⟩
  let A₀:=A∩Iic t
  have hAc:IsClosed A₀:=hA.inter isClosed_Iic
  obtain ⟨s,hs,hmax⟩:=hAc.isCompact.exists_isGreatest ⟨0,h0,show (0:I)≤t from t.2.1⟩
  have hst:s<t:=lt_of_le_of_ne hs.2 (fun he=>disjoint_left.1 hD hs.1 (he.symm ▸ ht.1))
  refine ⟨(s,t),⟨Or.inl hs.1,Or.inr ht.1,hst,?_⟩,hs.1,ht.1,ht.2⟩
  intro v hv hvAB
  rcases hvAB with hvA|hvB
  · exact (not_le_of_gt hv.1) (hmax ⟨hvA,hv.2.le⟩)
  · exact (not_le_of_gt hv.2) (hmin ⟨hvB,hv.2.le.trans ht.2⟩)

/-- Last different closed-label contact after a prescribed time. -/
theorem actual_closed_contact_suffix_transition {A B:Set I}(hA:IsClosed A)(hB:IsClosed B)
    (hD:Disjoint A B)(h1:(1:I)∈B){u:I}(hu:u∈A):
    ∃st∈actualContactGaps (A∪B),st.1∈A∧st.2∈B∧u≤st.1:=by
  let A₀:=A∩Ici u
  have hAc:IsClosed A₀:=hA.inter isClosed_Ici
  obtain ⟨s,hs,hmax⟩:=hAc.isCompact.exists_isGreatest ⟨u,hu,le_rfl⟩
  let B₀:=B∩Ici s
  have hBc:IsClosed B₀:=hB.inter isClosed_Ici
  obtain ⟨t,ht,hmin⟩:=hBc.isCompact.exists_isLeast ⟨1,h1,show s≤(1:I) from s.2.2⟩
  have hst:s<t:=lt_of_le_of_ne ht.2 (fun he=>disjoint_left.1 hD hs.1 (he.symm ▸ ht.1))
  refine ⟨(s,t),⟨Or.inl hs.1,Or.inr ht.1,hst,?_⟩,hs.1,ht.1,hs.2⟩
  intro v hv hvAB
  rcases hvAB with hvA|hvB
  · exact (not_le_of_gt hv.1) (hmax ⟨hvA,hs.2.trans hv.1.le⟩)
  · exact (not_le_of_gt hv.2) (hmin ⟨hvB,hv.1.le⟩)

/-- For actual distinct compact islands, the unique true nontrivial
piece has its first/last endpoints on the original endpoint islands.
Every physical contact before/after it lies on those SAME islands.
No count or convergence of trivial intermediate excursions assumed. -/
theorem actual_unique_nontrivial_gap_prefix_suffix {ι Y:Type*}[Finite ι][TopologicalSpace Y]
    (K:ι→Set Y)(hK:∀i,IsClosed (K i))(hDis:Pairwise fun i j=>Disjoint (K i) (K j))
    (γ:C(I,Y)){a b:ι}(h0:γ 0∈K a)(h1:γ 1∈K b)
    {st:I×I}(hst:st∈actualContactGaps (γ⁻¹'(⋃i,K i)))
    (hUnique:∀st'∈actualContactGaps (γ⁻¹'(⋃i,K i)),
      (¬∃i,γ st'.1∈K i∧γ st'.2∈K i)→st'=st):
    (∀t≤st.1,γ t∈⋃i,K i→γ t∈K a)∧(∀t≥st.2,γ t∈⋃i,K i→γ t∈K b)∧
      γ st.1∈K a∧γ st.2∈K b:=by
  classical
  let C:=γ⁻¹'(⋃i,K i)
  let own(i:ι):Set I:=γ⁻¹'K i
  let other(i:ι):Set I:=γ⁻¹'(⋃j:{j:ι//j≠i},K j.val)
  have hOwn(i:ι):IsClosed (own i):=(hK i).preimage γ.continuous
  have hOther(i:ι):IsClosed (other i):=(isClosed_iUnion_of_finite fun j:{j:ι//j≠i}=>hK j.val).preimage γ.continuous
  have hDO(i:ι):Disjoint (own i) (other i):=by
    refine disjoint_left.2 fun t ht hu=>?_ 
    obtain ⟨j,hj⟩:=mem_iUnion.1 hu
    exact disjoint_left.1 (hDis j.2.symm) ht hj
  have hCover(i:ι):own i∪other i=C:=by
    ext t;constructor
    · intro ht
      rcases ht with ht|ht
      · exact mem_iUnion.2 ⟨i,ht⟩
      · obtain ⟨j,hj⟩:=mem_iUnion.1 ht
        exact mem_iUnion.2 ⟨j.val,hj⟩
    · intro ht
      obtain ⟨j,hj⟩:=mem_iUnion.1 ht
      by_cases he:j=i
      · exact Or.inl (he ▸ hj)
      · exact Or.inr (mem_iUnion.2 ⟨⟨j,he⟩,hj⟩)
  have hCross(i:ι){u v:I}(hu:u∈own i)(hv:v∈other i):¬∃j,γ u∈K j∧γ v∈K j:=by
    rintro ⟨j,hj,hv'⟩
    have he:j=i:=by by_contra hne;exact disjoint_left.1 (hDis hne) hj hu
    exact disjoint_left.1 (hDO i) (show v∈own i from he ▸ hv') hv
  have hA:∀t≤st.1,γ t∈⋃i,K i→γ t∈K a:=by
    intro t ht hCt
    by_contra hn
    have hU:t∈own a∪other a:=(hCover a).symm ▸ (show t∈C from hCt)
    have hO:t∈other a:=hU.resolve_left hn
    obtain ⟨s,hs,hOwnS,hOtherS,hsLe⟩:=actual_closed_contact_prefix_transition (hOwn a) (hOther a) (hDO a) h0 hO
    have hsC:s∈actualContactGaps C:=by rwa [←hCover a]
    have he:=hUnique s hsC (hCross a hOwnS hOtherS)
    rw [he] at hsLe
    exact (not_le_of_gt hst.2.2.1) (hsLe.trans ht)
  have hB:∀t≥st.2,γ t∈⋃i,K i→γ t∈K b:=by
    intro t ht hCt
    by_contra hn
    have hU:t∈own b∪other b:=(hCover b).symm ▸ (show t∈C from hCt)
    have hO:t∈other b:=hU.resolve_left hn
    obtain ⟨s,hs,hOtherS,hOwnS,hsLe⟩:=actual_closed_contact_suffix_transition (hOther b) (hOwn b) (hDO b).symm h1 hO
    have hsC:s∈actualContactGaps C:=by rw [←hCover b,union_comm];exact hs
    have he:=hUnique s hsC (fun ⟨j,hj,hj'⟩=>hCross b hOwnS hOtherS ⟨j,hj',hj⟩)
    rw [he] at hsLe
    exact (not_le_of_gt hst.2.2.1) (ht.trans hsLe)
  exact ⟨hA,hB,hA _ le_rfl hst.1,hB _ le_rfl hst.2.1⟩

end GeneralMultibrot.CanonicalActualUniqueGapPrefix

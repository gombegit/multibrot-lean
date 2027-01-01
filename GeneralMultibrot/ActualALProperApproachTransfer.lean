/- Reconstructed physical compact-end approach transfer. The earlier
version passed a kernel check before the rollback; this new exact proof
source has not yet been rechecked. -/
module
public import GeneralMultibrot.PrimitiveProperHomotopyTails
public import GeneralMultibrot.CanonicalPhysicalEnds
public import GeneralMultibrot.TauCeti.Topology.Frontier

@[expose] public section
open Set Filter Topology Function unitInterval Bornology
open GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveProperHomotopyTails
noncomputable section
namespace GeneralMultibrot.ActualALProperApproachTransfer
set_option maxHeartbeats 1300000

/-- In a genuine physical complement, a proper homotopy has every
sufficiently short lower tail in the same isolating open region. The
actual compact frontier must lie entirely in the punctured domain. -/
theorem actual_AL_proper_region_tail {Y U:Set ℂ}(hU:IsOpen U)
    (hFc:IsCompact (frontier U))(hFY:frontier U⊆Y)
    {H:I×J→Y}(hp:IsProperMap H)
    (h0:∃δ>0,∀t:J,(t:ℝ)<δ→(H (0,t):ℂ)∈U):
    ∃δ>0,∀s:I,∀t:J,(t:ℝ)<δ→(H (s,t):ℂ)∈U:=by
  let C:Set Y:=Subtype.val ⁻¹'frontier U
  have hC:IsCompact C:=by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    rw [show Subtype.val '' C=frontier U from by
      ext z;constructor
      · rintro ⟨w,hw,rfl⟩;exact hw
      · intro hz;exact ⟨⟨z,hFY hz⟩,hz,rfl⟩]
    exact hFc
  obtain ⟨ε,hε,hAvoid⟩:=proper_avoids_core hp hC
  obtain ⟨δ,hδ,hLow⟩:=h0
  refine ⟨min ε δ,lt_min hε hδ,?_⟩
  intro s t ht
  have hPath:Continuous (fun r:I=>(H (r,t):ℂ)):=
    continuous_subtype_val.comp (hp.continuous.comp (continuous_id.prodMk continuous_const))
  have hConn:IsPreconnected (range (fun r:I=>(H (r,t):ℂ))):=
    isPreconnected_range hPath
  have hNo:Disjoint (range (fun r:I=>(H (r,t):ℂ))) (frontier U):=by
    refine disjoint_left.mpr ?_
    rintro z ⟨r,rfl⟩ hz
    exact hAvoid r t (Or.inl (ht.trans_le (min_le_left _ _))) hz
  have hMeet:(range (fun r:I=>(H (r,t):ℂ))∩U).Nonempty:=
    ⟨(H (0,t):ℂ),mem_range_self (0:I),hLow t (ht.trans_le (min_le_right _ _))⟩
  exact hConn.subset_of_disjoint_frontier hNo hMeet (mem_range_self s)

/-- Transfer an actual compact physical-end approach from the first
path to every slice of the same proper homotopy. The local isolating
regions are chosen for all small neighborhoods of the one compact hole. -/
theorem actual_AL_proper_approach_transfer {Y K:Set ℂ}
    (hIso:∀O∈𝓝ˢ K,∃U:Set ℂ,IsOpen U∧K⊆U∧U⊆O∧IsCompact (frontier U)∧frontier U⊆Y)
    {H:I×J→Y}(hp:IsProperMap H)
    (h0:∀O∈𝓝ˢ K,∃δ>0,∀t:J,(t:ℝ)<δ→(H (0,t):ℂ)∈O):
    ∀O∈𝓝ˢ K,∃δ>0,∀s:I,∀t:J,(t:ℝ)<δ→(H (s,t):ℂ)∈O:=by
  intro O hO
  obtain ⟨U,hU,hKU,hUO,hFc,hFY⟩:=hIso O hO
  obtain ⟨δ,hδ,hA⟩:=actual_AL_proper_region_tail hU hFc hFY hp (h0 U (hU.mem_nhdsSet.mpr hKU))
  exact ⟨δ,hδ,fun s t ht=>hUO (hA s t ht)⟩

/-- A real compact member of a finite disjoint physical hole family has
arbitrarily small genuine isolating open neighborhoods, each with
compact frontier in the literal punctured physical domain. -/
theorem actual_AL_fine_palette_isolating_neighborhood {m:ℕ}{D:Set ℂ}{K:Fin m→Set ℂ}
    (P:PhysicalHoles D K)(hDb:IsBounded D)(i:Fin m):
    ∀O∈𝓝ˢ (K i),∃U:Set ℂ,IsOpen U∧K i⊆U∧U⊆O∧IsCompact (frontier U)∧frontier U⊆physicalDomain D K:=by
  classical
  intro O hO
  obtain ⟨O',hO'o,hKO',hO'O⟩:=mem_nhdsSet_iff_exists.mp hO
  let V:=O'∩(D\⋃j∈Finset.univ.filter (·≠i),K j)
  have hVo:IsOpen V:=hO'o.inter (P.openU.sdiff (isClosed_biUnion_finset fun j _=>(P.compact j).isClosed))
  have hKV:K i⊆V:=by
    intro z hz
    refine ⟨hKO' hz,P.sub i hz,?_⟩
    intro hB
    obtain ⟨j,hj0⟩:=mem_iUnion.mp hB
    obtain ⟨hj,hzj⟩:=mem_iUnion.mp hj0
    exact disjoint_left.mp (P.disj i j (fun e=>(Finset.mem_filter.mp hj).2 e.symm)) hz hzj
  obtain ⟨U,hU,hKU,hUV⟩:=(P.compact i).exists_isOpen_closure_subset (hVo.mem_nhdsSet.mpr hKV)
  have hClD:closure U⊆D:=fun z hz=>(hUV hz).2.1
  have hFc:IsCompact (frontier U):=Metric.isCompact_of_isClosed_isBounded isClosed_frontier
    (hDb.subset (frontier_subset_closure.trans hClD))
  refine ⟨U,hU,hKU,fun z hz=>hO'O (hUV (subset_closure hz)).1,hFc,?_⟩
  intro z hz
  refine ⟨hClD hz.1,?_⟩
  intro hB
  obtain ⟨j,hzj⟩:=mem_iUnion.mp hB
  by_cases he:j=i
  · apply hz.2
    rw [hU.interior_eq]
    exact hKU (he ▸ hzj)
  · exact (hUV hz.1).2.2 (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,hzj⟩⟩)

end GeneralMultibrot.ActualALProperApproachTransfer

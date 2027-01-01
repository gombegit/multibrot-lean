/- AL6.3 physical gap end calibration. The complete intrinsic
class of a literal completed path cannot select a wrong hole:
actual compact low collars force both physical endpoint values
to lie in the holes named by its genuine proper lifts. -/
module
public import GeneralMultibrot.CanonicalActualIntrinsicGapAssignment
public import GeneralMultibrot.CanonicalActualInversePhysicalCompletion
public import GeneralMultibrot.CanonicalActualHopMarkCount
public import GeneralMultibrot.CanonicalPhysicalEnds

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList GeneralMultibrot.CanonicalActualALClassType
open GeneralMultibrot.CanonicalActualHopMarkCount
noncomputable section
namespace GeneralMultibrot.CanonicalActualIntrinsicEndIndices
set_option maxHeartbeats 1800000

/-- Exact physical lower endpoint of a completed proper lift. -/
theorem actual_literal_gap_start_mem {K Y:Set ℂ}(hK:IsCompact K)
    {P:ℂ→ℂ}{h f:ℝ}(A:AF Y (𝓝ˢ K) P h)
    {J L:Set ℝ}(β:ProperIdealPath h 0 f J L)(γ:C(I,ℂ))
    (hPhys:∀t∈Ioo (0:I) 1,P (β.path t)=γ t):γ 0∈K:=by
  let δ:Path (γ 0) (γ 1):=⟨γ,rfl,rfl⟩
  have hP:Tendsto (P∘(actualProperPath β).extend) (𝓝[>] (0:ℝ)) (𝓝 (γ 0)):=by
    have hp:=δ.continuous_extend.continuousAt.tendsto (x:=(0:ℝ))
    rw [Path.extend_zero] at hp
    refine (hp.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [Function.comp_apply,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact (hPhys _ ht).symm
  exact actual_completed_low_limit_mem_island hK A (by simp) (actual_proper_lower_start_limit β) hP

/-- Exact physical lower terminal endpoint, possibly using the
genuine nontrivial transition into a different end's strip. -/
theorem actual_literal_gap_finish_mem {K Y:Set ℂ}(hK:IsCompact K)
    {Q:ℂ→ℂ}{h k f:ℝ}(A:AF Y (𝓝ˢ K) Q k)
    {J L:Set ℝ}(β:ProperIdealPath h 0 f J L)(γ:C(I,ℂ))
    (T:ℂ→ℂ){x:ℝ}
    (hPhys:∀t∈Ioo (0:I) 1,Q (T (β.path t))=γ t)
    (hFar:Tendsto T (𝓝[S h] (β.path 1)) (𝓝[S k] (x:ℂ))):γ 1∈K:=by
  let δ:Path (γ 0) (γ 1):=⟨γ,rfl,rfl⟩
  have hP:Tendsto (Q∘T∘(actualProperPath β).extend) (𝓝[<] (1:ℝ)) (𝓝 (γ 1)):=by
    have hp:=δ.continuous_extend.continuousAt.tendsto (x:=(1:ℝ))
    rw [Path.extend_one] at hp
    refine (hp.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    rw [Function.comp_apply,Function.comp_apply,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact (hPhys _ ht).symm
  exact actual_completed_low_limit_mem_island hK A (by simp) (hFar.comp (actual_AL_terminal_strip_limit β)) hP

theorem actual_literal_peripheral_gap_finish_mem {K Y:Set ℂ}(hK:IsCompact K)
    {P:ℂ→ℂ}{h:ℝ}(A:AF Y (𝓝ˢ K) P h)
    {J L:Set ℝ}(β:ProperIdealPath h 0 0 J L)(γ:C(I,ℂ))
    (hPhys:∀t∈Ioo (0:I) 1,P (β.path t)=γ t):γ 1∈K:=by
  refine actual_literal_gap_finish_mem hK A β γ id (x:=(β.path 1).re) hPhys ?_
  have he:((β.path 1).re:ℂ)=β.path 1:=by
    apply Complex.ext <;> simp [β.finish.2]
  rw [he]
  exact tendsto_id

/-- Physical orientation and end identity of any selected
canonical side or peripheral class representative. -/
theorem actual_intrinsic_rep_end_indices {ι:Type*}{Y:Set ℂ}{K:ι→Set ℂ}
    (hK:∀i,IsCompact (K i))(hDis:Pairwise (Disjoint on K))
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(HS:Sys Y (fun i=>𝓝ˢ (K i)) P h)
    {b:ℕ}(l u:ι→Fin b→ℝ){a:IntrinsicClass P h b}(γ:C(I,ℂ))
    (ha:actualIntrinsicPathRep l u a γ){i j:ι}(hi:γ 0∈K i)(hj:γ 1∈K j):
    match a with
    | Sum.inl q=>∀D:SideDatum P h b,Quotient.mk (actualSideSetoid P h b) D=q→D.arc.e=i∧D.arc.f=j
    | Sum.inr D=>D.endId=i∧D.endId=j:=by
  have hEq {x:ℂ}{s t:ι}(hs:x∈K s)(ht:x∈K t):s=t:=by
    by_contra hn
    exact disjoint_left.mp (hDis hn) hs ht
  cases a with
  | inl q=>
    obtain ⟨D,hD,β,_,hPhys,y,_,hFar⟩:=ha
    have h0:=actual_literal_gap_start_mem (hK D.arc.e) (HS.af D.arc.e) β γ hPhys
    have h1:=actual_literal_gap_finish_mem (hK D.arc.f) (HS.af D.arc.f) β γ D.arc.T
      (fun t ht=>(D.arc.L.c _ (β.interior t ht)).trans (hPhys t ht)) hFar
    intro E hE
    have he:=Quotient.exact (hE.trans hD.symm)
    exact ⟨he.1.trans (hEq h0 hi),he.2.1.trans (hEq h1 hj)⟩
  | inr D=>
    obtain ⟨n,β,_,_,hPhys⟩:=ha
    exact ⟨hEq (actual_literal_gap_start_mem (hK D.endId) (HS.af D.endId) β γ hPhys) hi,
      hEq (actual_literal_peripheral_gap_finish_mem (hK D.endId) (HS.af D.endId) β γ hPhys) hj⟩

/-- The lower-lower trivial/hop representative also names both
actual endpoint holes, with their literal physical membership. -/
theorem actual_trivial_hop_end_indices {ι:Type*}{Y:Set ℂ}{K:ι→Set ℂ}
    (hK:∀i,IsCompact (K i))(hDis:Pairwise (Disjoint on K))
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(HS:Sys Y (fun i=>𝓝ˢ (K i)) P h)
    {b:ℕ}(l u:ι→Fin b→ℝ)(γ:C(I,ℂ))
    (ha:actualTrivialOrHopRep (P:=P) (h:=h) l u γ){i j:ι}(hi:γ 0∈K i)(hj:γ 1∈K j):
    i=j:=by
  obtain ⟨e,u',v',n,m,β,_,_,hPhys,_⟩:=ha
  have h0:=actual_literal_gap_start_mem (hK e) (HS.af e) β γ hPhys
  have h1:=actual_literal_peripheral_gap_finish_mem (hK e) (HS.af e) β γ hPhys
  by_contra hn
  have he:e=i:=by
    by_contra he
    exact disjoint_left.mp (hDis he) h0 hi
  exact disjoint_left.mp (hDis hn) (he ▸ h1) hj

end GeneralMultibrot.CanonicalActualIntrinsicEndIndices

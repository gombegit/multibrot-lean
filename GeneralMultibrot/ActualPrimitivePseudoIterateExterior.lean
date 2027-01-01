/- Actual finite original punctured exterior of the corrected map
at every depth. Full inverse geometry and true core isolation give
actual common ordinary phase ends for these physical exteriors. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoCycleMarkData
public import GeneralMultibrot.ActualPrimitivePuncturedPreimageCore
public import GeneralMultibrot.CanonicalPhysicalEnds
public import GeneralMultibrot.ActualPrimitivePseudoRegularCover
public import GeneralMultibrot.ActualPrimitiveGenericCoreNesting
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric Bornology
open GeneralMultibrot GeneralMultibrot.ActualPrimitivePseudoCoreParts GeneralMultibrot.ActualPrimitivePseudoCycleMarkData
open GeneralMultibrot.ActualPrimitivePseudoRegularCover GeneralMultibrot.ActualPrimitiveGenericCoreNesting
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveCycleIndex GeneralMultibrot.ActualPrimitivePuncturedPreimageCore
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalIdeal
namespace GeneralMultibrot.ActualPrimitivePseudoIterateExterior
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem actual_base_relative_open_at_all_levels {F:ℂ→ℂ}(hF:Continuous F){K:Set ℂ}
    (hIso:∃O:Set ℂ,IsOpen O∧K=F⁻¹'K∩O)(n:ℕ):
    ∃O:Set ℂ,IsOpen O∧K=core F K n∩O:=by
  induction n with
  |zero=>exact ⟨univ,isOpen_univ,by simp[ActualPrimitiveFiniteMarkedPartMap.core]⟩
  |succ n ih=>
    obtain ⟨U,hU,hEq⟩:=ih
    obtain ⟨V,hVo,hV⟩:=actual_core_relative_open hF hIso n
    refine ⟨V∩U,hVo.inter hU,?_⟩
    calc
      K=ActualPrimitiveFiniteMarkedPartMap.core F K n∩U:=hEq
      _=(ActualPrimitiveFiniteMarkedPartMap.core F K (n+1)∩V)∩U:=congrArg (fun S:Set ℂ=>S∩U) hV
      _=_:=inter_assoc _ _ _

theorem actual_pseudo_iterate_exterior {d p:ℕ}[NeZero p](hd:2≤d){c:ℂ}{φ:ℂ≃ₜℂ}{A O:Set ℂ}
    (C:CycleData d p c φ A)(hφ0:φ 0=0)
    (hOo:IsOpen O)(hOb:IsBounded O)(hOc:IsConnected O)(hOf:IsPreconnected Oᶜ)
    (hKO:∀i:Fin p,((criticalIter d c∘φ)^[i.val]) '' A⊆O)
    (hPre:(criticalIter d c∘φ)⁻¹'O⊆O)(hAllFull:IsPreconnected (⋃i:Fin p,((criticalIter d c∘φ)^[i.val]) '' A)ᶜ)
    (n:ℕ):
    let F:=criticalIter d c∘φ
    let K:=fun i:Fin p=>F^[i.val] '' A
    let Y:=physicalDomain O K
    let X:=(F^[n])⁻¹'Y
    IsOpen X∧IsBounded X∧IsPreconnected X∧X⊆Y∧Disjoint Y (actualPseudoValues F n)∧
      ∀i:Fin p,∃V:Set ℂ,IsOpen V∧K i⊆V∧V\K i⊆X:=by
  let F:=criticalIter d c∘φ
  let K:=fun i:Fin p=>F^[i.val] '' A
  let Kall:=⋃i,K i
  let Y:=physicalDomain O K
  let X:=(F^[n])⁻¹'Y
  have hF:=actual_pseudo_proper_for_parts hd c φ
  have hFN:=actual_pseudo_iterate_proper (by omega:0<d) c φ n
  have hFo:=actual_pseudo_iterate_open_for_parts hd c φ n
  have hKall:IsCompact Kall:=isCompact_iUnion C.compact
  have hZ:(0:ℂ)∈K (phase (0:ZMod p)):=by
    change (0:ℂ)∈F^[(phase (0:ZMod p)).val] '' A
    rw[GeneralMultibrot.ActualPrimitiveCycleIndex.phase_val,ZMod.val_zero,iterate_zero,image_id]
    exact C.zero
  have hKL:MapsTo F Kall Kall:=by
    intro z hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    have hEq:F '' K i=K (next i):=C.map i
    exact mem_iUnion.2 ⟨next i,hEq▸mem_image_of_mem _ hi⟩
  have hZall:(0:ℂ)∈Kall:=mem_iUnion.2 ⟨phase 0,hZ⟩
  have hValues:actualPseudoValues F n⊆Kall:=by
    rintro _ ⟨i,hi,rfl⟩
    exact (hKL.iterate i) hZall
  have hKO':Kall⊆O:=iUnion_subset hKO
  obtain ⟨hUn,hUnc,hUnb,_⟩:=actual_pseudo_full_preimage_geometry hd hφ0 hOo hOc hOb hOf n (hValues.trans hKO')
  have hKn:IsCompact ((F^[n])⁻¹'Kall):=hFN.isCompact_preimage hKall
  have hKnf:IsPreconnected ((F^[n])⁻¹'Kall)ᶜ:=proper_open_preimage_full hFN hFo hKall hAllFull
  have hXc:IsPreconnected X:=by
    change IsPreconnected ((F^[n])⁻¹'(O\Kall))
    rw[preimage_sdiff]
    exact full_compact_remove hUn hUnb hUnc.isPreconnected hKn hKnf (preimage_mono hKO')
  have hXo:IsOpen X:=(hOo.sdiff hKall.isClosed).preimage hFN.continuous
  have hXb:IsBounded X:=hUnb.subset (preimage_mono sdiff_subset)
  have hPreN:∀r:ℕ,(F^[r])⁻¹'O⊆O:=by
    intro r
    induction r with
    |zero=>simp
    |succ r ih=>rw[iterate_succ,preimage_comp];exact (preimage_mono ih).trans hPre
  have hXY:X⊆Y:=by
    intro z hz
    refine ⟨hPreN n hz.1,?_⟩
    exact fun hK=>hz.2 ((hKL.iterate n) hK)
  have hAvoid:Disjoint Y (actualPseudoValues F n):=disjoint_left.2 (fun z hz hv=>hz.2 (hValues hv))
  obtain ⟨V,hVo,hV⟩:=actual_pseudo_phase_isolation φ hd hφ0 K C.compact C.disjoint hZ C.map C.criticalComplete C.regularInjective
  obtain ⟨W,hWo,hW⟩:=actual_base_relative_open_at_all_levels hF.continuous ⟨V,hVo,hV⟩ n
  refine ⟨hXo,hXb,hXc,hXY,hAvoid,?_⟩
  intro i
  let B:=⋃j:{j:Fin p//j≠i},K j.val
  have hB:IsClosed B:=isClosed_iUnion_of_finite (fun j=>(C.compact j.val).isClosed)
  let U:=W∩(F^[n])⁻¹'O∩Bᶜ
  refine ⟨U,(hWo.inter (hOo.preimage hFN.continuous)).inter hB.isOpen_compl,?_,?_⟩
  · intro z hz
    have hzK:z∈Kall:=mem_iUnion.2 ⟨i,hz⟩
    have hzW:z∈W:=(show z∈core F Kall n∩W from hW▸hzK).2
    refine ⟨⟨hzW,hKO' ((hKL.iterate n) hzK)⟩,?_⟩
    intro hzB
    obtain ⟨j,hj⟩:=mem_iUnion.1 hzB
    exact disjoint_left.1 (C.disjoint j.property) hj hz
  · intro z hz
    refine ⟨hz.1.1.2,?_⟩
    intro hK
    have hzK:z∈Kall:=by
      change z∈⋃i,K i
      rw[hW]
      exact ⟨hK,hz.1.1.1⟩
    obtain ⟨j,hj⟩:=mem_iUnion.1 hzK
    by_cases he:j=i
    · exact hz.2 (he▸hj)
    · exact hz.1.2 (mem_iUnion.2 ⟨⟨j,he⟩,hj⟩)

end GeneralMultibrot.ActualPrimitivePseudoIterateExterior

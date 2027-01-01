/- The actual one-step critical polynomial is proper and open even
when restricted by preimage to an arbitrary nonempty compact
connected carrier. Its connected components map onto that carrier,
without local connectedness of either compact set. -/
module
public import GeneralMultibrot.PrimitiveActualOneStepSheets
public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Topology.Separation.Regular
@[expose] public section
noncomputable section
open Set Topology Function
open GeneralMultibrot GeneralMultibrot.PrimitiveActualOneStepSheets
open GeneralMultibrot.FatouComponentCover
namespace GeneralMultibrot.ActualPrimitiveCompactPreimageOnto
set_option maxHeartbeats 2600000

theorem compact_component_onto_of_open_closed {X Y:Type*}
    [TopologicalSpace X][T2Space X][CompactSpace X]
    [TopologicalSpace Y][T2Space Y][ConnectedSpace Y]
    {f:X→Y}(hf:Continuous f)(ho:IsOpenMap f)(hc:IsClosedMap f)(x:X):
    f '' connectedComponent x=univ:=by
  apply Subset.antisymm (subset_univ _)
  intro y _
  let I:Type _ := {U:Set X//IsClopen U∧x∈U}
  let U:I:=⟨univ,isClopen_univ,mem_univ x⟩
  letI : Nonempty I := ⟨U⟩
  let S:I→Set X:=fun U=>U.val∩f⁻¹' {y}
  have hS(U:I):IsClosed (S U):=U.property.1.1.inter (isClosed_singleton.preimage hf)
  have hN(U:I):(S U).Nonempty:=by
    have hImg:f '' U.val=univ:=IsClopen.eq_univ
      ⟨hc _ U.property.1.1,ho _ U.property.1.2⟩ ((show U.val.Nonempty from ⟨x,U.property.2⟩).image f)
    have hy:y∈f '' U.val:=hImg.symm ▸ mem_univ y
    obtain ⟨z,hz,he⟩:=hy
    exact ⟨z,hz,he⟩
  have hDir:Directed (·⊇·) S:=by
    intro U V
    let W:I:=⟨U.val∩V.val,U.property.1.inter V.property.1,⟨U.property.2,V.property.2⟩⟩
    exact ⟨W,fun z hz=>⟨hz.1.1,hz.2⟩,fun z hz=>⟨hz.1.2,hz.2⟩⟩
  obtain ⟨z,hz⟩:=IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S hDir hN
    (fun U=>(hS U).isCompact) hS
  have hzC:z∈connectedComponent x:=by
    rw[connectedComponent_eq_iInter_isClopen]
    exact mem_iInter.2 (fun U=>(mem_iInter.1 hz U).1)
  exact ⟨z,hzC,(mem_iInter.1 hz U).2⟩

theorem actual_proper_open_compact_preimage_component_onto {f:ℂ→ℂ}(hP:IsProperMap f)(ho:IsOpenMap f)
    {K:Set ℂ}(hK:IsCompact K)(hConn:IsPreconnected K){z:ℂ}(hz:f z∈K):
    f '' connectedComponentIn ((f)⁻¹' K) z=K:=by
  let X:Set ℂ:=f⁻¹' K
  letI : CompactSpace X:=isCompact_iff_compactSpace.1 (hP.isCompact_preimage hK)
  letI : ConnectedSpace K:=isConnected_iff_connectedSpace.1 ⟨⟨f z,hz⟩,hConn⟩
  let F:X→K:=K.restrictPreimage f
  have hF:Continuous F:=hP.continuous.restrictPreimage
  have hFo:IsOpenMap F:=ho.restrictPreimage K
  have hFc:IsClosedMap F:=hP.isClosedMap.restrictPreimage K
  have hOnto:=compact_component_onto_of_open_closed hF hFo hFc (⟨z,hz⟩:X)
  rw[connectedComponentIn_eq_image (F:=f⁻¹' K) (x:=z) (show z∈f⁻¹' K from hz)]
  apply Subset.antisymm
  · rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
    exact w.property
  · intro y hy
    have hY:(⟨y,hy⟩:K)∈F '' connectedComponent (⟨z,hz⟩:X):=hOnto.symm ▸ mem_univ _
    obtain ⟨w,hw,he⟩:=hY
    exact ⟨w.val,⟨w,hw,rfl⟩,congrArg Subtype.val he⟩

theorem actual_compact_preimage_component_onto {d:ℕ}(hd:2≤d)(c:ℂ)
    {K:Set ℂ}(hK:IsCompact K)(hConn:IsPreconnected K){z:ℂ}(hz:criticalIter d c z∈K):
    criticalIter d c '' connectedComponentIn ((criticalIter d c)⁻¹' K) z=K:=
  actual_proper_open_compact_preimage_component_onto (actual_criticalIter_proper hd c)
    (criticalIter_isOpenMap hd c) hK hConn hz

theorem actual_compact_preimage_component {d:ℕ}(hd:2≤d)(c:ℂ)
    {K:Set ℂ}(hK:IsCompact K)(hConn:IsPreconnected K){z:ℂ}(hz:criticalIter d c z∈K):
    let U:=connectedComponentIn ((criticalIter d c)⁻¹' K) z
    IsCompact U∧IsPreconnected U∧z∈U∧criticalIter d c '' U=K:=by
  dsimp
  have hP:=actual_criticalIter_proper hd c
  have hX:=hP.isCompact_preimage hK
  refine ⟨?_,isPreconnected_connectedComponentIn,mem_connectedComponentIn hz,
    actual_compact_preimage_component_onto hd c hK hConn hz⟩
  rw[connectedComponentIn_eq_image (F:=(criticalIter d c)⁻¹' K) (x:=z)
    (show z∈(criticalIter d c)⁻¹' K from hz)]
  letI : CompactSpace ((criticalIter d c)⁻¹' K):=isCompact_iff_compactSpace.1 hX
  exact isClosed_connectedComponent.isCompact.image continuous_subtype_val

theorem actual_iterate_proper_open {d:ℕ}(hd:2≤d)(c:ℂ)(n:ℕ):
    IsProperMap ((criticalIter d c)^[n])∧IsOpenMap ((criticalIter d c)^[n]):=by
  induction n with
  | zero=>simpa only[iterate_zero] using
      (show IsProperMap (id:ℂ→ℂ)∧IsOpenMap (id:ℂ→ℂ) from ⟨isProperMap_id,fun U hU=>by simpa using hU⟩)
  | succ n ih=>
    rw[Function.iterate_succ]
    exact ⟨ih.1.comp (actual_criticalIter_proper hd c),ih.2.comp (criticalIter_isOpenMap hd c)⟩

theorem actual_compact_iterate_preimage_component {d:ℕ}(hd:2≤d)(c:ℂ)(n:ℕ)
    {K:Set ℂ}(hK:IsCompact K)(hConn:IsPreconnected K){z:ℂ}(hz:(criticalIter d c)^[n] z∈K):
    let U:=connectedComponentIn (((criticalIter d c)^[n])⁻¹' K) z
    IsCompact U∧IsPreconnected U∧z∈U∧(criticalIter d c)^[n] '' U=K:=by
  dsimp
  obtain ⟨hP,ho⟩:=actual_iterate_proper_open hd c n
  have hX:=hP.isCompact_preimage hK
  refine ⟨?_,isPreconnected_connectedComponentIn,mem_connectedComponentIn hz,
    actual_proper_open_compact_preimage_component_onto hP ho hK hConn hz⟩
  rw[connectedComponentIn_eq_image (F:=((criticalIter d c)^[n])⁻¹' K) (x:=z)
    (show z∈((criticalIter d c)^[n])⁻¹' K from hz)]
  letI : CompactSpace (((criticalIter d c)^[n])⁻¹' K):=isCompact_iff_compactSpace.1 hX
  exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
end GeneralMultibrot.ActualPrimitiveCompactPreimageOnto

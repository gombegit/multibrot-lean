/- Reconstructed generic compact inverse-component census from the
checkpoint's compact open finite-fiber clopen theorem. Actual connected
components, not a synthetic partition. Requires a fresh kernel check. -/
module
public import GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
public import GeneralMultibrot.ActualPrimitiveCompactPhaseFullness
public import GeneralMultibrot.ActualPrimitiveCompactFiberComponents
@[expose] public section
noncomputable section
open Set Filter Topology Function Metric
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveCompactFiberComponents
open GeneralMultibrot.ActualPrimitiveCompactPhaseFullness
open scoped Classical
namespace GeneralMultibrot.ActualPrimitiveGenericInverseParts
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000

def InvComp (F:ℂ→ℂ)(K:Set ℂ):Set (Set ℂ):=
  {C|∃x∈F⁻¹'K,C=connectedComponentIn (F⁻¹'K) x}

theorem actual_component_sub {F:ℂ→ℂ}{K:Set ℂ}(C:InvComp F K):C.val⊆F⁻¹'K:=by
  obtain ⟨x,hx,hC⟩:=C.2
  rw[hC]
  exact connectedComponentIn_subset _ _

theorem actual_component_compact {F:ℂ→ℂ}(hF:IsProperMap F){K:Set ℂ}(hK:IsCompact K)(C:InvComp F K):
    IsCompact C.val:=by
  obtain ⟨x,hx,hC⟩:=C.2
  rw[hC]
  exact (hF.isCompact_preimage hK).of_isClosed_subset
    ((hK.isClosed.preimage hF.continuous).connectedComponentIn) (connectedComponentIn_subset _ _)

theorem actual_component_preconnected {F:ℂ→ℂ}{K:Set ℂ}(C:InvComp F K):IsPreconnected C.val:=by
  obtain ⟨x,hx,hC⟩:=C.2
  rw[hC]
  exact isPreconnected_connectedComponentIn

theorem actual_component_onto {F:ℂ→ℂ}(hF:IsProperMap F)(hFo:IsOpenMap F)
    (hFin:∀y:ℂ,(F⁻¹'{y}).Finite){K:Set ℂ}(hK:IsCompact K)(hConn:IsPreconnected K)(C:InvComp F K):
    F '' C.val=K:=by
  let X:=F⁻¹'K
  haveI:CompactSpace X:=isCompact_iff_compactSpace.1 (hF.isCompact_preimage hK)
  haveI:PreconnectedSpace K:=isPreconnected_iff_preconnectedSpace.1 hConn
  let f:X→K:=K.restrictPreimage F
  have hf:Continuous f:=(hF.continuous.comp continuous_subtype_val).subtype_mk _
  have hOpen:IsOpenMap f:=hFo.restrictPreimage K
  have hFinite(y:K):(f⁻¹'{y}).Finite:=
    ((hFin y.val).preimage Subtype.val_injective.injOn).subset
      (fun w hw=>congrArg Subtype.val (mem_singleton_iff.1 hw))
  apply subset_antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact actual_component_sub C hz
  · intro y hy
    obtain ⟨x,hx,hC⟩:=C.2
    let x':X:=⟨x,hx⟩
    obtain ⟨z,hz,he⟩:=compact_open_component_onto hf hOpen hFinite x' ⟨y,hy⟩
    refine ⟨z.val,?_,congrArg Subtype.val he⟩
    rw[hC,connectedComponentIn_eq_image hx]
    exact ⟨z,hz,rfl⟩

theorem actual_component_full {F:ℂ→ℂ}(hF:IsProperMap F)(hFo:IsOpenMap F)
    {K:Set ℂ}(hK:IsCompact K)(hFull:IsPreconnected Kᶜ)(C:InvComp F K):
    IsPreconnected C.valᶜ:=by
  have hC:=actual_component_compact hF hK C
  obtain ⟨x,hx,hEq⟩:=C.2
  rw[hEq] at hC ⊢
  exact actual_compact_preimage_component_full hF.continuous hFo hK hFull hC.isBounded

theorem actual_component_nontriv {F:ℂ→ℂ}(hF:IsProperMap F)(hFo:IsOpenMap F)
    (hFin:∀y:ℂ,(F⁻¹'{y}).Finite){K:Set ℂ}(hK:IsCompact K)(hConn:IsPreconnected K)
    (hNon:K.Nontrivial)(C:InvComp F K):C.val.Nontrivial:=by
  obtain ⟨a,ha,b,hb,hab⟩:=hNon
  have hIm:=actual_component_onto hF hFo hFin hK hConn C
  obtain ⟨x,hx,hxa⟩:=show a∈F '' C.val from hIm.symm▸ha
  obtain ⟨y,hy,hyb⟩:=show b∈F '' C.val from hIm.symm▸hb
  exact ⟨x,hx,y,hy,fun he=>hab (hxa.symm.trans ((congrArg F he).trans hyb))⟩

theorem actual_component_disjoint {F:ℂ→ℂ}{K:Set ℂ}{C D:InvComp F K}(hne:C≠D):
    Disjoint C.val D.val:=by
  apply disjoint_left.2
  intro z hz hz'
  apply hne
  apply Subtype.ext
  obtain ⟨x,hx,hC⟩:=C.2
  obtain ⟨y,hy,hD⟩:=D.2
  rw[hC,hD]
  exact (connectedComponentIn_eq (hC▸hz)).trans (connectedComponentIn_eq (hD▸hz')).symm

theorem actual_component_finite {F:ℂ→ℂ}(hF:IsProperMap F)(hFo:IsOpenMap F)
    (hFin:∀y:ℂ,(F⁻¹'{y}).Finite){K:Set ℂ}(hK:IsCompact K)(hConn:IsPreconnected K)
    (hNon:K.Nonempty):Finite (InvComp F K):=by
  obtain ⟨y,hy⟩:=hNon
  let Y:=F⁻¹'({y}:Set ℂ)
  haveI:Finite Y:=(hFin y).to_subtype
  let q:Y→InvComp F K:=fun z=>⟨connectedComponentIn (F⁻¹'K) z,⟨z,by change F z.val∈K;rw[z.2];exact hy,rfl⟩⟩
  apply Finite.of_surjective q
  intro C
  obtain ⟨x,hx,hEq⟩:=C.2
  obtain ⟨z,hz,hzy⟩:=show y∈F '' C.val from (actual_component_onto hF hFo hFin hK hConn C).symm▸hy
  refine ⟨⟨z,hzy⟩,Subtype.ext ?_⟩
  change connectedComponentIn (F⁻¹'K) z=C.val
  rw[hEq]
  exact (connectedComponentIn_eq (hEq▸hz)).symm

def InverseParts {K:Set ℂ}(F:ℂ→ℂ)(P:Parts K):Type:=Σi:Fin P.n,InvComp F (P.E i)
def physicalPart {K:Set ℂ}{F:ℂ→ℂ}{P:Parts K}(i:InverseParts F P):Set ℂ:=i.2.val

theorem actual_inverse_parts_finite {F:ℂ→ℂ}(hF:IsProperMap F)(hFo:IsOpenMap F)
    (hFin:∀y:ℂ,(F⁻¹'{y}).Finite){K:Set ℂ}(P:Parts K):Finite (InverseParts F P):=by
  letI(i:Fin P.n):Finite (InvComp F (P.E i)):=actual_component_finite hF hFo hFin (P.compact i) (P.connected i) (P.nonempty i)
  unfold InverseParts
  infer_instance

theorem actual_inverse_parts_disjoint {K:Set ℂ}{F:ℂ→ℂ}(P:Parts K):
    Pairwise (Disjoint on (fun i:InverseParts F P=>physicalPart i)):=by
  rintro ⟨i,C⟩ ⟨j,D⟩ h
  by_cases he:i=j
  · subst j
    exact actual_component_disjoint (fun he=>h (by change C=D at he;subst D;rfl))
  · apply disjoint_left.2
    intro z hz hz'
    exact disjoint_left.1 (P.disj he) (actual_component_sub C hz) (actual_component_sub D hz')

theorem actual_inverse_parts_union {K:Set ℂ}{F:ℂ→ℂ}(P:Parts K):
    F⁻¹'K=⋃i:InverseParts F P,physicalPart i:=by
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 (P.actual_whole_union▸hz)
    exact mem_iUnion.2 ⟨⟨i,⟨connectedComponentIn (F⁻¹'P.E i) z,⟨z,hi,rfl⟩⟩⟩,mem_connectedComponentIn hi⟩
  · intro hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    exact P.sub i.1 (actual_component_sub i.2 hi)

theorem actual_inverse_partition {F:ℂ→ℂ}(hF:IsProperMap F)(hFo:IsOpenMap F)
    (hFin:∀y:ℂ,(F⁻¹'{y}).Finite){K:Set ℂ}(P:Parts K):Nonempty (Parts (F⁻¹'K)):=by
  letI:=actual_inverse_parts_finite hF hFo hFin P
  letI:Fintype (InverseParts F P):=Fintype.ofFinite _
  let e:Fin (Fintype.card (InverseParts F P))≃InverseParts F P:=(Fintype.equivFin _).symm
  refine ⟨⟨_,fun i=>physicalPart (e i),fun i=>actual_component_compact hF (P.compact (e i).1) (e i).2,
    fun i=>actual_component_preconnected (e i).2,fun i=>actual_component_full hF hFo (P.compact (e i).1) (P.full (e i).1) (e i).2,
    fun i=>actual_component_nontriv hF hFo hFin (P.compact (e i).1) (P.connected (e i).1) (P.nontriv (e i).1) (e i).2,
    fun i j hne=>actual_inverse_parts_disjoint P (e.injective.ne hne),?_⟩⟩
  rw[actual_inverse_parts_union P]
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    exact ⟨(e.symm i).val,(e.symm i).isLt,by simpa only[e.apply_symm_apply] using hi⟩
  · rintro ⟨i,hi,hz⟩
    exact mem_iUnion.2 ⟨e ⟨i,hi⟩,hz⟩
end GeneralMultibrot.ActualPrimitiveGenericInverseParts

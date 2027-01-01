/- Physical finite corrected-cover factor properness is purely
covering-theoretic. No global straightening of the corrected map
or arbitrary conformal metric hypothesis enters. -/
module
public import GeneralMultibrot.PrimitiveActualGaloisFactor
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
@[expose] public section
noncomputable section
open Set Filter Topology Function
namespace GeneralMultibrot.ActualPrimitivePseudoFiniteCoverFactorProper
set_option maxHeartbeats 2000000
variable {S E X:Type*}[TopologicalSpace S][TopologicalSpace E][TopologicalSpace X]

/-- A finite unbranched covering sends closed sets to closed sets.
On a genuine evenly covered neighborhood this is projection past a
compact finite fiber, not any global properness hypothesis. -/
theorem actual_finite_cover_closed {G:S→X}(hG:IsCoveringMap G)
    (hFin:∀x:X,(G ⁻¹' {x}).Finite):IsClosedMap G:=by
  intro B hB
  rw [←isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.2
  intro x hx
  obtain ⟨hDisc,U,hxU,hU,hGU,H,hH⟩:=hG x
  letI:Finite ↥(G ⁻¹' {x}):=(hFin x).to_subtype
  letI:CompactSpace ↥(G ⁻¹' {x}):=Finite.compactSpace
  let D:Set (G ⁻¹' U):=Subtype.val ⁻¹' B
  have hD:IsClosed D:=hB.preimage continuous_subtype_val
  let A:Set (U×↥(G ⁻¹' {x})):=H '' D
  have hA:IsClosed A:=H.isClosedMap _ hD
  let C:Set U:=Prod.fst '' A
  have hC:IsClosed C:=isClosedMap_fst_of_compactSpace _ hA
  have hxC:(⟨x,hxU⟩:U)∉C:=by
    rintro ⟨v,⟨z,hz,rfl⟩,he⟩
    have hxz:G (z:S)=x:=(hH z).symm.trans (congrArg Subtype.val he)
    exact hx ⟨z,hz,hxz⟩
  let W:Set X:=Subtype.val '' Cᶜ
  have hW:IsOpen W:=hU.isOpenMap_subtype_val _ hC.isOpen_compl
  have hxW:x∈W:=⟨⟨x,hxU⟩,hxC,rfl⟩
  have hWsub:W⊆(G '' B)ᶜ:=by
    rintro _ ⟨v,hv,rfl⟩ ⟨z,hz,hGz⟩
    let z':G ⁻¹' U:=⟨z,by change G z∈U;rw [hGz];exact v.property⟩
    have hV:(H z').1=v:=Subtype.ext ((hH z').trans hGz)
    exact hv ⟨H z',mem_image_of_mem H hz,hV⟩
  exact mem_of_superset (hW.mem_nhds hxW) hWsub

/-- Actual finite covering properness follows, with compact actual
fibers. -/
theorem actual_finite_cover_proper {G:S→X}(hG:IsCoveringMap G)
    (hFin:∀x:X,(G ⁻¹' {x}).Finite):IsProperMap G:=
  isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨hG.continuous,actual_finite_cover_closed hG hFin,fun x=>(hFin x).isCompact⟩

variable [T2Space S][T2Space E][CompactlyCoherentSpace E]
variable {P:E→X}{G:S→X}{F:S→E}(hp:IsCoveringMap P)(hG:IsCoveringMap G)
variable (hF:Continuous F)(hComp:∀z,P (F z)=G z)(hFin:∀x:X,(G ⁻¹' {x}).Finite)

include hp hG hF hComp hFin in
/-- The physical factor of the actual finite regular Galois projection
is itself proper and covering. Properness comes from compact inverse
images under the full projection, local homeomorphism from actual
composition, and finite fibers from literal subset of a full fiber. -/
theorem actual_finite_factor_covering : IsProperMap F∧IsCoveringMap F:=by
  have hGpr:=actual_finite_cover_proper hG hFin
  have hPr:IsProperMap F:=by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hF,fun B hB=>?_⟩
    have hCmp:IsCompact (G ⁻¹' (P '' B)):=hGpr.isCompact_preimage (hB.image hp.continuous)
    refine hCmp.of_isClosed_subset (hB.isClosed.preimage hF) ?_
    intro z hz
    exact ⟨F z,hz,hComp z⟩
  have hLH:IsLocalHomeomorph F:=by
    apply IsLocalHomeomorph.of_comp (g:=P) (f:=F) _ hp.isLocalHomeomorph hF
    have he:P∘F=G:=funext hComp
    rw [he]
    exact hG.isLocalHomeomorph
  have hFF(x:E):(F ⁻¹' {x}).Finite:=(hFin (P x)).subset (fun z hz=>by change F z=x at hz;change G z=P x;rw [←hComp,hz])
  refine ⟨hPr,isCoveringMap_iff_isCoveringMapOn_univ.2 ?_⟩
  exact hPr.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun x _=>hFF x) hLH.isLocalHomeomorphOn
end GeneralMultibrot.ActualPrimitivePseudoFiniteCoverFactorProper

open GeneralMultibrot.GaloisFrameCover GeneralMultibrot.PrimitiveActualGaloisAction GeneralMultibrot.PrimitiveActualGaloisFactor
namespace GeneralMultibrot.ActualPrimitivePseudoPhysicalFactorCover
set_option maxHeartbeats 1800000
variable {E X:Type}[TopologicalSpace E][T2Space E][CompactlyCoherentSpace E][TopologicalSpace X][LocallyPathConnectedSpace X]
variable {P:E→X}(hp:IsCoveringMap P){x₀:X}{m:ℕ}
variable (u:Fin (m+1)≃↥(P ⁻¹' {x₀}))(hFin:∀x:X,(P ⁻¹' {x}).Finite)

include hFin in
/-- Every actual connected regular-frame fiber is finite: it injects
into the actual finite space of ordered distinct original sheets. -/
theorem actual_regular_frame_finite (x:X):(projection u ⁻¹' {x}).Finite:=by
  letI:Finite ↥(P ⁻¹' {x}):=(hFin x).to_subtype
  letI:Finite (LabelFrame (P ⁻¹' {x}) m):=inferInstance
  let v:(projection u ⁻¹' {x})→(frameProjection P m ⁻¹' {x}):=fun z=>⟨z.val.val,z.property⟩
  have hv:Injective v:=by
    intro z w he
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun t:(frameProjection P m ⁻¹' {x})=>t.val) he
  letI:Finite ↥(projection u ⁻¹' {x}):=Finite.of_injective ((frameFiberEquiv x) ∘ v) ((frameFiberEquiv x).injective.comp hv)
  exact Set.toFinite _

include hp hFin in
theorem actual_regular_factor_covering : IsProperMap (factor u)∧IsCoveringMap (factor u):=
  GeneralMultibrot.ActualPrimitivePseudoFiniteCoverFactorProper.actual_finite_factor_covering hp (projection_cover hp u)
    (factor_cont u) (projection_factor u) (actual_regular_frame_finite u hFin)
end GeneralMultibrot.ActualPrimitivePseudoPhysicalFactorCover

/-
Private all-degree Multibrot AL S3. Actual complete inverse sheets
of one genuine simply connected star disk are exactly its actual
connected inverse components; each contains precisely one marked
physical preimage of the central vertex. The common true Riemann
chart parametrizes the star, not a guessed finite graph.
-/
module
public import GeneralMultibrot.ActualFineRectangleLifts
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot.ActualFineRectangleLifts
noncomputable section
namespace GeneralMultibrot.ActualFineStarCoverSheets
set_option maxHeartbeats 1200000

/-- Disjoint exhaustive connected open sheets of a genuine inverse
star disk are the exact physical connected components, and the
selected central mark has one and only one preimage in each. -/
theorem actual_star_inverse_components_from_sheets {m:ℕ}{A X:Set ℂ}{G q:ℂ→ℂ}
    (hAo:IsOpen A)(hAc:IsPreconnected A){z₀:ℂ}(hz₀:z₀∈A)(hqI:InjOn q A)
    (L:Fin m→ℂ→ℂ)
    (hL:∀i,DifferentiableOn ℂ (L i) A∧MapsTo (L i) A X∧InjOn (L i) A∧∀z∈A,G (L i z)=q z)
    (hDis:∀i j,i≠j→Disjoint ((L i) '' A) ((L j) '' A))
    (hFull:(⋃i,L i '' A)=X∩G ⁻¹'(q '' A)):
    let W:=X∩G ⁻¹'(q '' A)
    (∀i,L i '' A=connectedComponentIn W (L i z₀)∧
      ∀w∈L i '' A,G w=q z₀→w=L i z₀)∧
    (∀w∈W,∃! i:Fin m,w∈L i '' A)∧
    (∀w∈W,G w=q z₀→∃!i:Fin m,w=L i z₀):=by
  let W:=X∩G ⁻¹'(q '' A)
  let U:=fun i:Fin m=>L i '' A
  have hUo(i:Fin m):IsOpen (U i):=TauCeti.isOpen_image_of_differentiableOn_of_injOn hAo (hL i).1 (hL i).2.2.1
  have hUc(i:Fin m):IsPreconnected (U i):=hAc.image _ (hL i).1.continuousOn
  have hUW(i:Fin m):U i⊆W:=(subset_iUnion U i).trans hFull.le
  have hC(i:Fin m):U i=connectedComponentIn W (L i z₀):=by
    have hzU:L i z₀∈U i:=mem_image_of_mem _ hz₀
    have hzW:=hUW i hzU
    apply subset_antisymm ((hUc i).subset_connectedComponentIn hzU (hUW i))
    let V:Set W:=Subtype.val ⁻¹' U i
    have hVopen:IsOpen V:=(hUo i).preimage continuous_subtype_val
    have hVclosed:IsClosed V:=by
      have hVC:Vᶜ=⋃j:{j:Fin m//j≠i},Subtype.val ⁻¹' U j.1:=by
        ext z;constructor
        · intro hz
          obtain ⟨j,hj⟩:=mem_iUnion.mp (show z.1∈⋃j,U j from hFull.symm ▸ z.2)
          have hne:j≠i:=by
            intro he; subst j; exact hz hj
          exact mem_iUnion.mpr ⟨⟨j,hne⟩,hj⟩
        · intro hz
          obtain ⟨j,hj⟩:=mem_iUnion.mp hz
          exact fun h=>disjoint_left.mp (hDis j.1 i j.2) hj h
      apply isOpen_compl_iff.mp
      rw [hVC]
      exact isOpen_iUnion fun j=>(hUo j.1).preimage continuous_subtype_val
    rw [connectedComponentIn_eq_image hzW]
    rintro w ⟨v,hv,rfl⟩
    exact (show IsClopen V from ⟨hVclosed,hVopen⟩).connectedComponent_subset (show (⟨L i z₀,hzW⟩:W)∈V from hzU) hv
  have hMark(i:Fin m)(w:ℂ)(hw:w∈U i)(hG:G w=q z₀):w=L i z₀:=by
    obtain ⟨z,hz,rfl⟩:=hw
    have he:q z=q z₀:=((hL i).2.2.2 z hz).symm.trans hG
    exact congrArg (L i) (hqI hz hz₀ he)
  have hUnique:∀w∈W,∃! i:Fin m,w∈U i:=by
    intro w hw
    have hwu:w∈⋃j,U j:=hFull.symm ▸ (show w∈X∩G ⁻¹'(q '' A) from hw)
    obtain ⟨i,hi⟩:=mem_iUnion.mp hwu
    refine ⟨i,hi,fun j hj=>?_⟩
    by_contra hne
    exact disjoint_left.mp (hDis j i hne) hj hi
  refine ⟨fun i=>⟨hC i,hMark i⟩,hUnique,?_⟩
  intro w hw hwG
  obtain ⟨i,hi,hui⟩:=hUnique w hw
  exact ⟨i,hMark i w hi hwG,fun j hj=>hui j (hj.symm ▸ mem_image_of_mem (L j) hz₀)⟩

/-- Complete inverse-component census of the true marked star disk,
using the full actual analytic cover and genuine chart onto the star. -/
theorem actual_complete_marked_star_sheets {A X Y:Set ℂ}{G q:ℂ→ℂ}
    (hAo:IsOpen A)(hAc:Convex ℝ A)(hX:IsOpen X)(hG:DifferentiableOn ℂ G X)
    (hGn:∀x∈X,deriv G x≠0)(hm:MapsTo G X Y)(hCov:IsCoveringMap hm.restrict)
    (hq:DifferentiableOn ℂ q A)(hqm:MapsTo q A Y)(hqI:InjOn q A)
    {z₀:ℂ}(hz₀:z₀∈A){m:ℕ}(hFin:{x:ℂ|x∈X∧G x=q z₀}.Finite)
    (hCard:{x:ℂ|x∈X∧G x=q z₀}.ncard=m):
    ∃L:Fin m→ℂ→ℂ,
      (∀i,DifferentiableOn ℂ (L i) A∧MapsTo (L i) A X∧InjOn (L i) A∧∀z∈A,G (L i z)=q z)∧
      (∀i,L i '' A=connectedComponentIn (X∩G ⁻¹'(q '' A)) (L i z₀)∧
        ∀w∈L i '' A,G w=q z₀→w=L i z₀)∧
      ∀w∈X∩G ⁻¹'(q '' A),∃!i:Fin m,w∈L i '' A:=by
  obtain ⟨L,hL,hDis,hFull⟩:=actual_complete_rectangle_sheet_family hAo hAc hX hG hGn hm hCov hq hqm hqI hz₀ hFin hCard
  obtain ⟨hC,hU,_⟩:=actual_star_inverse_components_from_sheets hAo hAc.isPreconnected hz₀ hqI L hL hDis hFull
  exact ⟨L,hL,hC,hU⟩

end GeneralMultibrot.ActualFineStarCoverSheets

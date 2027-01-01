/- Local compact collapse inside an arbitrary literal positive Jordan
source contour, not necessarily a global equipotential in another
punctured domain. The semiclosed collar comes from the actual
physical pair (W,G), and the chosen root is inside G. -/
module
public import GeneralMultibrot.ActualPrimitiveCollarProduct
public import GeneralMultibrot.ActualPrimitiveRelativeFiniteCollapse
public import GeneralMultibrot.ActualPrimitiveFiniteCollapseEnds
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
public import GeneralMultibrot.TauCeti.Analysis.Complex.PlaneSeparation.Inside
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualPrimitiveFullSemiClosedCollar
open GeneralMultibrot.ActualPrimitiveCollarProduct
open GeneralMultibrot.ActualPrimitiveLocalCollapse
open GeneralMultibrot.ActualPrimitiveRelativeFiniteCollapse
open GeneralMultibrot.ActualPrimitiveFiniteCollapse
namespace GeneralMultibrot.ActualPrimitiveArbitraryLocalCollapse
set_option maxHeartbeats 4200000
variable {W G:Set ℂ}
theorem actual_local_collapse_of_jordan (hW:TauCeti.IsJordanDomain W)
    (hG:IsCompact G)(hC:IsPreconnected G)(hF:IsPreconnected Gᶜ)(hN:G.Nontrivial)(hSub:G⊆W)
    {x:ℂ}(hx:x∈G):∃D:Data W G,D.x=x:=by
  have hI:W=TauCeti.filledHull (frontier W)\frontier W:=
    hW.isJordanCurve_frontier.eq_filledHull_sdiff_of_isOpen_of_isBounded hW.isOpen hW.isBounded
  have hxI:x∈TauCeti.filledHull (frontier W)\frontier W:=hI ▸ hSub hx
  obtain ⟨A,hA0,_,hA,_⟩:=hW.isJordanCurve_frontier.exists_homeomorph_image_sphere_of_mem hxI
  obtain ⟨C⟩:=actual_semiclosed_collar hW hG hC hF hN hSub
  let B:=actual_collar_product C hW.isOpen hW.isBounded hG hSub
  let D:Data W G:=⟨A,hI.trans hA.symm,B,actual_collar_product_outer C hW.isOpen hW.isBounded hG hSub,hG,hSub,hA0.symm ▸ hx⟩
  exact ⟨D,hA0⟩
variable {n:ℕ}{W' G':Fin n→Set ℂ}
variable (F:Family W' G')
variable (hNon:∀i,(G' i).Nonempty)(hDis:Pairwise (Disjoint on G'))
include hNon in
theorem actual_collapse_mark_eq(i:Fin n):F.collapseData.pt hNon i=F.mark i:=by
  let z:ℂ:=(F.D i).x
  have hz:z∈G' i:=(F.D i).root
  have hMap:F.map z=F.mark i:=by rw [F.map_on i ((F.D i).sub hz),(F.D i).map_core z hz];rfl
  exact (F.collapseData.map_eq_pt hNon i hz).symm.trans hMap
variable {V:Set ℂ}(hSub:∀i,W' i⊆V)
include hSub in
theorem actual_collapse_outer_iff(z:ℂ):F.map z∈V↔z∈V:=by
  by_cases hz:z∈F.host
  · obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    exact iff_of_true (hSub i ((F.map_mem i z).2 hi)) (hSub i hi)
  · rw [F.map_off z hz]
/-- Genuine restriction of a full exterior homeomorphism to the same
actual outer domain, given its physical outer-domain invariance. -/
def restrictExterior {K L V:Set ℂ}(E:↥(Kᶜ)≃ₜ↥(Lᶜ))
    (hV:∀z:↥(Kᶜ),(E z:ℂ)∈V↔(z:ℂ)∈V):↥(V\K)≃ₜ↥(V\L):=by
  let f:↥(V\K)→↥(V\L):=fun z=>⟨E ⟨z,z.property.2⟩,(hV _).2 z.property.1,(E ⟨z,z.property.2⟩).property⟩
  let g:↥(V\L)→↥(V\K):=fun z=>⟨E.symm ⟨z,z.property.2⟩,by
    apply (hV _).1
    change (E (E.symm ⟨z,z.property.2⟩):ℂ)∈V
    rw [E.apply_symm_apply];exact z.property.1,(E.symm ⟨z,z.property.2⟩).property⟩
  have hfg:LeftInverse g f:=by
    intro z;apply Subtype.ext;change (E.symm (E ⟨z,z.property.2⟩):ℂ)=z;rw [E.symm_apply_apply]
  have hgf:RightInverse g f:=by
    intro z;apply Subtype.ext;change (E (E.symm ⟨z,z.property.2⟩):ℂ)=z;rw [E.apply_symm_apply]
  exact ⟨⟨f,g,hfg,hgf⟩,((continuous_subtype_val.comp E.continuous).comp (continuous_subtype_val.subtype_mk _)).subtype_mk _,
    ((continuous_subtype_val.comp E.symm.continuous).comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩

def collapseExterior:↥((⋃i,G' i)ᶜ)≃ₜ↥((range F.mark)ᶜ):=
  (F.collapseData.exteriorHomeo hNon hDis).trans (Homeomorph.setCongr (by
    have he:F.collapseData.pt hNon=F.mark:=funext (actual_collapse_mark_eq F hNon)
    rw [he]))
theorem collapseExterior_apply(z:↥((⋃i,G' i)ᶜ)):(collapseExterior F hNon hDis z:ℂ)=F.map z:=rfl

def boundedCollapse:↥(V\⋃i,G' i)≃ₜ↥(V\range F.mark):=
  restrictExterior (collapseExterior F hNon hDis) (fun z=>actual_collapse_outer_iff F hSub z)
theorem boundedCollapse_apply(z:↥(V\⋃i,G' i)):(boundedCollapse F hNon hDis hSub z:ℂ)=F.map z:=rfl
end GeneralMultibrot.ActualPrimitiveArbitraryLocalCollapse
#print axioms GeneralMultibrot.ActualPrimitiveArbitraryLocalCollapse.actual_local_collapse_of_jordan
#print axioms GeneralMultibrot.ActualPrimitiveArbitraryLocalCollapse.boundedCollapse

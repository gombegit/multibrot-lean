/- Recovery reconstruction: local lower selected proper-class lift
count. The global regular covering may have enormous degree, but
each starting component has exactly its own bounded regular degree.
No global d^(τp) factor enters this estimate. -/
module
public import GeneralMultibrot.ActualALSewnUpperSegmentFields
public import GeneralMultibrot.ActualALSewnThinFiberBound
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical unitInterval
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnUpperCollarGeometry GeneralMultibrot.ActualALSewnThinFiberBound
open GeneralMultibrot.ActualPrimitiveNestedIslandCover GeneralMultibrot.PrimitiveCoverIslandRank
open GeneralMultibrot.ActualPrimitiveProperLiftClasses GeneralMultibrot.ActualPrimitiveProperClassEquiv
open GeneralMultibrot.ActualPrimitiveCanonicalHomotopyIff GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.ActualPrimitiveSourceSegmentClasses GeneralMultibrot.ActualPrimitiveProjectedSegmentClasses
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.ActualPrimitiveUpperMarkedEnds
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualALSewnLowerClassCount
set_option maxHeartbeats 3000000
variable {d t e p τ:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}{D:RegularData R}{w:target R}
variable {M:LocalMarks (p:=p) (τ:=τ) D w}
variable (Q:UpperCollars D w M)

theorem actual_large_disk_fiber_bound(i:ZMod p)(a:Sheet w)(y:target R):
    (connectedComponentIn ((proj R)⁻¹'Q.large i) (sheetAt D w M i a)∩(proj R)⁻¹'{y}).encard≤
      deg D w M (dk D w M i a):=by
  let V:=connectedComponentIn ((proj R)⁻¹'Q.large i) (sheetAt D w M i a)
  have hBase:(V∩(proj R)⁻¹'{(M.x i:target R)}).encard≤deg D w M (dk D w M i a):=by
    have hSub:V∩(proj R)⁻¹'{(M.x i:target R)}⊆diskSet D w M i a∩(proj R)⁻¹'{(M.x i:target R)}:=by
      intro z hz
      letI:LocallyPathConnectedSpace (target R):=D.targetOpen.locallyPathConnectedSpace
      obtain ⟨T,h0,hInto,h1,hSmall⟩:=Q.clamp i
      have hx:proj R (sheetAt D w M i a)∈localRegion R (M.V i):=by
        rw[actual_sheetAt_proj];exact (M.x i).property
      have hy:proj R z∈localRegion R (M.V i):=by
        rw[show proj R z=M.x i from hz.2];exact (M.x i).property
      exact ⟨actual_nested_component_reflect D.cover (Q.smallSub i) (Q.largeOpen i)
        T h0 h1 hSmall hx hy hz.1,hz.2⟩
    exact (Set.encard_le_encard hSub).trans (actual_marked_component_fiber_budget D w M i a)
  letI:PathConnectedSpace (Q.large i):=(Q.largeRank i).1
  exact component_fiber_bound D.cover (Q.smallSub i (M.x i).property) hBase y

variable {m:ℕ}{Xs:Set ℂ}{Ns:Option (Fin m)→Filter ℂ}{Ps:Option (Fin m)→ℂ→ℂ}{hs:Option (Fin m)→ℝ}
variable (Hs:Sys Xs Ns Ps hs)(Ls:LowSystem Hs)
variable {Z:Set ℂ}{N:Option (Fin p)→Filter ℂ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable (H:Sys Z N P h)(L:LowSystem H)
variable (q:Xs→Z)(hq:IsProperMap q)(hCov:IsCoveringMap q)
variable (J₀:Xs→source R)(hJc:Continuous J₀)(hJi:Injective J₀)
variable (v:Z→target R)(hComm:∀x,proj R (J₀ x)=v (q x))
variable {Ar:Type}(b:Ar→Arc P h)(hneq:∀α β,α≠β→¬(b α).Eqv (b β))(hZo:IsOpen Z)
variable (hCompact:∀C:Set Z,IsCompact C→∀i,(Subtype.val '' C)ᶜ∈N i)

include hCompact hCov hJc hJi hComm in
/-- One true source low collar in the same enlarged component,
and one common true target canonical path: count all classes
by the single local physical fiber of that very component. -/
theorem actual_lower_class_lift_count(j:Fin m)(i:ZMod p)(a:Sheet w)(α:Ar)
    (hNear:MapsTo J₀ (O Hs Ls (some j))
      (connectedComponentIn ((proj R)⁻¹'Q.large i) (sheetAt D w M i a)))
    (hLow:∀γ:MarkedPath (Y:=Z) (b α),∃r>0,∀t:J,(t:ℝ)<r→v (γ.path t)∈Q.large i):
    {s:Seg Hs Ls|src Hs Ls s=j∧proj Hs Ls H L q hq b hneq hZo s=some α}.encard≤
        deg D w M (dk D w M i a):=by
  let B₀:Set (Seg Hs Ls):={s|src Hs Ls s=j∧proj Hs Ls H L q hq b hneq hZo s=some α}
  change B₀.encard≤_
  rcases B₀.eq_empty_or_nonempty with hE|hn
  · rw[hE,encard_empty];exact bot_le
  let s:B₀→GenuineSegment Hs Ls:=fun z=>Quotient.out z.val
  have hs(z:B₀):mk Hs Ls (s z)=z.val:=Quotient.out_eq _
  have hS(z:B₀):(s z).src=j:=by
    have he:=z.property.1
    rw[←hs z,mk_src] at he
    exact he
  have hClass(z:B₀):∃γ:MarkedPath (Y:=Z) (b α),PHom (q∘(s z).path) γ.path:=by
    have he:=z.property.2
    rw[←hs z] at he
    change rawProj Hs Ls q b (s z)=some α at he
    exact (rawProj_some_iff Hs Ls H L q b hneq hZo (s z) α).1 he
  choose γ hγ using hClass
  let z₀:B₀:=⟨hn.choose,hn.choose_spec⟩
  let γ₀:=γ z₀
  obtain ⟨r,hr,hR⟩:=hLow γ₀
  obtain ⟨t₀,ht₀,_⟩:=choose_low_time hr one_pos
  let V:=connectedComponentIn ((proj R)⁻¹'Q.large i) (sheetAt D w M i a)
  have hLift(z:B₀):∃F:unitInterval×J→Xs,IsProperMap F∧
      (∀t,F (0,t)=(s z).path t)∧∀t,q (F (1,t))=γ₀.path t:=by
    obtain ⟨W,hW,hW0,hW1⟩:=phom_trans (hγ z) (actual_same_arc_phom H (γ z) γ₀ hCompact)
    obtain ⟨F,hF,hF0,hFE⟩:=proper_cover_homotopy_lift hCov (s z).proper.continuous hW hW0
    exact ⟨F,hF,hF0,fun t=>(hFE 1 t).trans (hW1 t)⟩
  choose F hF hF0 hF1 using hLift
  let ψ(z:B₀):J→Xs:=fun t=>F z (1,t)
  have hψc(z:B₀):Continuous (ψ z):=(hF z).continuous.comp (continuous_const.prodMk continuous_id)
  have hψH(z:B₀):PHom (s z).path (ψ z):=⟨F z,hF z,hF0 z,fun _=>rfl⟩
  have hNear'(z:B₀):∃δ>0,∀t:J,(t:ℝ)<δ→J₀ (ψ z t)∈V:=by
    obtain ⟨δ,hδ,hD⟩:=(s z).start (Ls.k (some (s z).src)) (Ls.pos _)
    rw[hS z] at hD
    obtain ⟨δ',hδ',hU⟩:=proper_uniform_low (O Hs Ls) (Oopen Hs Ls) (Odisj Hs Ls)
      (Kcompact Hs Ls) (by rw[PrimitiveActualLowSystem.K,compl_compl]) (hF z) (some j)
      ⟨δ,hδ,fun t ht=>by rw[hF0];exact hD t ht⟩
    exact ⟨δ',hδ',fun t ht=>hNear (hU 1 t ht)⟩
  have hSample(z:B₀):J₀ (ψ z t₀)∈V:=by
    obtain ⟨δ,hδ,hD⟩:=hNear' z
    obtain ⟨t,ht,ht'⟩:=choose_low_time hδ hr
    have hIn:J₀ (ψ z t)∈V:=hD t ht
    have hPath:∀u:J,(u:ℝ)<r→J₀ (ψ z u)∈(proj R)⁻¹'Q.large i:=by
      intro u hu
      change proj R (J₀ (F z (1,u)))∈Q.large i
      rw[hComm,hF1]
      exact hR u hu
    have hC:=low_tail_same_component (hJc.comp (hψc z)) hPath ht' ht₀
    change J₀ (ψ z t)∈connectedComponentIn _ _ at hIn
    change J₀ (ψ z t₀)∈connectedComponentIn _ _
    rw[connectedComponentIn_eq hIn]
    exact hC
  let eval:B₀→↥(V∩(proj R)⁻¹'{v (γ₀.path t₀)}):=fun z=>⟨J₀ (ψ z t₀),hSample z,by
    change proj R (J₀ (F z (1,t₀)))=v (γ₀.path t₀)
    rw[hComm,hF1]⟩
  have hinj:Injective eval:=by
    intro z z' he
    have hAt:ψ z t₀=ψ z' t₀:=hJi (congrArg Subtype.val he)
    have : PreconnectedSpace (Ioo (0:ℝ) 1):=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
    have hEq:=hCov.eq_of_comp_eq (hψc z) (hψc z') (funext fun t=>(hF1 z t).trans (hF1 z' t).symm) t₀ hAt
    have hHom:PHom (s z).path (s z').path:=phom_trans (hψH z) (hEq ▸ phom_symm (hψH z'))
    apply Subtype.ext
    rw[←hs z,←hs z']
    exact Quotient.sound hHom
  exact (ENat.card_le_card_of_injective (f:=eval) hinj).trans (actual_large_disk_fiber_bound Q i a _)

end GeneralMultibrot.ActualALSewnLowerClassCount

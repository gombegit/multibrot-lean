/- Source-only. A whole measured leaf and its literal first-return
coarse compact segment have the same marked center proper class,
provided the first/last retained interval lies in the already
preselected base inverse-buffer bands. The measured reference row
class is obtained from actual markedLeaf and canonical Eqv, not
assumed as a separate proper-class hypothesis. -/
module
public import GeneralMultibrot.ActualPrimitiveTowerFilledLabels
public import GeneralMultibrot.ActualPrimitiveWholeBaseMiddle
public import GeneralMultibrot.ActualPrimitiveCanonicalCoarseFillInput
public import GeneralMultibrot.ActualPrimitiveRegisteredProject
public import GeneralMultibrot.ActualPrimitiveCanonicalHomotopyIff
public import GeneralMultibrot.ActualPrimitiveInnerClassFullPush
public import GeneralMultibrot.PrimitiveCanonicalLeafRealization
public import GeneralMultibrot.ActualPrimitiveDetouredTowerClass
public import GeneralMultibrot.ActualPrimitiveCenterFilledClass
@[expose] public section
noncomputable section
open Set Metric Function Topology
open GeneralMultibrot.PrimitiveKahnSource GeneralMultibrot.RouteArcCount
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveCanonicalProperClass GeneralMultibrot.PrimitiveCanonicalLeafRealization
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveRegisteredProject GeneralMultibrot.ActualPrimitiveOriginalAtlasFamily
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery (clos)
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery (middleAt)
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery (J I₀)
open GeneralMultibrot.ActualPrimitiveDetouredTowerClass
open GeneralMultibrot.ActualPrimitiveCompactKahnClass
open GeneralMultibrot.ActualPrimitiveCenterFilledClass (norm_end_of_proper norm_finish_of_proper)
open GeneralMultibrot.ActualPrimitiveWholeBaseMiddle
open GeneralMultibrot.ActualPrimitiveAdjacentEndInput
open GeneralMultibrot.ActualPrimitiveMarkedTowerProperClass
open GeneralMultibrot.ActualPrimitiveMappedRawBlock (actual_norm_end_of_approach)
open GeneralMultibrot.ActualPrimitiveLiteralProjectField
open GeneralMultibrot.ActualPrimitiveProjectedCompactClass
open GeneralMultibrot.ActualPrimitiveInnerClassFullPush
open GeneralMultibrot.ActualPrimitiveAtlasProjection
open GeneralMultibrot.ActualPrimitiveCanonicalHomotopyIff
open GeneralMultibrot.ActualPrimitivePHomJoinRecovery
namespace GeneralMultibrot.ActualPrimitiveMeasuredBaseCompression
set_option quotPrecheck false
variable {F G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower F K}{Q:PartTower G L}
variable (M:MarkedParts F G K L P Q)(V:Set ℂ)(A:Atlas Q 0 V)
variable {β:Type}(W:β→ℝ)(mark:β→C(I₀,ℂ))
variable (BG:BaseGeometry M V W mark)(hAt:BG.atlas=A)
variable (E:Fin (P.P 0).n→ℂ≃ₜℂ)(hE:∀i,(P.P 0).E i=disk E i)
variable (B:Fin (P.P 0).n→ℝ)(hB:∀i,1<B i)(hD:Pairwise (Disjoint on broad E B))
variable {m:ℕ}{raw:Fin m→Arc A.P A.h}(D:MeasuredCanonicalFamily A.H raw)
variable (j:Fin m){x:ℝ}(hx:x∈Ioo 0 (D.X j))(u:β)
variable (hRef:raw j=by rw[←hAt];exact BG.ref u)
variable (s t:Fin (Q.P 0).n)(hs:(raw j).e=some s)(ht:(raw j).f=some t)
def measuredZPath:J→↥(lev G L 0):=
  fullBaseIncl (Q:=Q) V∘(markedLeaf A.H D j hx).path
def measuredFPath:J→ext E:=inverseMap M 0 E hE∘measuredZPath V A D j hx
include hx hs in
theorem actual_measured_near_left:Near (fun z=>((measuredZPath V A D j hx) z:ℂ)) ((Q.P 0).E s):=by
  intro O hO hSO
  have hN:O∈physicalF V (Q.P 0).E (raw j).e:=by
    rw[hs];exact hO.mem_nhdsSet.2 hSO
  exact ev_low (D.start j x hx O hN)
include hx ht in
theorem actual_measured_near_right:Near (fun z=>((measuredZPath V A D j hx) (revJ z):ℂ)) ((Q.P 0).E t):=by
  intro O hO hSO
  have hN:O∈physicalF V (Q.P 0).E (raw j).f:=by
    rw[ht];exact hO.mem_nhdsSet.2 hSO
  obtain ⟨δ,hδ,hR⟩:=ev_high (D.finish j x hx O hN)
  refine ⟨δ,hδ,fun z hz=>hR (revJ z) ?_⟩
  change 1-δ<1-(z:ℝ);linarith

/-- Work on the literal BG atlas first; no dependent casts are
introduced into the two marked paths of the proper homotopy. -/
theorem actual_measured_reference_class_fixed
    {m':ℕ}{raw':Fin m'→Arc BG.atlas.P BG.atlas.h}(D':MeasuredCanonicalFamily BG.atlas.H raw')
    (j':Fin m'){x':ℝ}(hx':x'∈Ioo 0 (D'.X j'))(u':β)
    (hRef':raw' j'=BG.ref u')
    (s' t':Fin (Q.P 0).n)(hs':(raw' j').e=some s')(ht':(raw' j').f=some t'):
    PHom ((M.H 0).symm∘(fullBaseIncl (Q:=Q) V∘(markedLeaf BG.atlas.H D' j' hx').path))
      (targetCoreHomeo BG.E BG.core_eq∘actualGap BG.E (mark u') (BG.proper u')):=by
  let ML:=markedLeaf BG.atlas.H D' j' hx'
  have hP:=actual_eval_eqv_phom BG.atlas.H ML (BG.refPath u')
    (actual_base_compact_ends Q V) (show (raw' j').Eqv (BG.ref u') from by rw[←hRef'];exact Arc.Eqv.refl _)
  have hFull:=actual_inner_class_full_push BG.atlas.holes BG.atlas.H BG.atlas.Ex (raw' j') ML s' t' hs' ht'
    (BG.refPath u').path hP
  let e:↥((⋃i,(Q.P 0).E i)ᶜ)≃ₜ↥(lev G L 0):=
    Homeomorph.setCongr (congrArg compl (Q.P 0).actual_whole_union.symm)
  have hF':=phom_map_homeo e hFull
  have he1:e∘(innerFullIncl (U:=V) (K:=(Q.P 0).E)∘ML.path)=fullBaseIncl (Q:=Q) V∘ML.path:=by
    funext z
    apply Subtype.ext
    rfl
  have he2:e∘(innerFullIncl (U:=V) (K:=(Q.P 0).E)∘(BG.refPath u').path)=
      fullBaseIncl (Q:=Q) V∘(BG.refPath u').path:=by
    funext z
    apply Subtype.ext
    rfl
  rw[he1,he2] at hF'
  exact phom_trans (phom_map_homeo (M.H 0).symm hF') (BG.baseClass u')

include hx hs ht hAt hRef in
theorem actual_measured_reference_class:
    PHom ((M.H 0).symm∘measuredZPath V A D j hx)
      (targetCoreHomeo BG.E BG.core_eq∘actualGap BG.E (mark u) (BG.proper u)):=by
  subst A
  change raw j=BG.ref u at hRef
  exact actual_measured_reference_class_fixed M V W mark BG D j hx u hRef s t hs ht

variable (l r:ℝ)(hl:0<l)(hlr:l<r)(hr:r<1)
variable (a:C(I₀,ℂ))(ha:Proper (⋃i,disk E i) a)
variable (ha0:a 0∈disk E ((M.e 0).symm s))(ha1:a 1∈disk E ((M.e 0).symm t))
variable (haL:∀z:I₀,(z:ℝ)≤1/3→a z∈broad E B ((M.e 0).symm s))
variable (haR:∀z:I₀,2/3≤(z:ℝ)→a z∈broad E B ((M.e 0).symm t))
variable (hTailL:∀z:J,(z:ℝ)≤l→M.k 0 ((measuredZPath V A D j hx) z)∈broad E B ((M.e 0).symm s))
variable (hTailR:∀z:J,r≤(z:ℝ)→M.k 0 ((measuredZPath V A D j hx) z)∈broad E B ((M.e 0).symm t))
variable (hMid:∀z:I₀,a (clos (middleAt z))=M.k 0 (D.q j ((x:ℂ)+(l+(z:ℝ)*(r-l))*Complex.I)))
include hx hE ha hl hlr hr hs ht hAt hRef hB hD ha0 ha1 haL haR hTailL hTailR hMid in
theorem actual_measured_retained_base_class:
    Hom (⋃i,disk E i) a (mark u):=by
  have hCore:core F K 0=⋃i,disk E i:=(P.P 0).actual_whole_union.trans (iUnion_congr hE)
  have hP:=actual_measured_reference_class M V A W mark BG hAt D j hx u hRef s t hs ht
  have hZ:IsProperMap ((M.H 0).symm∘(measuredZPath V A D j hx)):=
    GeneralMultibrot.ActualPrimitiveCanonicalCoarseFillInput.actual_phom_left_proper hP
  have hc:((targetCoreHomeo E hCore).symm∘
      ((M.H 0).symm∘(measuredZPath V A D j hx)))=(measuredFPath M V A E hE D j hx):=by funext z;apply Subtype.ext;rfl
  have hβ:IsProperMap (measuredFPath M V A E hE D j hx):=by rw[←hc];exact (targetCoreHomeo E hCore).symm.isProperMap.comp hZ
  have hL:=actual_measured_near_left V A D j hx s hs
  have hR:=actual_measured_near_right V A D j hx t ht
  have hLo:Near (fun z=>((measuredFPath M V A E hE D j hx) z:ℂ)) (disk E ((M.e 0).symm s)):=
    GeneralMultibrot.ActualPrimitiveTowerFilledLabels.actual_inverse_mark_near M 0 E hE (measuredZPath V A D j hx) s hL
  have hHi:Near (fun z=>((measuredFPath M V A E hE D j hx) (revJ z):ℂ)) (disk E ((M.e 0).symm t)):=
    GeneralMultibrot.ActualPrimitiveTowerFilledLabels.actual_inverse_mark_near M 0 E hE ((measuredZPath V A D j hx)∘revJ) t hR
  have hLnorm:=actual_norm_end_of_approach E ((M.e 0).symm s) (measuredFPath M V A E hE D j hx) hLo
  have hRnorm:=actual_norm_end_of_approach E ((M.e 0).symm t) ((measuredFPath M V A E hE D j hx)∘revJ) hHi
  have hβL(z:J)(hz:(z:ℝ)≤l):((measuredFPath M V A E hE D j hx) z:ℂ)∈broad E B ((M.e 0).symm s):=by
    change (inverseMap M 0 E hE (measuredZPath V A D j hx z):ℂ)∈_
    rw[inverseMap_value];exact hTailL z hz
  have hβR(z:J)(hz:r≤(z:ℝ)):((measuredFPath M V A E hE D j hx) z:ℂ)∈broad E B ((M.e 0).symm t):=by
    change (inverseMap M 0 E hE (measuredZPath V A D j hx z):ℂ)∈_
    rw[inverseMap_value];exact hTailR z hz
  have hβMid(z:I₀):a (clos (middleAt z))=((measuredFPath M V A E hE D j hx) ⟨l+(z:ℝ)*(r-l),by
      constructor
      · linarith[mul_nonneg z.property.1 (sub_pos.2 hlr).le]
      · linarith[mul_le_mul_of_nonneg_right z.property.2 (sub_pos.2 hlr).le]⟩:ℂ):=by
    rw[measuredFPath,Function.comp_apply,inverseMap_value,measuredZPath,Function.comp_apply]
    change a (clos (middleAt z)) = M.k 0 (D.q j ((x:ℂ) + ((l + (z:ℝ) * (r-l) : ℝ) : ℂ) * Complex.I))
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub]
    exact hMid z
  have hCoarse:=actual_whole_base_compact_class l r hl hlr hr E B hB hD
    ((M.e 0).symm s) ((M.e 0).symm t) (measuredFPath M V A E hE D j hx) hβ a ha ha0 ha1 haL haR hβL hβR hLnorm hRnorm hβMid
  have hEq:(⋃i,disk BG.E i)=⋃i,disk E i:=BG.core_eq.symm.trans hCore
  have hMark:Proper (⋃i,disk E i) (mark u):=hEq ▸ BG.proper u
  have hRef' := phom_map_homeo (targetCoreHomeo E hCore).symm hP
  have hSame:(targetCoreHomeo E hCore).symm∘
      (targetCoreHomeo BG.E BG.core_eq∘actualGap BG.E (mark u) (BG.proper u))=
      actualGap E (mark u) hMark:=by funext z;apply Subtype.ext;rfl
  rw[hc,hSame] at hRef'
  exact (actual_compact_kahn_open_equivalence E B hB hD a (mark u)
    ((M.e 0).symm s) ((M.e 0).symm t)
    (norm_end_of_proper E _ a ha ha0) (norm_finish_of_proper E _ a ha ha1) ha hMark).2
    (phom_trans (phom_symm hCoarse) hRef')
end GeneralMultibrot.ActualPrimitiveMeasuredBaseCompression

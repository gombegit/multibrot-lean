/-
Numerical annuli for actual polynomial iterates: conformal
tail invariance and exact nested critical-return covering.
-/
module
public import GeneralMultibrot.ActualJordanRingHeight
public import GeneralMultibrot.ActualKLConformalTail
public import GeneralMultibrot.ActualKLKingBuffers
public import GeneralMultibrot.TauCeti.Topology.Covering.Homeomorph

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualCentralCascade
open GeneralMultibrot.ActualKLConformalTail GeneralMultibrot.ActualKLKingBuffers
open GeneralMultibrot.ActualMarkedPreimageIsolation GeneralMultibrot.ActualKLBaseLandingExtension
open GeneralMultibrot.ActualGenericPuzzleJordan GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualPairedPrimitiveNest GeneralMultibrot.ActualPrimitiveNestCutAvoidance
namespace GeneralMultibrot.ActualJordanRingPolynomial
set_option maxHeartbeats 6000000

theorem actual_iterate_restrict_local_homeomorph {d t:ℕ} {c:ℂ}
    {U V:Set ℂ} (hU:IsOpen U) (hV:IsOpen V)
    (hm:MapsTo (criticalIter d c)^[t] U V)
    (hDer:∀z∈U,deriv ((criticalIter d c)^[t]) z≠0):
    IsLocalHomeomorph hm.restrict:=by
  let F:=(criticalIter d c)^[t]
  let f:U→V:=hm.restrict
  have hFC:Continuous F:=return_continuous d c t
  have hfc:Continuous f:=Continuous.subtype_mk (hFC.comp continuous_subtype_val) _
  refine IsLocalHomeomorph.of_comp (g:=((↑):V→ℂ)) ?_ hV.isOpenEmbedding_subtypeVal.isLocalHomeomorph hfc
  rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
  refine IsLocalHomeomorphOn.comp (g:=F) (t:=U) (f:=((↑):U→ℂ)) ?_
    (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
    (fun z _=>z.2)
  refine IsLocalHomeomorphOn.mk _ _ (fun z hz=>?_)
  have hs:=((iterate_holo d c t).analyticAt z).hasStrictDerivAt.hasStrictFDerivAt_equiv (hDer z hz)
  exact ⟨hs.toOpenPartialHomeomorph _,hs.mem_toOpenPartialHomeomorph_source,fun _ _=>rfl⟩

theorem actual_conformal_iterate_ring_height {d t:ℕ} {c:ℂ} {U V U' V':Set ℂ}
    (hU:TauCeti.IsJordanDomain U) (hV:TauCeti.IsJordanDomain V) (hNest:closure V⊆U)
    (hU':TauCeti.IsJordanDomain U') (hV':TauCeti.IsJordanDomain V') (hNest':closure V'⊆U')
    (hBij:BijOn (criticalIter d c)^[t] (U\closure V) (U'\closure V'))
    (hMapK:MapsTo (criticalIter d c)^[t] (closure V) (closure V'))
    (hDer:∀z∈U\closure V,deriv ((criticalIter d c)^[t]) z≠0):
    jordanRingHeight hU hV hNest=jordanRingHeight hU' hV' hNest':=by
  let F:=(criticalIter d c)^[t]
  let X:=U\closure V
  let Y:=U'\closure V'
  let f:X→Y:=hBij.mapsTo.restrict
  have hX:IsOpen X:=hU.isOpen.sdiff isClosed_closure
  have hY:IsOpen Y:=hU'.isOpen.sdiff isClosed_closure
  have hLoc:IsLocalHomeomorph f:=actual_iterate_restrict_local_homeomorph hX hY hBij.mapsTo hDer
  have hCont:Continuous f:=Continuous.subtype_mk ((return_continuous d c t).comp continuous_subtype_val) _
  have hb:Function.Bijective f:=by
    constructor
    · intro a b hab
      exact Subtype.ext (hBij.injOn a.2 b.2 (congrArg Subtype.val hab))
    · intro y
      obtain ⟨x,hx,he⟩:=hBij.surjOn y.2
      exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  have hh:IsHomeomorph f:=⟨hCont,hLoc.isOpenMap,hb⟩
  have hCard(w:ℂ)(hw:w∈Y):{z:ℂ|z∈X∧F z=w}.ncard=1:=by
    obtain ⟨x,hx,he⟩:=hBij.surjOn hw
    rw [show {z:ℂ|z∈X∧F z=w}={x} by
      ext z
      constructor
      · intro hz
        exact mem_singleton_iff.2 (hBij.injOn hz.1 hx (hz.2.trans he.symm))
      · intro hz
        rw [mem_singleton_iff.1 hz]
        exact ⟨hx,he⟩,ncard_singleton]
  simpa only [Nat.cast_one,one_mul] using
    actual_jordan_ring_height_degree hU hV hNest hU' hV' hNest'
      (return_continuous d c t) (iterate_holo d c t).differentiableOn hDer
      hBij.mapsTo hh.isCoveringMap hMapK hCard

/-- Exact d-fold annular height multiplication for genuine nested
same-iterate critical-return pieces, with the actual full preimage
property and physical regular fiber count derived separately. -/
theorem actual_nested_little_ring_height_degree {d t:ℕ} (hd:2≤d) {c:ℂ}
    (L L':LittleReturn d c t)
    (hU:TauCeti.IsJordanDomain L.U) (hU':TauCeti.IsJordanDomain L'.U)
    (hV:TauCeti.IsJordanDomain L.V) (hV':TauCeti.IsJordanDomain L'.V)
    (hNestU:closure L'.U⊆L.U) (hNestV:closure L'.V⊆L.V)
    (h0:(0:ℂ)∈L'.U)
    (hPre:L'.U=L.U∩((criticalIter d c)^[t]) ⁻¹' L'.V)
    (hCard:∀w∈L.V,w≠criticalOrbit d c t→Nat.card {z:ℂ//z∈L.U∧(criticalIter d c)^[t] z=w}=d):
    (d:ℝ)*jordanRingHeight hU hU' hNestU=jordanRingHeight hV hV' hNestV:=by
  let F:=(criticalIter d c)^[t]
  let X:=L.U\closure L'.U
  let Y:=L.V\closure L'.V
  have hCont:=return_continuous d c t
  have hClosure:closure L'.U=L.U∩F ⁻¹' closure L'.V:=by
    apply subset_antisymm
    · refine subset_inter hNestU ?_
      apply closure_minimal
      · intro z hz
        exact subset_closure (L'.maps hz)
      · exact isClosed_closure.preimage hCont
    · intro z hz
      apply _root_.mem_closure_iff.2
      intro O hOo hzO
      have hzFO:F z∈F '' (O∩L.U):=mem_image_of_mem _ ⟨hzO,hz.1⟩
      obtain ⟨w,hwO,hwV⟩:=_root_.mem_closure_iff.1 hz.2 _ (iterate_isOpenMap hd c t _ (hOo.inter L.Uopen)) hzFO
      obtain ⟨x,hx,rfl⟩:=hwO
      exact ⟨x,hx.1,hPre.symm ▸ ⟨hx.2,hwV⟩⟩
  have hMapK:MapsTo F (closure L'.U) (closure L'.V):=fun z hz=>(hClosure ▸ hz).2
  have hMap:MapsTo F X Y:=by
    intro z hz
    refine ⟨L.maps hz.1,?_⟩
    intro he
    exact hz.2 (hClosure.symm ▸ ⟨hz.1,he⟩)
  let f:X→Y:=hMap.restrict
  have hDer:∀z∈X,deriv F z≠0:=fun z hz=>L.noncritical z hz.1 (fun h=>hz.2 (h.symm ▸ subset_closure h0))
  have hX:IsOpen X:=L.Uopen.sdiff isClosed_closure
  have hY:IsOpen Y:=L.Vopen.sdiff isClosed_closure
  have hLoc:IsLocalHomeomorph f:=actual_iterate_restrict_local_homeomorph hX hY hMap hDer
  have hProper:IsProperMap f:=by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨Continuous.subtype_mk (hCont.comp continuous_subtype_val) _,?_⟩
    intro K hK
    let K':Set ℂ:=((↑):Y→ℂ) '' K
    have hK':IsCompact K':=hK.image continuous_subtype_val
    have hKV:K'⊆L.V:=by rintro _ ⟨x,hx,rfl⟩;exact x.2.1
    have hp:=return_preimage_compact L hK' hKV
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    have he:((↑):X→ℂ) '' (f ⁻¹' K)=L.U∩F ⁻¹' K':=by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x.2.1,f x,hx,rfl⟩
      · rintro ⟨hz,y,hy,he⟩
        have hz':z∈X:=⟨hz,fun hzK=>y.2.2 (he ▸ hMapK hzK)⟩
        refine ⟨⟨z,hz'⟩,?_,rfl⟩
        change f ⟨z,hz'⟩∈K
        rw [show f ⟨z,hz'⟩=y from Subtype.ext he.symm]
        exact hy
    rwa [he]
  have hFinite:∀y∈(univ:Set Y),(f ⁻¹' {y}).Finite:=by
    intro y hy
    have hcomp:=hProper.isCompact_preimage (isCompact_singleton (x:=y))
    refine hcomp.finite (IsDiscrete.of_openPartialHomeomorph f subset_rfl (fun e he=>?_))
    obtain ⟨phi,hphi,h⟩:=hLoc e
    exact ⟨phi,hphi,h.symm⟩
  have hCover:IsCoveringMap f:=by
    rw [isCoveringMap_iff_isCoveringMapOn_univ]
    exact hProper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn hFinite
      ((isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 hLoc).mono (subset_univ _))
  have hCard'(w:ℂ)(hw:w∈Y):{z:ℂ|z∈X∧F z=w}.ncard=d:=by
    have hne:w≠criticalOrbit d c t:=fun he=>hw.2 (he ▸ subset_closure (L'.maps h0))
    rw [show {z:ℂ|z∈X∧F z=w}={z:ℂ|z∈L.U∧F z=w} by
      ext z;constructor
      · intro hz;exact ⟨hz.1.1,hz.2⟩
      · intro hz
        exact ⟨⟨hz.1,fun hzK=>hw.2 (hz.2 ▸ hMapK hzK)⟩,hz.2⟩]
    exact hCard w hw.1 hne
  exact actual_jordan_ring_height_degree hU hU' hNestU hV hV' hNestV hCont
    (iterate_holo d c t).differentiableOn hDer hMap hCover hMapK hCard'

end GeneralMultibrot.ActualJordanRingPolynomial

/- Retain the actual full inverse component identity from the
existing physical collar proof; the earlier theorem erased this
definitional fact on packaging InverseCollar. Unverified recovery. -/
module
public import GeneralMultibrot.ActualDLInverseCollars
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.ActualCompactInverseIslandClopen GeneralMultibrot.ActualFineIslandLocalDegree
open GeneralMultibrot.ActualFineIslandComponentChain GeneralMultibrot.PrimitiveActualMarkedTower
open GeneralMultibrot.ActualPreimageFullness GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualFilledFineCover GeneralMultibrot.ActualStripFilledProper
open GeneralMultibrot.CutTopology GeneralMultibrot.LittleCycleFullness
namespace GeneralMultibrot.ActualDLInverseCollars
set_option maxHeartbeats 2200000

theorem actual_inverse_collar_exists_retained_component {d t:ℕ}(hd:2≤d)(c:ℂ)
    {L:Set ℂ}(hL:IsCompact L)(hLc:IsPreconnected L)(hLf:IsPreconnected Lᶜ)(hLn:L.Nontrivial)
    {x:ℂ}(hx:(criticalIter d c)^[t] x∈L)
    {X₀ Y₀:Set ℂ}(hX₀:IsOpen X₀)(hY₀:IsOpen Y₀)
    (hKX:connectedComponentIn (((criticalIter d c)^[t])⁻¹'L) x⊆X₀)(hLY:L⊆Y₀):
    ∃A:InverseCollar d t c (connectedComponentIn (((criticalIter d c)^[t])⁻¹'L) x) L X₀ Y₀,
      A.U=connectedComponentIn (((criticalIter d c)^[t])⁻¹'A.V) x:=by
  let F:=(criticalIter d c)^[t]
  let K:=connectedComponentIn (F⁻¹'L) x
  let B:=(F⁻¹'L)\K
  obtain ⟨hK,hKc,hKf⟩:=actual_inverse_component_compact_full hd c hL hLf hx
  have hB:IsCompact B:=actual_inverse_other_components_compact hd c hL hLc hx
  have hKB:Disjoint K B:=disjoint_sdiff_right
  obtain ⟨O,O',hOo,hO'o,hKO,hBO',hOO'⟩:=normal_separation hK.isClosed hB.isClosed hKB
  let W:=O∩X₀
  have hWo:IsOpen W:=hOo.inter hX₀
  have hKW:K⊆W:=fun z hz=>⟨hKO hz,hKX hz⟩
  have hWO':Disjoint W O':=hOO'.mono inter_subset_left subset_rfl
  have hFull:F⁻¹'L⊆W∪O':=by
    intro z hz
    by_cases h:z∈K
    · exact Or.inl (hKW h)
    · exact Or.inr (hBO' ⟨hz,h⟩)
  have hF:Continuous F:=return_continuous d c t
  have hFo:IsOpenMap F:=iterate_isOpenMap hd c t
  have hFprop:IsProperMap F:=Marked.iterate_proper (c:=c) hd t
  let D:=(F ''(W∪O')ᶜ)ᶜ
  have hDo:IsOpen D:=(hFprop.isClosedMap _ (hWo.union hO'o).isClosed_compl).isOpen_compl
  have hLD:L⊆D:=by
    intro z hz
    rintro ⟨w,hw,rfl⟩
    exact hw (hFull hz)
  let E:=criticalValueSet d c t\L
  have hE:E.Finite:=((finite_Icc (1:ℕ) t).image (criticalOrbit d c)).subset diff_subset
  have hCo:IsOpen (D∩Eᶜ∩Y₀):=(hDo.inter hE.isClosed.isOpen_compl).inter hY₀
  have hLC:L⊆D∩Eᶜ∩Y₀:=fun z hz=>⟨⟨hLD hz,fun he=>he.2 hz⟩,hLY hz⟩
  obtain ⟨V,hVo,hVc,hVb,hVf,hLV,hVC⟩:=actual_connected_full_neighborhood hL hLc hLf hLn hCo hLC
  let U:=connectedComponentIn (F⁻¹'V) x
  have hxK:x∈K:=mem_connectedComponentIn hx
  have hKU:K⊆U:=hKc.isPreconnected.subset_connectedComponentIn hxK ((connectedComponentIn_subset _ _).trans (preimage_mono hLV))
  have hUo:IsOpen U:=(hVo.preimage hF).connectedComponentIn
  have hUb:IsBounded U:=(iterate_preimage_bounded hd c t hVb).subset (connectedComponentIn_subset _ _)
  have hUf:IsPreconnected Uᶜ:=actual_return_source_full hd hVo hVb hVf
  have hUs:IsSimplyConnected U:=TauCeti.isSimplyConnected_of_filledHull_subset hUo
    ⟨⟨x,hKU hxK⟩,isPreconnected_connectedComponentIn⟩
    (TauCeti.filledHull_eq_self hUf (unbounded_compl_of_bounded hUb)).le
  have hVs:IsSimplyConnected V:=TauCeti.isSimplyConnected_of_filledHull_subset hVo
    ⟨hLn.nonempty.mono hLV,hVc⟩ (TauCeti.filledHull_eq_self hVf (unbounded_compl_of_bounded hVb)).le
  have hUO:U⊆W∪O':=by
    intro z hz
    have hzD: F z∈D:=(hVC (show F z∈V from (show z∈F⁻¹'V from connectedComponentIn_subset _ _ hz))).1.1
    by_contra h
    exact hzD (mem_image_of_mem _ h)
  have hUW:U⊆W:=isPreconnected_connectedComponentIn.subset_left_of_subset_union hWo hO'o hWO' hUO ⟨x,hKU hxK,hKW hxK⟩
  have hExact:K=U∩F⁻¹'L:=by
    refine subset_antisymm (fun z hz=>⟨hKU hz,connectedComponentIn_subset _ _ hz⟩) ?_
    intro z hz
    by_contra h
    exact disjoint_left.1 hWO' (hUW hz.1) (hBO' ⟨hz.2,h⟩)
  have hMap:MapsTo F U V:=fun z hz=>(show z∈F⁻¹'V from connectedComponentIn_subset _ _ hz)
  have hProper:IsProperMap hMap.restrict:=actual_proper_filled_subtype hF.continuousOn hMap
    (fun T hT hTV=>actual_inverse_component_proper_compact hd c hVo hT hTV)
  have hReg:V\L⊆(criticalValueSet d c t)ᶜ:=fun z hz hw=>(hVC hz.1).1.2 ⟨hw,hz.2⟩
  exact ⟨⟨U,V,hUo,hVo,hUb,hVb,hUs,hVs,hUW.trans inter_subset_right,hVC.trans inter_subset_right,hKU,hLV,hExact,hMap,hProper,hReg⟩,rfl⟩


end GeneralMultibrot.ActualDLInverseCollars

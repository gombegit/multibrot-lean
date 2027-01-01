/-
Actual small full annular collars around any genuine compact
inverse component. The target collar avoids every off-target
critical value, and the selected source component contains
exactly the marked compact island over the target continuum.
The source and target collars may be chosen inside arbitrary
prescribed open neighborhoods.
-/
module
public import GeneralMultibrot.ActualCompactInverseIslandClopen
public import GeneralMultibrot.ActualFineIslandLocalDegree
public import GeneralMultibrot.ActualFineIslandComponentChain
public import GeneralMultibrot.PrimitiveActualMarkedTower
public import GeneralMultibrot.ActualFilledFineCover
public import GeneralMultibrot.ActualStripFilledProper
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
set_option maxHeartbeats 2000000

/-- The actual remaining compact inverse points, outside the
chosen true connected component, form a closed compact set. -/
theorem actual_inverse_other_components_compact {d t:ℕ}(hd:2≤d)(c:ℂ)
    {L:Set ℂ}(hL:IsCompact L)(hLc:IsPreconnected L){x:ℂ}
    (hx:(criticalIter d c)^[t] x∈L):
    let F:=(criticalIter d c)^[t]
    let K:=connectedComponentIn (F⁻¹'L) x
    IsCompact ((F⁻¹'L)\K):=by
  let F:=(criticalIter d c)^[t]
  let K:=connectedComponentIn (F⁻¹'L) x
  let B:=(F⁻¹'L)\K
  have hX:IsCompact (F⁻¹'L):=Metric.isCompact_of_isClosed_isBounded
    (hL.isClosed.preimage (return_continuous d c t)) (iterate_preimage_bounded hd c t hL.isBounded)
  have hClosed:IsClosed B:=by
    refine isClosed_of_closure_subset ?_
    intro z hz
    have hzL:z∈F⁻¹'L:=closure_minimal (show B⊆F⁻¹'L from diff_subset) hX.isClosed hz
    refine ⟨hzL,?_⟩
    intro hzK
    have hzComp:K=connectedComponentIn (F⁻¹'L) z:=connectedComponentIn_eq hzK
    have hLoc:=actual_compact_inverse_component_locally_isolated hd c t hL hLc hzL
    obtain ⟨w,hw1,hw2⟩:=mem_closure_iff_nhds.1 hz _ hLoc
    exact hw2.2 (hzComp.symm ▸ hw1 hw2.1)
  exact hX.of_isClosed_subset hClosed diff_subset

/-- Every compact subset of the target open domain has compact
inverse in a genuine open connected preimage component. -/
theorem actual_inverse_component_proper_compact {d t:ℕ}(hd:2≤d)(c:ℂ)
    {V:Set ℂ}(hV:IsOpen V){x:ℂ}{B:Set ℂ}(hB:IsCompact B)(hBV:B⊆V):
    IsCompact (connectedComponentIn (((criticalIter d c)^[t])⁻¹'V) x∩((criticalIter d c)^[t])⁻¹'B):=by
  let F:=(criticalIter d c)^[t]
  let U:=connectedComponentIn (F⁻¹'V) x
  let C:=U∩F⁻¹'B
  have hF:=return_continuous d c t
  have hPre:IsCompact (F⁻¹'B):=Metric.isCompact_of_isClosed_isBounded
    (hB.isClosed.preimage hF) (iterate_preimage_bounded hd c t hB.isBounded)
  have hUcl:closure U⊆U∪(F⁻¹'V)ᶜ:=by simpa only[compl_compl] using CutTopology.closure_comp (hV.preimage hF).isClosed_compl x
  have hC:IsClosed C:=isClosed_of_closure_subset (fun z hz=>by
    have h1:z∈closure U:=closure_mono inter_subset_left hz
    have h2:z∈F⁻¹'B:=closure_minimal (show C⊆F⁻¹'B from inter_subset_right) hPre.isClosed hz
    exact ⟨(hUcl h1).resolve_right (fun h=>h (hBV h2)),h2⟩)
  exact hPre.of_isClosed_subset hC inter_subset_right

structure InverseCollar (d t:ℕ)(c:ℂ)(K L X₀ Y₀:Set ℂ) where
  U:Set ℂ
  V:Set ℂ
  openU:IsOpen U
  openV:IsOpen V
  boundedU:IsBounded U
  boundedV:IsBounded V
  simplyU:IsSimplyConnected U
  simplyV:IsSimplyConnected V
  subU:U⊆X₀
  subV:V⊆Y₀
  containsK:K⊆U
  containsL:L⊆V
  exactK:K=U∩((criticalIter d c)^[t])⁻¹'L
  maps:MapsTo ((criticalIter d c)^[t]) U V
  proper:IsProperMap maps.restrict
  regularV:V\L⊆(criticalValueSet d c t)ᶜ

/-- Actual small inverse collars with no extra compact component
or off-mark critical value hidden in them. -/
theorem actual_inverse_collar_exists {d t:ℕ}(hd:2≤d)(c:ℂ)
    {L:Set ℂ}(hL:IsCompact L)(hLc:IsPreconnected L)(hLf:IsPreconnected Lᶜ)(hLn:L.Nontrivial)
    {x:ℂ}(hx:(criticalIter d c)^[t] x∈L)
    {X₀ Y₀:Set ℂ}(hX₀:IsOpen X₀)(hY₀:IsOpen Y₀)
    (hKX:connectedComponentIn (((criticalIter d c)^[t])⁻¹'L) x⊆X₀)(hLY:L⊆Y₀):
    Nonempty (InverseCollar d t c (connectedComponentIn (((criticalIter d c)^[t])⁻¹'L) x) L X₀ Y₀):=by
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
  exact ⟨⟨U,V,hUo,hVo,hUb,hVb,hUs,hVs,hUW.trans inter_subset_right,hVC.trans inter_subset_right,hKU,hLV,hExact,hMap,hProper,hReg⟩⟩

/-- The full punctured complement of the genuine selected hole is
a proper regular covering of the entire target annulus. -/
theorem InverseCollar.actual_complement_cover {d t:ℕ}(hd:2≤d){c:ℂ}{K L X₀ Y₀:Set ℂ}
    (A:InverseCollar d t c K L X₀ Y₀)(hL:IsCompact L):
    ∃M:MapsTo ((criticalIter d c)^[t]) (A.U\K) (A.V\L),
      IsProperMap M.restrict∧IsCoveringMap M.restrict:=by
  let F:=(criticalIter d c)^[t]
  have hEq:A.U\K=A.U∩F⁻¹'(A.V\L):=by
    ext z;constructor
    · intro hz;exact ⟨hz.1,A.maps hz.1,fun h=>hz.2 (A.exactK.symm ▸ (show z∈A.U∩F⁻¹'L from ⟨hz.1,h⟩))⟩
    · intro hz;exact ⟨hz.1,fun h=>hz.2.2 (show z∈A.U∩F⁻¹'L from A.exactK ▸ h).2⟩
  have hCover:=actual_filled_fine_cover (t:=t) hd c (Q:=id) (Q':=id) A.openU A.openV hL.isClosed
    differentiableOn_id differentiableOn_id (iterate_holo d c t).differentiableOn A.maps A.proper
    (fun _ _=>by simp) (fun _ _=>rfl) (fun w hw=>A.regularV hw)
  rw[hEq]
  exact ⟨fun _ hz=>hz.2,hCover.2.2.1,hCover.2.2.2.1⟩

end GeneralMultibrot.ActualDLInverseCollars

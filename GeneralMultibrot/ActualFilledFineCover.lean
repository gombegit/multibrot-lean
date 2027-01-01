/-
Private general-degree Multibrot AL §7(S3). The genuinely filled
holomorphic return remains a covering after deleting its physical fine
obstacles; its exact degree is the actual peripheral strip degree, not
a bound on the global polynomial iterate. The physical projections
may be noninjective away from their inner collars.
-/
module
public import GeneralMultibrot.ActualMarkedFilledReturn
public import GeneralMultibrot.LittleCycleDynamics
public import GeneralMultibrot.ActualMonodromyQA

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.PolynomialCovering
noncomputable section
namespace GeneralMultibrot.ActualFilledFineCover
set_option maxHeartbeats 2000000

/-- Actual local inverse on a regular analytic restriction. -/
theorem local_homeo_of_nonzero_deriv {U V:Set ℂ}{G:ℂ→ℂ}
    (hU:IsOpen U)(hV:IsOpen V)(hG:DifferentiableOn ℂ G U)
    (hm:MapsTo G U V)(hDer:∀z∈U,deriv G z≠0):
    IsLocalHomeomorph hm.restrict:=by
  let g:U→V:=hm.restrict
  have hc:Continuous g:=(continuousOn_iff_continuous_domRestrict.1 hG.continuousOn).subtype_mk _
  refine IsLocalHomeomorph.of_comp (g:=((↑):V→ℂ)) ?_ hV.isOpenEmbedding_subtypeVal.isLocalHomeomorph hc
  rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
  refine IsLocalHomeomorphOn.comp (g:=G) (t:=U) (f:=((↑):U→ℂ)) ?_
    (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
    (fun z _=>z.2)
  refine IsLocalHomeomorphOn.mk _ _ (fun z hz=>?_)
  have hs:=(hG.analyticAt (hU.mem_nhds hz)).hasStrictDerivAt.hasStrictFDerivAt_equiv (hDer z hz)
  exact ⟨hs.toOpenPartialHomeomorph _,hs.mem_toOpenPartialHomeomorph_source,fun _ _=>rfl⟩

/-- Regularity outside the genuinely pulled physical critical values,
by the analytic chain relation between two actual filled charts. -/
theorem noncritical_filled_return_of_physical_avoidance {d t:ℕ}(hd:2≤d)(c:ℂ)
    {D D':Set ℂ}{Q Q' G:ℂ→ℂ}(hD:IsOpen D)(hD':IsOpen D')
    (hQ:DifferentiableOn ℂ Q D)(hQ':DifferentiableOn ℂ Q' D')
    (hG:DifferentiableOn ℂ G D)(hGM:MapsTo G D D')
    (hQn:∀z∈D,deriv Q z≠0)
    (hRel:∀z∈D,Q' (G z)=((criticalIter d c)^[t]) (Q z))
    {z:ℂ}(hz:z∈D)(havoid:Q' (G z)∉criticalValueSet d c t):deriv G z≠0:=by
  let F:=((criticalIter d c)^[t])
  have h₁:HasDerivAt (Q'∘G) (deriv Q' (G z)*deriv G z) z:=
    ((hQ'.differentiableAt (hD'.mem_nhds (hGM hz))).hasDerivAt).comp z
      ((hG.differentiableAt (hD.mem_nhds hz)).hasDerivAt)
  have h₂:HasDerivAt (F∘Q) (deriv F (Q z)*deriv Q z) z:=
    ((iterate_holo d c t (Q z)).hasDerivAt).comp z
      ((hQ.differentiableAt (hD.mem_nhds hz)).hasDerivAt)
  have he:Q'∘G=ᶠ[𝓝 z]F∘Q:=by
    filter_upwards [hD.mem_nhds hz] with w hw
    exact hRel w hw
  have hEq:=h₁.deriv.symm.trans ((h₂.congr_of_eventuallyEq he).deriv)
  intro hZero
  rw [hZero,mul_zero] at hEq
  have hF:deriv F (Q z)≠0:=iterate_deriv_ne_zero hd c t (by rw [←hRel z hz];exact havoid)
  exact (mul_ne_zero hF (hQn z hz)) hEq.symm

/-- Exact physical fine-obstacle covering, finite fibers. The full return
is proper; the target deleted set contains every critical value via its
physical projection. No global injectivity of Q or Q' is used. -/
theorem actual_filled_fine_cover {d t:ℕ}(hd:2≤d)(c:ℂ)
    {D D' Z:Set ℂ}{Q Q' G:ℂ→ℂ}(hD:IsOpen D)(hD':IsOpen D')
    (hZ:IsClosed Z)(hQ:DifferentiableOn ℂ Q D)(hQ':DifferentiableOn ℂ Q' D')
    (hG:DifferentiableOn ℂ G D)(hGM:MapsTo G D D')(hProp:IsProperMap hGM.restrict)
    (hQn:∀z∈D,deriv Q z≠0)
    (hRel:∀z∈D,Q' (G z)=((criticalIter d c)^[t]) (Q z))
    (hCV:∀w∈D'\Z,Q' w∉criticalValueSet d c t):
    let X:=D∩G ⁻¹'(D'\Z)
    let Y:=D'\Z
    let hm:MapsTo G X Y:=fun _ hz=>hz.2
    IsOpen X∧IsOpen Y∧IsProperMap hm.restrict∧IsCoveringMap hm.restrict∧
      ∀w∈Y,{z:ℂ|z∈D∧G z=w}.Finite:=by
  let Y:=D'\Z
  let X:=D∩G ⁻¹'Y
  let hm:MapsTo G X Y:=fun _ hz=>hz.2
  let g:X→Y:=hm.restrict
  have hY:IsOpen Y:=hD'.sdiff hZ
  have hX:IsOpen X:=hG.continuousOn.isOpen_inter_preimage hD hY
  have hDer:∀z∈X,deriv G z≠0:=fun z hz=>noncritical_filled_return_of_physical_avoidance hd c hD hD' hQ hQ' hG hGM hQn hRel hz.1 (hCV _ hz.2)
  have hLoc:IsLocalHomeomorph g:=local_homeo_of_nonzero_deriv hX hY (hG.mono (inter_subset_left)) hm hDer
  have hProper:IsProperMap g:=by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨(continuousOn_iff_continuous_domRestrict.1 (hG.mono (inter_subset_left)).continuousOn).subtype_mk _,?_⟩
    intro L hL
    let K:Set D':=(fun y:Y=>(⟨y.1,y.2.1⟩:D')) '' L
    have hK:IsCompact K:=hL.image (continuous_subtype_val.subtype_mk _)
    have hPre:=hProp.isCompact_preimage hK
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    have he:((↑):X→ℂ) '' (g ⁻¹' L)=((↑):D→ℂ) '' (hGM.restrict ⁻¹' K):=by
      ext z;constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨⟨x.1,x.2.1⟩,⟨g x,hx,rfl⟩,rfl⟩
      · rintro ⟨x,⟨y,hy,he⟩,rfl⟩
        have he':y.1=G x.1:=congrArg Subtype.val he
        let hx:X:=⟨x.1,x.2,(show G x.1∈Y by rw [←he'];exact y.2)⟩
        exact ⟨hx,show g hx∈L from (show y=g hx from Subtype.ext (by change y.1=G x.1;exact he')) ▸ hy,rfl⟩
    rw [he]
    exact hPre.image continuous_subtype_val
  have hFin:∀y∈(univ:Set Y),(g ⁻¹' {y}).Finite:=by
    intro y hy
    have hComp:=hProper.isCompact_preimage (isCompact_singleton (x:=y))
    refine hComp.finite (IsDiscrete.of_openPartialHomeomorph g subset_rfl (fun x hx=>?_))
    obtain ⟨φ,hφ,h⟩:=hLoc x
    exact ⟨φ,hφ,h.symm⟩
  have hCov:IsCoveringMap g:=by
    rw [isCoveringMap_iff_isCoveringMapOn_univ]
    exact hProper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn hFin
      ((isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 hLoc).mono (subset_univ _))
  refine ⟨hX,hY,hProper,hCov,?_⟩
  intro w hw
  have he:{z:ℂ|z∈D∧G z=w}=((↑):X→ℂ) '' (g ⁻¹' {⟨w,hw⟩}):=by
    ext z;constructor
    · intro hz
      let x:X:=⟨z,hz.1,(show G z∈Y by rw [hz.2];exact hw)⟩
      exact ⟨x,mem_singleton_iff.mpr (Subtype.ext hz.2),rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.2.1,congrArg Subtype.val (mem_singleton_iff.mp hx)⟩
  rw [he];exact (hFin _ (mem_univ _)).image _

/-- Transport exact peripheral degree over every point of a genuinely
connected fine complement. This computes the physical fiber count, not
an upper bound on the global iterate degree. -/
theorem actual_fine_cover_exact_degree {D Y:Set ℂ}{G:ℂ→ℂ}
    (hY:IsPathConnected Y)
    (hCov:IsCoveringMap (fun x : (D∩G ⁻¹'Y : Set ℂ)=>(⟨G x.1,x.2.2⟩:Y)))
    {w₀:ℂ}(hw₀:w₀∈Y){e:ℕ}(hCard:{z:ℂ|z∈D∧G z=w₀}.ncard=e):
    ∀w∈Y,{z:ℂ|z∈D∧G z=w}.ncard=e:=by
  let X:=D∩G ⁻¹'Y
  let g:X→Y:=fun x=>⟨G x.1,x.2.2⟩
  letI:PathConnectedSpace Y:=isPathConnected_iff_pathConnectedSpace.1 hY
  let eqv(w:Y):{z:ℂ|z∈D∧G z=w.1}≃(g ⁻¹' {w}) :=
    { toFun:=fun z=>⟨⟨z.1,z.2.1,(show G z.1∈Y by rw [z.2.2];exact w.2)⟩,mem_singleton_iff.mpr (Subtype.ext z.2.2)⟩
      invFun:=fun x=>⟨x.1.1,x.1.2.1,congrArg Subtype.val (mem_singleton_iff.mp x.2)⟩
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl }
  intro w hw
  let a:Y:=⟨w₀,hw₀⟩
  let b:Y:=⟨w,hw⟩
  let m:=GeneralMultibrot.ActualMonodromyQA.fiberTransport hCov ⟦PathConnectedSpace.somePath a b⟧
  have he:{z:ℂ|z∈D∧G z=w}.ncard={z:ℂ|z∈D∧G z=w₀}.ncard:=
    Set.ncard_congr' ((eqv b).trans (m.symm.trans (eqv a).symm))
  exact he.trans hCard

/-- Full AL regular-cover interface: actual fine obstacle deletion,
finite cover, and exact integer degree obtained from one peripheral
fiber of the genuinely marked filled return. -/
theorem actual_filled_fine_cover_degree {d t:ℕ}(hd:2≤d)(c:ℂ)
    {D D' Z:Set ℂ}{Q Q' G:ℂ→ℂ}(hD:IsOpen D)(hD':IsOpen D')
    (hZ:IsClosed Z)(hQ:DifferentiableOn ℂ Q D)(hQ':DifferentiableOn ℂ Q' D')
    (hG:DifferentiableOn ℂ G D)(hGM:MapsTo G D D')(hProp:IsProperMap hGM.restrict)
    (hQn:∀z∈D,deriv Q z≠0)
    (hRel:∀z∈D,Q' (G z)=((criticalIter d c)^[t]) (Q z))
    (hCV:∀w∈D'\Z,Q' w∉criticalValueSet d c t)(hPath:IsPathConnected (D'\Z))
    {w₀:ℂ}(hw₀:w₀∈D'\Z){e:ℕ}(hCard:{z:ℂ|z∈D∧G z=w₀}.ncard=e):
    let X:=D∩G ⁻¹'(D'\Z)
    let Y:=D'\Z
    let hm:MapsTo G X Y:=fun _ hz=>hz.2
    IsOpen X∧IsOpen Y∧IsProperMap hm.restrict∧IsCoveringMap hm.restrict∧
      ∀w∈Y,{z:ℂ|z∈D∧G z=w}.Finite∧{z:ℂ|z∈D∧G z=w}.ncard=e:=by
  obtain ⟨hX,hY,hP,hC,hF⟩:=actual_filled_fine_cover hd c hD hD' hZ hQ hQ' hG hGM hProp hQn hRel hCV
  exact ⟨hX,hY,hP,hC,fun w hw=>⟨hF w hw,actual_fine_cover_exact_degree hPath hC hw₀ hCard w hw⟩⟩

end GeneralMultibrot.ActualFilledFineCover

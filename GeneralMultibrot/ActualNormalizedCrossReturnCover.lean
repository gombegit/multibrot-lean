/- Actual regular normalized cover of the entire physical filled
return over any open subdomain that avoids genuine physical
critical values. Properness is inherited from the already checked
physical filled proper return, not assumed on a chosen branch. -/
module
public import GeneralMultibrot.ActualCrossChildInverseMap
public import GeneralMultibrot.ActualHyperbolicCoverArea
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.ActualFilledFineCover
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3500000

theorem actual_normalized_cross_return_cover {Y Y' K K' X:Set ℂ}
    (A:FilledEnd Y K)(B:FilledEnd Y' K'){F:ℂ→ℂ}{e:ℕ}
    (R:MarkedReturn A B F e){a b:ℂ}(D:DiskCoordinates A.D a)(D':DiskCoordinates B.D b)
    (hF:Differentiable ℂ F)(hX:IsOpen X)(hXD:X⊆ball (0:ℂ) 1)
    (hSafe:∀z∈X,∀w:ℂ,F w=B.Q (D'.φ z)→deriv F w≠0):
    let g:=D'.ψ ∘ R.G ∘ D.φ
    let U:=ball (0:ℂ) 1∩g⁻¹'X
    Cov g U X:=by
  intro g U
  let B₁:=ball (0:ℂ) 1
  have hgd:DifferentiableOn ℂ g B₁:=
    D'.ψd.comp (R.diff.comp D.φd D.φb.mapsTo) (R.maps.comp D.φb.mapsTo)
  have hgm:MapsTo g B₁ B₁:=fun z hz=>D'.ψb.mapsTo (R.maps (D.φb.mapsTo hz))
  have hU:IsOpen U:=hgd.continuousOn.isOpen_inter_preimage isOpen_ball hX
  have hMap:MapsTo g U X:=fun z hz=>hz.2
  have hDer:∀z∈U,deriv g z≠0:=by
    intro z hz
    have hzA:=D.φb.mapsTo hz.1
    have hzB:=R.maps hzA
    have hPhys:F (A.Q (D.φ z))=B.Q (D'.φ (g z)):=by
      change F (A.Q (D.φ z))=B.Q (D'.φ (D'.ψ (R.G (D.φ z))))
      rw[D'.left _ hzB,R.rel _ hzA]
    have hRegF:=hSafe _ hz.2 _ hPhys
    have hRder:deriv R.G (D.φ z)≠0:=by
      have hL:=((B.Qdiff.differentiableAt (B.Dopen.mem_nhds hzB)).hasDerivAt.comp _
        ((R.diff.differentiableAt (A.Dopen.mem_nhds hzA)).hasDerivAt)).deriv
      have hR:=((hF (A.Q (D.φ z))).hasDerivAt.comp _
        ((A.Qdiff.differentiableAt (A.Dopen.mem_nhds hzA)).hasDerivAt)).deriv
      have hEq:(B.Q ∘ R.G)=ᶠ[𝓝 (D.φ z)](F ∘ A.Q):=
        Filter.mem_of_superset (A.Dopen.mem_nhds hzA) (fun w hw=>R.rel w hw)
      rw[hEq.deriv_eq,hR] at hL
      intro h
      rw[h,mul_zero] at hL
      exact mul_ne_zero hRegF (A.Qregular _ hzA) hL
    have hφ:=ProperExterior.deriv_ne_zero_of_injOn isOpen_ball D.φd D.φb.injOn hz.1
    have hψ:=ProperExterior.deriv_ne_zero_of_injOn B.Dopen D'.ψd D'.ψb.injOn hzB
    have hG:HasDerivAt g (deriv D'.ψ (R.G (D.φ z))*(deriv R.G (D.φ z)*deriv D.φ z)) z:=
      (D'.ψd.differentiableAt (B.Dopen.mem_nhds hzB)).hasDerivAt.comp z
        ((R.diff.differentiableAt (A.Dopen.mem_nhds hzA)).hasDerivAt.comp z
          ((D.φd.differentiableAt (isOpen_ball.mem_nhds hz.1)).hasDerivAt))
    rw[hG.deriv]
    exact mul_ne_zero hψ (mul_ne_zero hRder hφ)
  have hComp:∀L:Set ℂ,IsCompact L→L⊆X→IsCompact (U∩g⁻¹'L):=by
    intro L hL hLX
    have hSub:L⊆B₁:=hLX.trans hXD
    let K₀:Set B.D:=(fun w:L=>(⟨D'.φ w,D'.φb.mapsTo (hSub w.2)⟩:B.D)) '' univ
    letI:CompactSpace L:=isCompact_iff_compactSpace.mp hL
    have hK₀:IsCompact K₀:=isCompact_univ.image
      (((continuousOn_iff_continuous_domRestrict.1 (D'.φd.continuousOn.mono hSub))).subtype_mk _)
    let E:Set A.D:=R.maps.restrict ⁻¹' K₀
    have hE:IsCompact E:=R.proper.isCompact_preimage hK₀
    let Q₀:Set ℂ:=((↑):A.D→ℂ) '' E
    have hQ₀:IsCompact Q₀:=hE.image continuous_subtype_val
    have hQ₀D:Q₀⊆A.D:=by rintro _ ⟨v,hv,rfl⟩;exact v.2
    have hEq:D.ψ '' Q₀=B₁∩g⁻¹'L:=by
      ext z
      constructor
      · rintro ⟨w,⟨v,hv,rfl⟩,rfl⟩
        refine ⟨D.ψb.mapsTo v.2,?_⟩
        obtain ⟨u,hu,he⟩:=hv
        have he':D'.φ u=R.G v:=congrArg Subtype.val he
        change D'.ψ (R.G (D.φ (D.ψ v)))∈L
        rw[D.left _ v.2,←he',D'.right _ (hSub u.2)]
        exact u.2
      · rintro ⟨hz,hzg⟩
        let v:A.D:=⟨D.φ z,D.φb.mapsTo hz⟩
        have hv:v∈E:=by
          let u:L:=⟨g z,hzg⟩
          exact ⟨u,mem_univ _,Subtype.ext (D'.left _ (R.maps v.2))⟩
        exact ⟨v,⟨v,hv,rfl⟩,D.right z hz⟩
    have hEq':U∩g⁻¹'L=B₁∩g⁻¹'L:=by
      ext z
      exact ⟨fun hz=>⟨hz.1.1,hz.2⟩,fun hz=>⟨⟨hz.1,hLX hz.2⟩,hz.2⟩⟩
    rw[hEq',←hEq]
    exact hQ₀.image_of_continuousOn (D.ψd.continuousOn.mono hQ₀D)
  let f:U→X:=hMap.restrict
  have hLoc:IsLocalHomeomorph f:=local_homeo_of_nonzero_deriv hU hX (hgd.mono inter_subset_left) hMap hDer
  have hProper:IsProperMap f:=by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨Continuous.subtype_mk
      (continuousOn_iff_continuous_domRestrict.1 (hgd.continuousOn.mono inter_subset_left)) _,?_⟩
    intro L hL
    let L':Set ℂ:=((↑):X→ℂ) '' L
    have hL':IsCompact L':=hL.image continuous_subtype_val
    have hLX:L'⊆X:=by rintro _ ⟨x,hx,rfl⟩;exact x.2
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    have he:((↑):U→ℂ) '' (f⁻¹'L)=U∩g⁻¹'L':=by
      ext z;constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x.2,f x,hx,rfl⟩
      · rintro ⟨hz,y,hy,hg⟩
        refine ⟨⟨z,hz⟩,?_,rfl⟩
        change f ⟨z,hz⟩∈L
        rw[show f ⟨z,hz⟩=y from Subtype.ext hg.symm]
        exact hy
    rw[he]
    exact hComp _ hL' hLX
  have hFinite:∀y∈(univ:Set X),(f⁻¹'{y}).Finite:=by
    intro y hy
    have hC:=hProper.isCompact_preimage (isCompact_singleton (x:=y))
    refine hC.finite (IsDiscrete.of_openPartialHomeomorph f subset_rfl (fun e he=>?_))
    obtain ⟨φ,hφ,h⟩:=hLoc e
    exact ⟨φ,hφ,h.symm⟩
  have hCover:IsCoveringMap f:=by
    rw[isCoveringMap_iff_isCoveringMapOn_univ]
    exact hProper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn hFinite
      ((isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 hLoc).mono (subset_univ _))
  exact ⟨hU,hgd.mono inter_subset_left,IsCoveringMapOn.of_isCoveringMap_subtype hX (fun z=>hMap z.2) hCover⟩

end GeneralMultibrot.ActualNormalizedFilledEnd

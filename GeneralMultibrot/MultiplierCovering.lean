/-
Punctured multiplier covering of one actual hyperbolic component.
The only possible branch value is zero; this uses the fully proved all-degree Levin theorem.
-/
module

public import GeneralMultibrot.LevinAttracting
public import GeneralMultibrot.MultiplierChartLocal
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.IsLocalHomeomorph

@[expose] public section

open Set Filter Topology Metric Function Complex

namespace GeneralMultibrot

/-- The punctured open unit disk. -/
noncomputable def puncturedDisk : Set ℂ := ball 0 1 ∩ {w | w≠0}

theorem isOpen_puncturedDisk : IsOpen puncturedDisk := isOpen_ball.inter isOpen_ne

/-- Proper-holomorphic multiplier map induces a covering away from zero.
This generic statement does not use any simple connectedness assertion about U. -/
theorem punctured_proper_holomorphic_covering {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ→ℂ} (hf : AnalyticOnNhd ℂ f U) (hmaps : MapsTo f U (ball 0 1))
    (hproper : ∀ {K : Set ℂ}, IsCompact K → K⊆ball (0:ℂ) 1 → IsCompact (U ∩ f⁻¹'K))
    (hcrit : ∀ z∈U,f z≠0→deriv f z≠0) :
    IsCoveringMap (fun x : (U∩ {z | f z≠0} : Set ℂ) =>
      (⟨f x.1,hmaps x.2.1,x.2.2⟩ : puncturedDisk)) := by
  let V : Set ℂ := U ∩ {z | f z≠0}
  let F : V→puncturedDisk := fun x=>⟨f x.1,hmaps x.2.1,x.2.2⟩
  have hVopen : IsOpen V := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro z ⟨hz,hnz⟩
    exact inter_mem (hU.mem_nhds hz)
      ((hf z hz).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hnz))
  have hFc : Continuous F := Continuous.subtype_mk
    (continuous_iff_continuousAt.2 (fun x=>(hf x.1 x.2.1).continuousAt.comp continuousAt_subtype_val)) _
  have hFproper : IsProperMap F := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hFc,?_⟩
    intro K hK
    let K' := ((↑) : puncturedDisk→ℂ) '' K
    have hK' : IsCompact K' := hK.image continuous_subtype_val
    have hKdisk : K'⊆ball (0:ℂ) 1 := by rintro _ ⟨x,hx,rfl⟩; exact x.2.1
    have hp := hproper hK' hKdisk
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    have he : ((↑) : V→ℂ) '' (F⁻¹'K) = U∩f⁻¹'K' := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x.2.1,F x,hx,rfl⟩
      · rintro ⟨hz,y,hy,he⟩
        have hz' : z∈V := ⟨hz,by change f z≠0; rw [← he]; exact y.2.2⟩
        refine ⟨⟨z,hz'⟩,?_,rfl⟩
        change F ⟨z,hz'⟩∈K
        rw [show F ⟨z,hz'⟩=y from Subtype.ext he.symm]
        exact hy
    rwa [he]
  have hloc : IsLocalHomeomorph F := by
    refine IsLocalHomeomorph.of_comp (g:=((↑):puncturedDisk→ℂ)) ?_
      isOpen_puncturedDisk.isOpenEmbedding_subtypeVal.isLocalHomeomorph hFc
    rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
    refine IsLocalHomeomorphOn.comp (g:=f) (t:=V) (f:=((↑):V→ℂ)) ?_
      (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 hVopen.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
      (fun z _=>z.2)
    refine IsLocalHomeomorphOn.mk _ _ (fun z hz=>?_ )
    have hs := (hf z hz.1).hasStrictDerivAt.hasStrictFDerivAt_equiv (hcrit z hz.1 hz.2)
    exact ⟨hs.toOpenPartialHomeomorph _,hs.mem_toOpenPartialHomeomorph_source,fun _ _=>rfl⟩
  have hclosed := hFproper.isClosedMap
  have hfib : ∀ y∈(univ : Set puncturedDisk),(F⁻¹'{y}).Finite := by
    intro y hy
    have hcomp := hFproper.isCompact_preimage (isCompact_singleton (x:=y))
    refine hcomp.finite (IsDiscrete.of_openPartialHomeomorph F subset_rfl (fun e he=>?_))
    obtain ⟨φ,hφ,h⟩ := hloc e
    exact ⟨φ,hφ,h.symm⟩
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  exact hclosed.isCoveringMapOn_of_isLocalHomeomorphOn hfib
    ((isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 hloc).mono (subset_univ _))

/-- The actual multiplier map on each actual hyperbolic component is a covering
of the punctured disk after removing its superattracting fibers. -/
theorem hyperbolicComponent_punctured_multiplier_covering {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈attractingPeriodLocus d p) :
    IsCoveringMap (fun x : (connectedComponentIn (hyperbolicLocus d) c ∩
        {z | attractingMultiplier d p z≠0} : Set ℂ) =>
      (⟨attractingMultiplier d p x.1,
        (by
          rw [← attractingMultiplier_component_surjective hd hc]
          exact ⟨x.1,x.2.1,rfl⟩),
        x.2.2⟩ : puncturedDisk)) := by
  obtain ⟨z,hz,hm⟩ := hc
  have hcH : c∈hyperbolicLocus d := ⟨p,z,hz.periodic,hm⟩
  have hperiod := attractingPeriod_constant_on_preconnected hd
    (isPreconnected_connectedComponentIn (F:=hyperbolicLocus d) (x:=c))
    (connectedComponentIn_subset _ _) (mem_connectedComponentIn hcH)
    (show c∈attractingPeriodLocus d p from ⟨z,hz,hm⟩)
  apply punctured_proper_holomorphic_covering (isOpen_hyperbolicComponent d c)
    (fun t ht=>analyticAt_attractingMultiplier hd (hperiod ht))
  · intro t ht
    rw [← attractingMultiplier_component_surjective hd (show c∈attractingPeriodLocus d p from ⟨z,hz,hm⟩)]
    exact ⟨t,ht,rfl⟩
  · intro K hK hsub
    exact isCompact_hyperbolicComponent_multiplier_preimage hd ⟨z,hz,hm⟩ hK hsub
  · exact fun t ht hn=>Levin.attractingMultiplier_deriv_ne_zero_off_center hd (hperiod ht) hn

end GeneralMultibrot

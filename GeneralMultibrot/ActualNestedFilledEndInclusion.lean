/-
Private all-degree Multibrot AL1.1–1.2. Actual nonproper inclusion of
independently chosen filled ends of two nested physical obstacle levels.
The source larger cap is punctured at exactly the smaller physical
compact cap; the true physical projection outside it lands in the
entire smaller-level exterior by the exact earlier-hole intersection.
All further earlier obstacle preimages are exact. The same inclusion
therefore supplies the actual width comparisons without assuming a
common global conformal chart or global injectivity of the immersion.
-/
module
public import GeneralMultibrot.ActualFilledEndDataCore
public import GeneralMultibrot.ActualFilledInclusionConstruction
public import GeneralMultibrot.ActualFilledInnerWidthMonotonicity

@[expose] public section
open Set Filter Topology Complex Function Metric Bornology
open GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualFilledInclusionConstruction
open GeneralMultibrot.ActualFilledInnerWidthMonotonicity
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.ActualNestedFilledEndInclusion
set_option maxHeartbeats 1600000

/-- Complete actual inclusion data required for all earlier marked
inner width comparisons, with a genuine common physical neighborhood
and exact inverse image of EVERY physical subset of the smaller cap. -/
structure NestedInclusion {Y Y' K K':Set ℂ}(A:FilledEnd Y K)(B:FilledEnd Y' K') where
  G:ℂ→ℂ
  diff:DifferentiableOn ℂ G A.D
  maps:MapsTo G A.D B.D
  cap:MapsTo G (A.H '' K') B.C
  rel:∀z∈A.D,B.Q (G z)=A.Q z
  regular:∀z∈A.D,deriv G z≠0
  O:Set ℂ
  openO:IsOpen O
  KO:K'⊆O
  AO:A.H '' O⊆A.D
  BO:B.H '' O⊆B.D
  phys:∀z∈O,G (A.H z)=B.H z
  earlier:∀T⊆K',A.D∩G ⁻¹'(B.H '' T)=A.H '' T
  earlierMaps:∀T⊆K',MapsTo G (A.D\A.H '' T) (B.D\B.H '' T)

/-- Actual inclusion from a larger-filled source to a smaller marked
filled target, whenever the exact physical gap of the larger compact
cap contains no other earlier obstacles. -/
theorem actual_filled_inclusion_between_nested_ends {Y Y' K K':Set ℂ}
    (A:FilledEnd Y K)(B:FilledEnd Y' K')
    (hKc:IsCompact K')(hKn:IsPreconnected K')(hKf:IsPreconnected K'ᶜ)(hNt:K'.Nontrivial)
    (hKsub:K'⊆K)(hYsub:Y⊆Y')(hGap:K\K'⊆Y')
    (hYK:Y'⊆K'ᶜ)(hYb:IsBounded Y'):Nonempty (NestedInclusion A B):=by
  have hCap:A.H '' K'⊆A.C:=by rw [←A.HC];exact image_mono hKsub
  have hCD:(A.H '' K')⊆A.D:=hCap.trans A.CD
  have hQm:MapsTo A.Q (A.D\A.H '' K') Y':=by
    intro z hz
    by_cases hzC:z∈A.C
    · obtain ⟨w,hw,rfl⟩:z∈A.H '' K:=A.HC.symm ▸ hzC
      have hw':w∉K':=fun h=>hz.2 (mem_image_of_mem A.H h)
      rw [show A.Q (A.H w)=w from A.QH (A.KV hw)]
      exact hGap ⟨hw,hw'⟩
    · exact hYsub (A.exterior ⟨hz.1,hzC⟩)
  obtain ⟨G,Gd,GM,GC,GRel,Gn,O,hOo,hKO,hOV,hOV',hId⟩:=
    actual_filled_inclusion_constructed A.Dopen B.Dopen A.Dsimply A.Dbounded hKc hKn hKf hNt hCD rfl B.HC
      (hKsub.trans A.KV) B.KV A.Vjordan.isOpen A.Vjordan.isBounded B.Vjordan.isOpen A.HV B.HV
      A.Hdiff B.Hdiff A.Qdiff B.Qdiff A.Qregular A.QH B.QH hQm hYK hYb B.ext B.U B.Jdiff B.Jbij B.Jproj B.low
  have hExact(T:Set ℂ)(hT:T⊆K'):A.D∩G ⁻¹'(B.H '' T)=A.H '' T:=
    actual_inclusion_exact_earlier_subset hCD rfl B.HC (hKsub.trans A.KV) B.KV hT A.QH B.QH hQm hYK GC GRel
  have hM(T:Set ℂ)(hT:T⊆K'):MapsTo G (A.D\A.H '' T) (B.D\B.H '' T):=by
    intro z hz
    refine ⟨GM hz.1,?_⟩
    intro h
    have hh:z∈A.D∩G ⁻¹'(B.H '' T):=⟨hz.1,h⟩
    exact hz.2 (hExact T hT ▸ hh)
  exact ⟨⟨G,Gd,GM,GC,GRel,Gn,O,hOo,hKO,(image_mono hOV).trans A.HV,
    (image_mono hOV').trans B.HV,hId,hExact,hM⟩⟩

/-- Direct physical earlier-union interface: the true intersection of
the larger selected bush with the entire previous obstacle union is
exactly the smaller selected bush, so no additional earlier obstacle
can enter the actual sewn source. -/
theorem actual_filled_inclusion_from_earlier_intersection {Y Y' K K' V Z:Set ℂ}
    (A:FilledEnd Y K)(B:FilledEnd Y' K')
    (hKc:IsCompact K')(hKn:IsPreconnected K')(hKf:IsPreconnected K'ᶜ)(hNt:K'.Nontrivial)
    (hKV:K⊆V)(hY:Y'=V\Z)(hEarlier:K∩Z=K')(hYsub:Y⊆Y')(hVb:IsBounded V):
    Nonempty (NestedInclusion A B):=by
  have hSub:K'⊆K:=by rw [←hEarlier];exact inter_subset_left
  have hGap:K\K'⊆Y':=by
    rw [hY]
    intro z hz
    refine ⟨hKV hz.1,?_⟩
    intro hzZ
    exact hz.2 (hEarlier ▸ (show z∈K∩Z from ⟨hz.1,hzZ⟩))
  have hAvoid:Y'⊆K'ᶜ:=by
    rw [hY,←hEarlier]
    intro z hz hZ
    exact hz.2 hZ.2
  have hYb:IsBounded Y':=by rw [hY];exact hVb.subset sdiff_subset
  exact actual_filled_inclusion_between_nested_ends A B hKc hKn hKf hNt hSub hYsub hGap hAvoid hYb

/-- Direct actual AL5.1.3 width-transfer input from one true selected
nested filled inclusion. No repeated analytic map or near-identity
hypotheses are needed; the exact earlier preimage identity supplies
all actual fine punctured-domain constraints at once. -/
theorem actual_nested_inclusion_inner_transports {p:ℕ}{Y Y' K K':Set ℂ}
    (A:FilledEnd Y K)(B:FilledEnd Y' K')(M:NestedInclusion A B)
    (hKc:IsCompact K')(hKn:IsPreconnected K')(hKf:IsPreconnected K'ᶜ)(hNt:K'.Nontrivial)
    (C:Fin p→Set ℂ)(hCK:∀i,C i⊆K')(hCc:∀i,IsCompact (C i))
    {P Q:Option (Fin p)→ℂ→ℂ}{h k:Option (Fin p)→ℝ}{N N':Option (Fin p)→Filter ℂ}
    {θ θ':Fin p→ℂ→ℂ}
    (H:Sys (A.D\A.H '' (⋃i,C i)) N P h)(T:Sys (B.D\B.H '' (⋃i,C i)) N' Q k)
    (U:∀i,UniversalEnd (A.D\A.H '' (⋃j,C j)) (𝓝ˢ (A.H '' C i)) (θ i) (P (some i)) (h (some i)))
    (V:∀i,UniversalEnd (B.D\B.H '' (⋃j,C j)) (𝓝ˢ (B.H '' C i)) (θ' i) (Q (some i)) (k (some i))):
    ∃ E:∀i∈range (some:Fin p→Option (Fin p)),EndTransport (P i) (Q i) M.G (h i) (k i),
      ∀ (i:Option (Fin p)) (hi:i∈range (some:Fin p→Option (Fin p))) z,z∈S (h i)→
        ∀w∈S (h i),P i z=P i w→(E i hi).T z=(E i hi).T w→z=w:=
  actual_filled_inner_end_transports A B hKc hKn hKf hNt M.openO M.KO M.AO M.BO C hCK hCc
    M.diff (M.earlierMaps (⋃i,C i) (iUnion_subset hCK)) M.phys H T U V

end GeneralMultibrot.ActualNestedFilledEndInclusion

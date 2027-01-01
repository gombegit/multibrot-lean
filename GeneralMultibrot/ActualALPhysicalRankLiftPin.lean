/- The actual physically selected periodic rank path determines
a single true inverse-strip branch. Pin the branch on one
arbitrarily low point in its genuine named compact end, using
the full UniversalEnd low collar. Actual covering uniqueness
then gives the SAME completed physical path at every parameter.
This works also in the enlarged critical fine island, where
a positive periodic petal cannot be selected by averaging.
Recovered source awaiting fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALPairedProperRankLift
public import GeneralMultibrot.CanonicalUniversalEnd

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalDeckStrip (UniversalEnd)
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualALCoverPinning GeneralMultibrot.CanonicalActualALAlignedCover
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2600000

theorem actual_AL_pin_physical_rank_lift
    {Y Y' K:Set ℂ}{N:Filter ℂ}{θ P Q F:ℂ→ℂ}{h k:ℝ}
    (A:UniversalEnd Y (𝓝ˢ K) θ P h)(B:AF Y' N Q k)
    (L:MarkedCoverIso P Q F h k)
    (Fm:MapsTo F Y Y')(Fc:IsCoveringMap Fm.restrict)
    {J U:Set ℝ}(α:ProperIdealPath k 0 k J U)
    (γ:C(I,ℂ))(hγ0:γ 0∈K)
    (hγ:∀t∈Ioo (0:I) 1,γ t∈Y)
    (hF:∀t∈Ioo (0:I) 1,F (γ t)=Q (α.path t)):
    ∃n:ℤ,∃β:ProperIdealPath h 0 h univ univ,
      (∀t∈Ioo (0:I) 1,β.path t=(shiftedMarkedCoverIso B L n).R (α.path t))∧
      (∀t∈Ioo (0:I) 1,P (β.path t)=γ t):=by
  obtain ⟨ε,hε,hInj⟩:=B.inj
  obtain ⟨δ,hδ,hLow⟩:=L.low ε hε
  obtain ⟨O,hO,hOlow⟩:=A.onto δ hδ
  let γ₀:Path (γ 0) (γ 1):=⟨γ,rfl,rfl⟩
  have hGO:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),γ₀.extend t∈O:=by
    have hg:O∈𝓝 (γ 0):=mem_nhdsSet_iff_forall.mp hO _ hγ0
    have he:=γ₀.continuous_extend.continuousAt.tendsto.eventually
      (show O∈𝓝 (γ₀.extend 0) by simpa [γ₀,Path.extend_zero] using hg)
    exact he.filter_mono nhdsWithin_le_nhds
  have hAE:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),((actualProperPath α).extend t).im<ε:=by
    exact ((continuous_im.tendsto ((α.path 0).re:ℂ)).comp
      ((actual_proper_lower_start_limit α).mono_right nhdsWithin_le_nhds)).eventually
        (gt_mem_nhds (by simpa using hε))
  have hT : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨t,hT,hGO,hAE⟩:=(hT.and (hGO.and hAE)).exists
  let t₀:I:=⟨t,hT.1.le,hT.2.le⟩
  have ht₀:t₀∈Ioo (0:I) 1:=hT
  rw [Path.extend_apply _ t₀.2] at hGO hAE
  change γ t₀∈O at hGO
  change (α.path t₀).im<ε at hAE
  obtain ⟨u,hu,hPu⟩:=hOlow ⟨hGO,hγ t₀ ht₀⟩
  have huS:u∈S h:=⟨hu.1,hu.2.trans_le (min_le_right _ _)⟩
  have hTlow:(L.T u).im<ε:=hLow _ huS (hu.2.trans_le (min_le_left _ _))
  have hEq:Q (L.T u)=Q (α.path t₀):=by rw [L.phys _ huS,hPu,hF t₀ ht₀]
  obtain ⟨n,hn⟩:=hInj _ (L.Tm huS) _ (α.interior t₀ ht₀) hTlow hAE hEq
  let L':=shiftedMarkedCoverIso B L n
  obtain ⟨β,hβ⟩:=actual_proper_ideal_inverse_lift L'.Rd L'.Rm (fun y=>⟨L'.a y,L'.alo y⟩) L'.rup α (0:ℤ)
  have hInv:∀t∈Ioo (0:I) 1,β.path t=L'.R (α.path t):=by
    intro t ht;simpa using hβ t ht
  have hF':∀t∈Ioo (0:I) 1,F (P (β.path t))=Q (α.path t):=by
    intro t ht
    rw [←L'.phys _ (β.interior t ht),hInv t ht,L'.TR _ (α.interior t ht)]
  have hAt:β.path t₀=u:=by
    rw [hInv t₀ ht₀,hn]
    exact L'.RT _ huS
  let D:=Ioo (0:I) 1
  letI : PreconnectedSpace D:=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  let g:D→Y:=fun t=>⟨P (β.path t),A.af.maps (β.interior t t.property)⟩
  let r:D→Y:=fun t=>⟨γ t,hγ t t.property⟩
  have hg:Continuous g:=(continuousOn_iff_continuous_domRestrict.mp
    (A.af.diff.continuousOn.comp β.path.continuous.continuousOn β.interior)).subtype_mk _
  have hr:Continuous r:=(γ.continuous.comp continuous_subtype_val).subtype_mk _
  have hComp:Fm.restrict∘g=Fm.restrict∘r:=by
    funext t
    exact Subtype.ext ((hF' t t.property).trans (hF t t.property).symm)
  have hAt':g ⟨t₀,ht₀⟩=r ⟨t₀,ht₀⟩:=by apply Subtype.ext;change P (β.path t₀)=γ t₀;rw [hAt,hPu]
  have hEq':g=r:=Fc.eq_of_comp_eq hg hr hComp ⟨t₀,ht₀⟩ hAt'
  exact ⟨n,β,hInv,fun t ht=>congrArg Subtype.val (congrFun hEq' ⟨t,ht⟩)⟩

end GeneralMultibrot.ActualALMeasuredSelection

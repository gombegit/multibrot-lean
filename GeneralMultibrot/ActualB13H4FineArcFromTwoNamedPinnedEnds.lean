/-  One true selected cross-gap determines its actual fine arc and
both aligned marked return isomorphisms: pin independent lower
and far physical rank lifts of the SAME literal path, then compare
the two universal covers at one common interior point. The far
ideal endpoint lies in the genuine J interval of this arc. This
does not yet identify unrelated selected leaves' lifted classes. -/
module
public import GeneralMultibrot.ActualALPhysicalRankLiftPin
public import GeneralMultibrot.CanonicalActualReverseProperEnd
public import GeneralMultibrot.ActualDLH4ProperMiddle
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.CanonicalDeckStrip (UniversalEnd)
open GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.CanonicalActualALAlignedCover
open GeneralMultibrot.ActualALMeasuredSelection GeneralMultibrot.ActualDLRealAttachment
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3800000

theorem actual_H4_fine_arc_from_two_named_pinned_ends
    {ι κ:Type*}{Y Y':Set ℂ}{K:ι→Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys Y N P h)(HT:Sys Y' N' Q k)
    (b:Arc Q k)(e f:ι)(hEf:e≠f){F:ℂ→ℂ}
    {θe θf:ℂ→ℂ}
    (Ue:UniversalEnd Y (𝓝ˢ (K e)) θe (P e) (h e))
    (Uf:UniversalEnd Y (𝓝ˢ (K f)) θf (P f) (h f))
    (C₁:MarkedCoverIso (P e) (Q b.e) F (h e) (k b.e))
    (C₂:MarkedCoverIso (P f) (Q b.f) F (h f) (k b.f))
    (hFm:MapsTo F Y Y')(hFc:IsCoveringMap hFm.restrict)
    (α:ProperIdealPath (k b.e) 0 (k b.e) univ b.J)
    (γ:C(I,ℂ))(h0:γ 0∈K e)(h1:γ 1∈K f)
    (hγ:∀t∈Ioo (0:I) 1,γ t∈Y)
    (hF:∀t∈Ioo (0:I) 1,F (γ t)=Q b.e (α.path t)):
    ∃a:Arc P h,∃he:a.e=e,∃hf:a.f=f,
      ∃L:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e),
      ∃M:MarkedCoverIso (P a.f) (Q b.f) F (h a.f) (k b.f),
        (∀z∈S (h a.e),b.T (L.T z)=M.T (a.T z))∧
        ∃β:ProperIdealPath (h a.e) 0 (h a.e) univ a.J,
          (∀t∈Ioo (0:I) 1,L.T (β.path t)=α.path t)∧
          ∀t∈Ioo (0:I) 1,P a.e (β.path t)=γ t:=by
  obtain ⟨n,β,hβ,hγβ⟩:=actual_AL_pin_physical_rank_lift Ue (HT.af b.e) C₁ hFm hFc α γ h0 hγ hF
  let L:=shiftedMarkedCoverIso (HT.af b.e) C₁ n
  obtain ⟨y,_,_,_,hy⟩:=actual_H4_proper_marked_limits HT b α
  obtain ⟨α',_,hα',hProj'⟩:=actual_reverse_nontrivial_proper HT b α hy
  let γ':C(I,ℂ):=γ.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
  have hRev(t:I)(ht:t∈Ioo (0:I) 1):unitInterval.symm t∈Ioo (0:I) 1:=by
    change 0<1-(t:ℝ)∧1-(t:ℝ)<1
    exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  have hγ'0:γ' 0∈K f:=by simpa [γ'] using h1
  have hγ'm:∀t∈Ioo (0:I) 1,γ' t∈Y:=fun t ht=>hγ _ (hRev t ht)
  have hF':∀t∈Ioo (0:I) 1,F (γ' t)=Q b.f (α'.path t):=by
    intro t ht
    exact (hF _ (hRev t ht)).trans (hProj' _ ht).symm
  obtain ⟨m,β',hβ',hγβ'⟩:=actual_AL_pin_physical_rank_lift Uf (HT.af b.f) C₂ hFm hFc α' γ' hγ'0 hγ'm hF'
  let M:=shiftedMarkedCoverIso (HT.af b.f) C₂ m
  let t₀:I:=⟨1/2,by norm_num,by norm_num⟩
  have ht₀:t₀∈Ioo (0:I) 1:=by change (0:ℝ)<1/2 ∧ (1:ℝ)/2<1; norm_num
  have hSame(t:I)(ht:t∈Ioo (0:I) 1):P e (β.path t)=P f (β'.path (unitInterval.symm t)):=by
    rw[hγβ _ ht,hγβ' _ (hRev _ ht)]
    change γ t=γ (unitInterval.symm (unitInterval.symm t))
    rw[unitInterval.symm_symm]
  obtain ⟨V,V',hLift,hPin⟩:=(HS.af e).exists_lift (HS.af f)
    (β.interior t₀ ht₀) (β'.interior _ (hRev _ ht₀)) (hSame _ ht₀)
  have hNt:Nt (h e) (h f) V:=(HS.dich hLift).resolve_right (fun z=>hEf z.1)
  let a:Arc P h:=⟨e,f,V,V',hLift,hNt⟩
  have hV(t:I)(ht:t∈Ioo (0:I) 1):V (β.path t)=β'.path (unitInterval.symm t):=by
    exact (HS.af f).uniq isPreconnected_Ioo
      (hLift.d.continuousOn.comp β.path.continuous.continuousOn β.interior)
      (β'.path.continuous.comp unitInterval.continuous_symm).continuousOn
      (hLift.m.comp β.interior)
      (fun r hr=>(hLift.c _ (β.interior _ hr)).trans (hSame r hr))
      ht₀ hPin t ht
  have hL(t:I)(ht:t∈Ioo (0:I) 1):L.T (β.path t)=α.path t:=by
    rw[hβ _ ht]
    exact L.TR _ (α.interior _ ht)
  have hM(t:I)(ht:t∈Ioo (0:I) 1):M.T (β'.path t)=α'.path t:=by
    rw[hβ' _ ht]
    exact M.TR _ (α'.interior _ ht)
  have hSquare:∀z∈S (h e),b.T (L.T z)=M.T (V z):=by
    refine (HT.af b.f).uniq (convex_S _).isPreconnected
      (b.L.d.continuousOn.comp L.Td.continuousOn L.Tm)
      (M.Td.continuousOn.comp hLift.d.continuousOn hLift.m)
      (b.L.m.comp L.Tm) ?_ (β.interior _ ht₀) ?_
    · intro z hz
      rw[b.L.c _ (L.Tm hz),L.phys _ hz,M.phys _ (hLift.m hz),hLift.c _ hz]
    · rw[hL _ ht₀,hV _ ht₀,hM _ (hRev _ ht₀),hα' _ ht₀]
  -- The actual far rank starts at its lower ideal line. Its
  -- inverse through V' determines the upper ideal mark of β.
  obtain ⟨_,_,_,_,Cf⟩:=HS.cf a.L a.N
  obtain ⟨v,hv,hLow⟩:=Cf.lim_low a.L (β'.path 0).re
  let r:ℝ→ℝ:=fun t=>1-t
  have hR:Tendsto r (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hc:Continuous r:=by dsimp[r];fun_prop
      simpa [r] using hc.continuousAt.tendsto.mono_left
        (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
    · filter_upwards[self_mem_nhdsWithin] with t ht
      exact sub_pos.mpr ht
  have hTend:Tendsto (fun t:ℝ=>V' ((actualProperPath β').extend (r t)))
      (𝓝[<] (1:ℝ)) (𝓝 ((v:ℂ)+h e*Complex.I)):=
    (hLow.comp (actual_proper_lower_start_limit β')).comp hR
  have hEq:(fun t:ℝ=>V' ((actualProperPath β').extend (r t)))=ᶠ[𝓝[<] (1:ℝ)] (actualProperPath β).extend:=by
    filter_upwards[Ioo_mem_nhdsLT one_pos] with t ht
    let u:I:=⟨t,ht.1.le,ht.2.le⟩
    have hr' : r t∈Icc (0:ℝ) 1:=⟨(sub_pos.mpr ht.2).le,(sub_lt_self _ ht.1).le⟩
    rw[Path.extend_apply _ u.property,Path.extend_apply _ hr']
    change V' (β'.path (unitInterval.symm u))=β.path u
    rw[←hV u ht,hLift.l _ (β.interior u ht)]
  have hFin:=tendsto_nhds_unique
    (hTend.congr' hEq)
    ((actualProperPath β).continuous_extend.continuousAt.tendsto.mono_left
      (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds))
  have hEnd:(β.path 1).re∈a.J:=by
    have he:β.path 1=(v:ℂ)+h e*Complex.I:=by simpa using hFin.symm
    rw[he]
    simpa only [Arc.J, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero] using hv
  let B:ProperIdealPath (h a.e) 0 (h a.e) univ a.J:=⟨β.path,β.interior,β.start,hEnd,β.finish.2⟩
  exact ⟨a,rfl,rfl,L,M,hSquare,B,hL,hγβ⟩

end GeneralMultibrot.ActualNormalizedFilledEnd

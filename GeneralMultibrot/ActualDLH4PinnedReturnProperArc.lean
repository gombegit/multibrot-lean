/- Pull back the target beta-pinned proper reference through the
SAME previously selected marked positive return cover. The near/far
commuting square places it in the literal selected source Arc.
No post-hoc deck shift; the center is precisely C1.R w. -/
module
public import GeneralMultibrot.ActualDLH4PinnedTwoHalfProperArc
public import GeneralMultibrot.ActualALPairedProperRankLift
public import GeneralMultibrot.CanonicalActualALCoverPinning
@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.ActualALMeasuredSelection
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
local notation "J" => Ioo (0:ℝ) 1

theorem actual_H4_return_pullback_same_arc {ι κ:Type*}{X Y:Set ℂ}{N:ι→Filter ℂ}{M:κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys X N P h)(HT:Sys Y M Q k)(a:Arc P h)(b:Arc Q k)
    {F:ℂ→ℂ}
    (C₁:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))
    (C₂:MarkedCoverIso (P a.f) (Q b.f) F (h a.f) (k b.f))
    (hSq:∀z∈S (h a.e),b.T (C₁.T z)=C₂.T (a.T z))
    (ζ:ProperIdealPath (k b.e) 0 (k b.e) univ b.J):
    ∃π:ProperIdealPath (h a.e) 0 (h a.e) univ a.J,
      (∀t∈Ioo (0:I) 1,π.path t=C₁.R (ζ.path t))∧
      (∀t∈Ioo (0:I) 1,C₁.T (π.path t)=ζ.path t):=by
  obtain ⟨π,hπ⟩:=actual_proper_ideal_inverse_lift C₁.Rd C₁.Rm (fun y=>⟨C₁.a y,C₁.alo y⟩) C₁.rup ζ (0:ℤ)
  have hPin:∀t∈Ioo (0:I) 1,π.path t=C₁.R (ζ.path t):=by
    intro t ht;simpa using hπ t ht
  obtain ⟨_,_,_,_,C⟩:=HT.cf b.L b.N
  obtain ⟨v,hv⟩:=C.lim_up b.L.m ζ.finish.1
  have hRe:ζ.path 1=((ζ.path 1).re:ℂ)+(k b.e:ℂ)*Complex.I:=by apply Complex.ext <;> simp [ζ.finish.2]
  rw [←hRe] at hv
  have hFar:Tendsto (b.T∘(actualProperPath ζ).extend) (𝓝[<] (1:ℝ)) (𝓝[S (k b.f)] (v:ℂ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨hv.comp (GeneralMultibrot.CanonicalActualALClassType.actual_AL_terminal_strip_limit ζ),?_⟩
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    rw [Function.comp_apply,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact b.L.m (ζ.interior ⟨t,ht.1.le,ht.2.le⟩ ht)
  have hCom:∀t∈J,a.T ((actualProperPath π).extend t)=C₂.R (b.T ((actualProperPath ζ).extend t)):=by
    intro t ht
    let u:I:=⟨t,ht.1.le,ht.2.le⟩
    rw [Path.extend_apply _ u.2,Path.extend_apply _ u.2]
    have hT:C₁.T (π.path u)=ζ.path u:=by rw [hPin u ht,C₁.TR _ (ζ.interior u ht)]
    change a.T (π.path u) = C₂.R (b.T (ζ.path u))
    rw [←hT,hSq _ (π.interior u ht),C₂.RT _ (a.L.m (π.interior u ht))]
  -- The actual square gives the inverse relation more directly
  -- after rewriting the selected source inverse at positive time.
  have h0:Tendsto (a.T∘(actualProperPath π).extend) (𝓝[<] (1:ℝ))
    (𝓝[S (h a.f)] (C₂.a v:ℂ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · refine ((C₂.alo v).comp hFar).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht using (hCom t ht).symm
    · filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
      rw [Function.comp_apply,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
      exact a.L.m (π.interior ⟨t,ht.1.le,ht.2.le⟩ ht)
  obtain ⟨r,_,_,hrJ,hr,_⟩:=actual_far_boundary_both HS a
  have hFin:Tendsto (actualProperPath π).extend (𝓝[<] (1:ℝ))
      (𝓝 ((r (C₂.a v):ℂ)+(h a.e:ℂ)*Complex.I)):=by
    refine (((hr (C₂.a v)).mono_right nhdsWithin_le_nhds).comp h0).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    change a.T' (a.T ((actualProperPath π).extend t)) = (actualProperPath π).extend t
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact a.L.l _ (π.interior ⟨t,ht.1.le,ht.2.le⟩ ht)
  have hEnd:π.path 1=(r (C₂.a v):ℂ)+(h a.e:ℂ)*Complex.I:=
    tendsto_nhds_unique ((GeneralMultibrot.CanonicalActualALClassType.actual_AL_terminal_strip_limit π).mono_right nhdsWithin_le_nhds) hFin
  have hEndJ:(π.path 1).re∈a.J:=by rw [hEnd];simpa using hrJ (mem_univ (C₂.a v))
  let π':ProperIdealPath (h a.e) 0 (h a.e) univ a.J:=
    ⟨π.path,π.interior,π.start,⟨hEndJ,π.finish.2⟩⟩
  refine ⟨π',hPin,?_⟩
  intro t ht
  change C₁.T (π.path t)=ζ.path t
  rw [hPin t ht,C₁.TR _ (ζ.interior t ht)]

end GeneralMultibrot.ActualDLRealAttachment

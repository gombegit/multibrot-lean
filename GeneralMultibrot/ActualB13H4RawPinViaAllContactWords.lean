/-  The genuine same-sheet inclusion is pinned to every selected
original raw gap, including zero-start and unit-finish gaps.
Skipped actual proper same-end components retain their marked
collars; no containment assertion for the skipped path itself. -/
module
public import GeneralMultibrot.ActualB13H4OriginalOrdinaryTailInHostRing
public import GeneralMultibrot.ActualDLH4RawAnalyticMiddlePin
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualDLRoofDeckUniqueness
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4200000

theorem actual_H4_raw_pin_via_all_contact_words
    {ι κ:Type*}{Y Y' U₀ U₁ K₀ K₁:Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys Y N P h)(HT:Sys Y' N' Q k)(a:Arc P h)(b:Arc Q k)
    (B₀:RingCoordinates U₀ K₀)(B₁:RingCoordinates U₁ K₁)
    (T₀:EndTransport B₀.P (Q b.e) id B₀.h (k b.e))
    (T₁:EndTransport B₁.P (Q b.f) id B₁.h (k b.f))
    (hN₀:N' b.e=𝓝ˢ K₀)(hN₁:N' b.f=𝓝ˢ K₁)
    (hU₀:IsOpen U₀)(hU₁:IsOpen U₁)(hK₀:K₀⊆U₀)(hK₁:K₁⊆U₁)
    (hW₀:IsOpen (U₀\K₀))(hW₁:IsOpen (U₁\K₁))
    (hWY₀:U₀\K₀⊆Y')(hWY₁:U₁\K₁⊆Y')
    (hYK₀:Y'⊆K₀ᶜ)(hYK₁:Y'⊆K₁ᶜ)
    {J inc:ℂ→ℂ}(Jc:ContinuousOn J (S (h a.e)))(Jm:MapsTo J (S (h a.e)) (S (k b.e)))
    (Je:∀z∈S (h a.e),Q b.e (J z)=inc (P a.e z))
    {r₀ r₁:ℝ}(hr₀:r₀∈Ioo 0 (h a.e))(hr₁:r₁∈Ioo 0 (h a.f))
    (Jlow₀:∀z∈S r₀,J z∈T₀.T '' S B₀.h)
    (Jlow₁:∀z∈S r₁,J (a.T' z)∈(b.T'∘T₁.T) '' S B₁.h)
    (π:ProperIdealPath (h a.e) 0 (h a.e) univ a.J)
    (hJ0:∀ᶠ r in 𝓝[>] (0:ℝ),J ((actualProperPath π).extend r)∈T₀.T '' S B₀.h)
    (hJ1:∀ᶠ r in 𝓝[<] (1:ℝ),J ((actualProperPath π).extend r)∈(b.T'∘T₁.T) '' S B₁.h)
    (γ χ ω:C(I,ℂ))(χm:∀t∈Ioo (0:I) 1,χ t∈S (k b.e))
    (ωm:∀t∈Ioo (0:I) 1,ω t∈S (k b.f))(χ0:(χ 0).im=0)(ω1:(ω 1).im=0)
    (hω:∀t∈Ioo (0:I) 1,ω t=b.T (χ t))
    (hγ:∀t∈Ioo (0:I) 1,Q b.e (χ t)=inc (γ t))
    {C:Set I}(hC:IsClosed C)(h0:(0:I)∈C)(h1:(1:I)∈C)
    {s t:I}(hst:s<t)(hsContact:s∈C)(htContact:t∈C)
    (hContact₀:∀u∈C∩Iic s,0<u→inc (γ u)∈U₀\K₀)
    (hContact₁:∀u∈C∩Ici t,u<1→inc (γ u)∈U₁\K₁)
    (hOther₀:∀u∈actualContactGaps C,u.2≤s→∃β:ProperIdealPath (h a.e) 0 0 univ univ,
      ∀v∈Ioo (0:I) 1,(literalGap γ u) v=P a.e (β.path v))
    (hOther₁:∀u∈actualContactGaps C,t≤u.1→∃β:ProperIdealPath (h a.f) 0 0 univ univ,
      ∀v∈Ioo (0:I) 1,(literalGap γ u) v=P a.f (β.path v))
    (hMid:∀u∈Ioo (0:I) 1,P a.e (π.path u)=(literalGap γ (s,t)) u):
    ∀u∈Ioo (0:I) 1,J (π.path u)=(literalGap χ (s,t)) u:=by
  let I₀:=T₀.T '' S B₀.h
  let I₁:=T₁.T '' S B₁.h
  have A₀:AF Y' (𝓝ˢ K₀) (Q b.e) (k b.e):=hN₀ ▸ HT.af b.e
  have A₁:AF Y' (𝓝ˢ K₁) (Q b.f) (k b.f):=hN₁ ▸ HT.af b.f
  have hP₀:=actual_H4_original_low_in_host_ring A₀ B₀ hK₀ hU₀ hYK₀ T₀
  have hP₁:=actual_H4_original_low_in_host_ring A₁ B₁ hK₁ hU₁ hYK₁ T₁
  obtain ⟨hStart,δ₀,hδ₀,hLow₀⟩:=actual_H4_original_vertical_host_start hP₀ χ χm χ0
  obtain ⟨hFinish,δ₁,hδ₁,hLow₁⟩:=actual_H4_original_vertical_host_finish hP₁ ω ωm ω1
  have L₀e:∀z∈S B₀.h,Q b.e (T₀.T z)=B₀.P z:=T₀.c
  have L₁e:∀z∈S B₁.h,Q b.f (T₁.T z)=B₁.P z:=T₁.c
  have L₀p:∀z∈S B₀.h,∀n:ℤ,T₀.T (z+n)=T₀.T z+n:=actual_nested_lift_period_int T₀.per
  have L₁p:∀z∈S B₁.h,∀n:ℤ,T₁.T (z+n)=T₁.T z+n:=actual_nested_lift_period_int T₁.per
  have hI₀:IsOpen I₀:=by
    let u:ℂ:=(B₀.h/2:ℝ)*Complex.I
    have hu:u∈S B₀.h:=by simpa [u,S] using And.intro (half_pos B₀.chart.af.h_pos) (half_lt_self B₀.chart.af.h_pos)
    dsimp only [I₀]
    rw[←actual_whole_collar_component HT B₀.chart.af hW₀ hWY₀ T₀.d.continuousOn T₀.m L₀e u hu]
    exact ((HT.af b.e).diff.continuousOn.isOpen_inter_preimage (CanonicalQuadCore.isOpen_S _) hW₀).connectedComponentIn
  have hI₁:IsOpen I₁:=by
    let u:ℂ:=(B₁.h/2:ℝ)*Complex.I
    have hu:u∈S B₁.h:=by simpa [u,S] using And.intro (half_pos B₁.chart.af.h_pos) (half_lt_self B₁.chart.af.h_pos)
    dsimp only [I₁]
    rw[←actual_whole_collar_component HT B₁.chart.af hW₁ hWY₁ T₁.d.continuousOn T₁.m L₁e u hu]
    exact ((HT.af b.f).diff.continuousOn.isOpen_inter_preimage (CanonicalQuadCore.isOpen_S _) hW₁).connectedComponentIn
  have hγfar:∀u∈Ioo (0:I) 1,Q b.f (ω u)=inc (γ u):=by
    intro u hu
    rw[hω u hu,b.L.c _ (χm _ hu),hγ _ hu]
  have hOtherχ:∀u∈actualContactGaps C,u.2≤s→∃β:ProperIdealPath (h a.e) 0 0 univ univ,
      ∀v∈Ioo (0:I) 1,Q b.e ((literalGap χ u) v)=inc (P a.e (β.path v)):=by
    intro u hu hb
    obtain ⟨β,hβ⟩:=hOther₀ u hu hb
    refine ⟨β,fun v hv=>?_⟩
    have hp:=actual_contact_affine_mem_open hu.2.2.1 hv
    rw[←hβ v hv]
    exact hγ _ ⟨u.1.property.1.trans_lt hp.1,hp.2.trans_le u.2.property.2⟩
  have hOtherω:∀u∈actualContactGaps C,t≤u.1→∃β:ProperIdealPath (h a.f) 0 0 univ univ,
      ∀v∈Ioo (0:I) 1,Q b.f ((literalGap ω u) v)=inc (P a.f (β.path v)):=by
    intro u hu hb
    obtain ⟨β,hβ⟩:=hOther₁ u hu hb
    refine ⟨β,fun v hv=>?_⟩
    have hp:=actual_contact_affine_mem_open hu.2.2.1 hv
    rw[←hβ v hv]
    exact hγfar _ ⟨u.1.property.1.trans_lt hp.1,hp.2.trans_le u.2.property.2⟩
  have hNearTail:∀ᶠ r in 𝓝[>] (0:ℝ),(actualContactSubpath χ (s,t)).extend r∈I₀:=by
    by_cases hs:s=0
    · subst s
      exact actual_H4_raw_zero_contact_near_tail χ hst hδ₀ hLow₀
    · have hs0:0<s:=lt_of_le_of_ne s.property.1 (Ne.symm hs)
      have hs1:s<1:=hst.trans_le t.property.2
      have hS:=actual_H4_original_vertical_analytic_prefix_collar HT B₀.chart.af hW₀ hWY₀
        T₀.d.continuousOn T₀.m L₀e L₀p B₀.fibers
        (HS.af a.e) hr₀ Jc Jm Je Jlow₀ hC h0 χ χm hs0 hs1
        (fun u hu hp=>by rw[hγ _ ⟨hp,hu.2.trans_lt hs1⟩];exact hContact₀ _ hu hp)
        hStart hδ₀ hLow₀ hOtherχ s ⟨hsContact,le_rfl⟩ hs0
      exact ((actualContactSubpath χ (s,t)).continuous_extend.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds |>.eventually
        (hI₀.mem_nhds (by simpa [I₀] using hS))
  let Jfar:=b.T∘J∘a.T'
  have JfarM:MapsTo Jfar (S (h a.f)) (S (k b.f)):=b.L.m.comp (Jm.comp a.L.m')
  have JfarC:ContinuousOn Jfar (S (h a.f)):=b.L.d.continuousOn.comp
    (Jc.comp a.L.d'.continuousOn a.L.m') (Jm.comp a.L.m')
  have JfarE:∀z∈S (h a.f),Q b.f (Jfar z)=inc (P a.f z):=by
    intro z hz
    change Q b.f (b.T (J (a.T' z)))=_
    rw[b.L.c _ (Jm (a.L.m' hz)),Je _ (a.L.m' hz),a.L.symm.c _ hz]
  have JfarLow:∀z∈S r₁,Jfar z∈I₁:=by
    intro z hz
    obtain ⟨w,hw,he⟩:=Jlow₁ _ hz
    refine ⟨w,hw,?_⟩
    change T₁.T w=b.T (J (a.T' z))
    rw[←he,Function.comp_apply,b.L.r _ (T₁.m hw)]
  have hFarTail:∀ᶠ u in 𝓝[<] t,ω u∈I₁:=by
    by_cases ht:t=1
    · subst t
      exact (eventually_mem_set.mpr (Ioo_mem_nhdsLT hδ₁)).mono hLow₁
    · have ht1:t<1:=lt_of_le_of_ne t.property.2 ht
      have ht0:0<t:=s.property.1.trans_lt hst
      have hT:=actual_H4_original_vertical_analytic_suffix_collar HT B₁.chart.af hW₁ hWY₁
        T₁.d.continuousOn T₁.m L₁e L₁p B₁.fibers
        (HS.af a.f) hr₁ JfarC JfarM JfarE JfarLow hC h1 ω ωm ht0 ht1
        (fun u hu hp=>by rw[hγfar _ ⟨ht0.trans_le hu.2,hp⟩];exact hContact₁ _ hu hp)
        hFinish hδ₁ hLow₁ hOtherω t ⟨htContact,le_rfl⟩ ht1
      exact ((ω.continuous.tendsto t).mono_left nhdsWithin_le_nhds).eventually (hI₁.mem_nhds hT)
  obtain ⟨ε,hε,hLow⟩:=actual_end_transport_uniform_low T₁ (k b.f/2) (half_pos (HT.pos b.f))
  have hL₁low:∃ε>0,∀z∈S B₁.h,z.im<ε→T₁.T z∈S (k b.f/2):=
    ⟨ε,hε,fun z hz hzi=>⟨(T₁.m hz).1,hLow z hz hzi⟩⟩
  exact actual_H4_analytic_middle_pin_from_original_contact_tails HS HT a b B₀.chart.af B₁.chart.af
    hW₀ hWY₀ hW₁ hWY₁ T₀.d T₀.m L₀e L₀p B₀.fibers T₁.d T₁.m L₁e B₁.fibers hL₁low
    Jc Jm Je π hJ0 hJ1 χ ω χm hω hst hNearTail hFarTail
    (fun v hv=>by
      have hp:=actual_contact_affine_mem_open hst hv
      rw[hMid _ hv]
      exact hγ _ ⟨s.property.1.trans_lt hp.1,hp.2.trans_le t.property.2⟩)

end GeneralMultibrot.ActualNormalizedFilledEnd

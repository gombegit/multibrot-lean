/- Local scalar multiplicities for genuinely shrinking physical
projector charts. Two different frame charts need only identify their
literal residuals on a third common connected physical restriction;
they need not share the same source/target Banach spaces. -/
module
public import GeneralMultibrot.ActualPrimitiveOverlapAnalyticKernel

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualPrimitiveNestedResidualOverlapUnit
namespace GeneralMultibrot.ActualPrimitiveSharedRestrictedResidualUnit
set_option autoImplicit false
set_option maxHeartbeats 5500000
variable {F G H:Type*}
  [NormedAddCommGroup F][NormedSpace ℂ F]
  [NormedAddCommGroup G][NormedSpace ℂ G]
  [NormedAddCommGroup H][NormedSpace ℂ H]

/-- Injective literal restriction preserves the vanishing order of
an analytic vector germ, even though its inverse need not be bounded. -/
theorem actual_injective_restricted_order {c:ℂ}{B:ℂ→F}
    (hB:AnalyticAt ℂ B c)(ν:F→L[ℂ]G)(hν:Injective ν)
    (hNon:¬∀ᶠ t in 𝓝 c,B t=0):
    analyticOrderAt (ν∘B) c=analyticOrderAt B c:=by
  have hn:analyticOrderAt B c≠⊤:=fun he=>hNon (analyticOrderAt_eq_top.1 he)
  obtain ⟨W,hW,hW0,hFac⟩:=hB.analyticOrderAt_ne_top.1 hn
  have hW'0:ν (W c)≠0:=fun he=>hW0 (hν (he.trans (map_zero ν).symm))
  have hνB:AnalyticAt ℂ (ν∘B) c:=(ν.analyticAt _).comp hB
  rw[←Nat.cast_analyticOrderNatAt hn,hνB.analyticOrderAt_eq_natCast]
  refine ⟨ν∘W,(ν.analyticAt _).comp hW,hW'0,?_⟩
  filter_upwards[hFac] with t ht
  change ν (B t)=(t-c)^(analyticOrderNatAt B c)•ν (W t)
  rw[ht,map_smul]

/-- For an actual shrinking projector chord `U−V`, the scalar from
the rank-one derivative on the subsequent smaller output captures the
full analytic order. The exact chord identity replaces a fictitious
same-space idempotent. -/
theorem actual_shrinking_chord_scalar_order {c:ℂ}{p:F}
    {U V:ℂ→F}(hU:AnalyticAt ℂ U c)(hV:AnalyticAt ℂ V c)
    (hU0:U c=p)(hV0:V c=p)
    {R:F→G}(hR:AnalyticAt ℂ R p)(σ:F→L[ℂ]G)(hσ:Injective σ)
    {α:F→L[ℂ]ℂ}{w:G}(hRank:fderiv ℂ R p=α.smulRight w)
    (hChord:∀ᶠ t in 𝓝 c,R (U t)-R (V t)=σ (U t-V t))
    (hNon:¬∀ᶠ t in 𝓝 c,U t-V t=0):
    analyticOrderAt (fun t=>α (U t-V t)) c=analyticOrderAt (fun t=>U t-V t) c:=by
  let B:ℂ→F:=fun t=>U t-V t
  have hB:AnalyticAt ℂ B c:=hU.sub hV
  have hn:analyticOrderAt B c≠⊤:=fun he=>hNon (analyticOrderAt_eq_top.1 he)
  obtain ⟨W,hW,hW0,hFac⟩:=hB.analyticOrderAt_ne_top.1 hn
  have hUt:Tendsto U (𝓝 c) (𝓝 p):=hU0 ▸ hU.continuousAt.tendsto
  have hVt:Tendsto V (𝓝 c) (𝓝 p):=hV0 ▸ hV.continuousAt.tendsto
  have hLead:=actual_chord_leading_derivative hR hUt hVt hW.continuousAt hFac hChord
  rw[hRank] at hLead
  have hα:α (W c)≠0:=by
    intro he
    change α (W c)•w=σ (W c) at hLead
    rw[he,zero_smul] at hLead
    exact hW0 (hσ (hLead.symm.trans (map_zero σ).symm))
  have hSc:AnalyticAt ℂ (α∘B) c:=(α.analyticAt _).comp hB
  change analyticOrderAt (α∘B) c=analyticOrderAt B c
  rw[←Nat.cast_analyticOrderNatAt hn,hSc.analyticOrderAt_eq_natCast]
  refine ⟨α∘W,(α.analyticAt _).comp hW,hα,?_⟩
  filter_upwards[hFac] with t ht
  change α (B t)=(t-c)^(analyticOrderNatAt B c)•α (W t)
  rw[ht,map_smul]

/-- Equal finite analytic orders imply a nonvanishing analytic unit
on the same physical parameter germ. -/
theorem actual_equal_order_scalar_unit {c:ℂ}{f g:ℂ→ℂ}
    (hf:AnalyticAt ℂ f c)(hg:AnalyticAt ℂ g c)
    (hfN:analyticOrderAt f c≠⊤)(hfg:analyticOrderAt f c=analyticOrderAt g c):
    ∃u:ℂ→ℂ,AnalyticAt ℂ u c∧u c≠0∧g=ᶠ[𝓝 c] fun t=>u t*f t:=by
  have hgN:analyticOrderAt g c≠⊤:=hfg ▸ hfN
  obtain ⟨F,hF,hF0,hFfac⟩:=hf.analyticOrderAt_ne_top.1 hfN
  obtain ⟨G,hG,hG0,hGfac⟩:=hg.analyticOrderAt_ne_top.1 hgN
  have hn:analyticOrderNatAt g c=analyticOrderNatAt f c:=by rw[analyticOrderNatAt,analyticOrderNatAt,←hfg]
  let u:ℂ→ℂ:=fun t=>G t/F t
  refine ⟨u,hG.div hF hF0,div_ne_zero hG0 hF0,?_⟩
  filter_upwards[hFfac,hGfac,hF.continuousAt.eventually_ne hF0] with t h1 h2 hne
  rw[h1,h2,hn]
  simp only[smul_eq_mul]
  dsimp[u]
  field_simp

variable {F':Type*}[NormedAddCommGroup F'][NormedSpace ℂ F']
variable {G':Type*}[NormedAddCommGroup G'][NormedSpace ℂ G']

/-- Cross-frame local order invariance from actual common output
restriction, with no assumption of a common input chart or transverse
parameter curve. In particular any high parameter tangency survives. -/
theorem actual_cross_frame_scalar_overlap_unit {c:ℂ}{p:F}{p':F'}
    {U V:ℂ→F}(hU:AnalyticAt ℂ U c)(hV:AnalyticAt ℂ V c)
    (hU0:U c=p)(hV0:V c=p)
    {U' V':ℂ→F'}(hU':AnalyticAt ℂ U' c)(hV':AnalyticAt ℂ V' c)
    (hU'0:U' c=p')(hV'0:V' c=p')
    {R:F→G}(hR:AnalyticAt ℂ R p)(σ:F→L[ℂ]G)(hσ:Injective σ)
    {α:F→L[ℂ]ℂ}{w:G}(hRank:fderiv ℂ R p=α.smulRight w)
    (hChord:∀ᶠ t in 𝓝 c,R (U t)-R (V t)=σ (U t-V t))
    {R':F'→G'}(hR':AnalyticAt ℂ R' p')(σ':F'→L[ℂ]G')(hσ':Injective σ')
    {α':F'→L[ℂ]ℂ}{w':G'}(hRank':fderiv ℂ R' p'=α'.smulRight w')
    (hChord':∀ᶠ t in 𝓝 c,R' (U' t)-R' (V' t)=σ' (U' t-V' t))
    (ν:F→L[ℂ]H)(ν':F'→L[ℂ]H)(hν:Injective ν)(hν':Injective ν')
    (hCommon:∀ᶠ t in 𝓝 c,ν (U t-V t)=ν' (U' t-V' t))
    (hNon:¬∀ᶠ t in 𝓝 c,U t-V t=0):
    ∃u:ℂ→ℂ,AnalyticAt ℂ u c∧u c≠0∧
      (∀ᶠ t in 𝓝 c,α' (U' t-V' t)=u t*α (U t-V t)):=by
  let B:ℂ→F:=fun t=>U t-V t
  let B':ℂ→F':=fun t=>U' t-V' t
  have hB:AnalyticAt ℂ B c:=hU.sub hV
  have hB':AnalyticAt ℂ B' c:=hU'.sub hV'
  have hNon':¬∀ᶠ t in 𝓝 c,B' t=0:=by
    intro he;apply hNon
    filter_upwards[hCommon,he] with t ht hzero
    apply hν
    rw[ht,show U' t-V' t=0 from hzero,map_zero,map_zero]
  have hO:=actual_injective_restricted_order hB ν hν hNon
  have hO':=actual_injective_restricted_order hB' ν' hν' hNon'
  have hCommonOrder:analyticOrderAt (ν∘B) c=analyticOrderAt (ν'∘B') c:=
    analyticOrderAt_congr hCommon
  have hEq:analyticOrderAt B c=analyticOrderAt B' c:=hO.symm.trans (hCommonOrder.trans hO')
  have hOSc:=actual_shrinking_chord_scalar_order hU hV hU0 hV0 hR σ hσ hRank hChord hNon
  have hOSc':=actual_shrinking_chord_scalar_order hU' hV' hU'0 hV'0 hR' σ' hσ' hRank' hChord' hNon'
  apply actual_equal_order_scalar_unit ((α.analyticAt _).comp hB) ((α'.analyticAt _).comp hB')
  · intro he;apply hNon
    exact analyticOrderAt_eq_top.1 (hOSc.symm.trans he)
  · exact hOSc.trans (hEq.trans hOSc'.symm)

end GeneralMultibrot.ActualPrimitiveSharedRestrictedResidualUnit

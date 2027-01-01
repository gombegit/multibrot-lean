/- Exact common canonical target reference lower mark from the
fixed actual Fat context and the SAME selected target H1 star.
The short and long physical target reference paths can differ;
their old sector, old contact and exact beta lift are fixed. -/
module
public import GeneralMultibrot.ActualDLH4CommonOriginalBetaComponent
@[expose] public section
open Set Filter Topology Function Complex Bornology unitInterval
open GeneralMultibrot
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment

theorem actual_H4_literal_common_target_lower {d p q:ℕ}{hd:2≤d}{c a:ℂ}
    (C:Context d p q hd c a)(R:RaySector hd a)
    {B U:Set ℂ}(hBc:IsCompact B)(hBC:B⊆C.K)
    (hU:IsOpen U)(hUb:IsBounded U)(hUf:IsPreconnected Uᶜ)(hCU:C.K⊆U)
    (hOld:C.H.symm R.x∈B)(hDis:Disjoint (C.H ''B) R.reg)
    {β:ℂ}(hβK:β∈filledJuliaSet d a)(hβR:β∈R.reg)
    (Λ₀ Λ₁:Path (C.H.symm R.x) (C.H.symm β))
    (hΛ₀:∀t:I,0<t→Λ₀ t∈(C.H.symm ''R.reg)∩U)
    (hΛ₁:∀t:I,0<t→Λ₁ t∈(C.H.symm ''R.reg)∩U)
    (A:RingCoordinates U B)(RA:ReflectedOrdinaryEnd A.theta A.P A.h)
    {κ:Type*}{Y:Set ℂ}{M:κ→Filter ℂ}{Q:κ→ℂ→ℂ}{k:κ→ℝ}
    (HT:Sys Y M Q k)(b:Arc Q k)
    {rho:ℂ→ℂ}(E:EndTransport (Q b.e) A.P rho (k b.e) A.h)
    (ζ₀ ζ₁:ProperIdealPath (k b.e) 0 (k b.e) univ b.J)
    (hP₀:∀t:I,0<t→ rho (Q b.e (ζ₀.path (H4half t)))=Λ₀ t)
    (hP₁:∀t:I,0<t→ rho (Q b.e (ζ₁.path (H4half t)))=Λ₁ t)
    (hβpin:ζ₀.path (H4half 1)=ζ₁.path (H4half 1)):
    (ζ₀.path 0).re=(ζ₁.path 0).re:=by
  obtain ⟨D,hp,hβD,hD₀,hD₁⟩:=actual_H4_common_original_beta_component C R
    hBc hBC hU hUb hUf hCU hOld hDis hβK hβR Λ₀ Λ₁ hΛ₀ hΛ₁
  let Γ₀:Path D.p (C.H.symm β):=Λ₀.cast hp rfl
  let Γ₁:Path D.p (C.H.symm β):=Λ₁.cast hp rfl
  exact actual_H4_common_canonical_target_reference_mark HT b hU hBc A RA D E ζ₀ ζ₁
    hβD Γ₀ Γ₁ hD₀ hD₁ hP₀ hP₁ hβpin

end GeneralMultibrot.ActualDLRealAttachment

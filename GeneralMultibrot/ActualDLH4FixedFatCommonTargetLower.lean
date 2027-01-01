/- The two literal target reference halves attached to the SAME
original fixed Fat base and common star pin have one exact
canonical real old reference mark u₀, even if their physical
paths and local native calibration differ. -/
module
public import GeneralMultibrot.ActualDLH4LiteralCommonTargetLower
public import GeneralMultibrot.ActualDLH4FatModelFullInverse
@[expose] public section
noncomputable section
open Set Function Filter Topology Complex unitInterval
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualDLContextFatBundle GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualALMeasuredSelection (OriginalFatStagePacket)
open GeneralMultibrot.ActualGRLocalReturnShrink (MarkedReturnData)
namespace GeneralMultibrot.ActualDLRealAttachment
set_option autoImplicit false

theorem actual_H4_fixed_fat_common_target_lower
    {d p q s:ℕ}{hd:2≤d}{c:ℂ}
    {O:MarkedReturnData d p c}{N:MarkedReturnData d (p*q) c}
    (F:OriginalFatStagePacket (hd:=hd) O N)(k₀:Fin p)(hq:2≤q)
    {E:Set ℂ}{z:ℂ}(hE:E=connectedComponentIn (((criticalIter d c)^[p*s])⁻¹'actualFlower N.L k₀) z)
    (hBase:actualFlower N.L k₀⊆E)(hBc:IsCompact (actualFlower N.L k₀))
    (hBp:IsPreconnected (actualFlower N.L k₀))(hBn:(actualFlower N.L k₀).Nonempty)
    {U:Set ℂ}(hU:IsOpen U)(hUb:Bornology.IsBounded U)(hUf:IsPreconnected Uᶜ)(hCU:(F.C k₀).K⊆U)
    (Λ₀ Λ₁:Path ((F.C k₀).H.symm ((F.fat k₀).V 1).x) ((F.C k₀).H.symm F.β))
    (hΛ₀:∀t:I,0<t→Λ₀ t∈(F.C k₀).H.symm '' ((F.fat k₀).V 1).reg∩U)
    (hΛ₁:∀t:I,0<t→Λ₁ t∈(F.C k₀).H.symm '' ((F.fat k₀).V 1).reg∩U)
    (A:RingCoordinates U (actualFlower N.L k₀))(RA:ReflectedOrdinaryEnd A.theta A.P A.h)
    {κ:Type*}{Y:Set ℂ}{M:κ→Filter ℂ}{Q:κ→ℂ→ℂ}{k:κ→ℝ}
    (HT:Sys Y M Q k)(b:Arc Q k)
    {ρ:ℂ→ℂ}(E₀:EndTransport (Q b.e) A.P ρ (k b.e) A.h)
    (ζ₀ ζ₁:ProperIdealPath (k b.e) 0 (k b.e) univ b.J)
    (hP₀:∀t:I,0<t→ρ (Q b.e (ζ₀.path (H4half t)))=Λ₀ t)
    (hP₁:∀t:I,0<t→ρ (Q b.e (ζ₁.path (H4half t)))=Λ₁ t)
    (hβpin:ζ₀.path (H4half 1)=ζ₁.path (H4half 1)):
    (ζ₀.path 0).re=(ζ₁.path 0).re:=by
  let C:=F.C k₀
  let Fat:=F.fat k₀
  let B:=actualFlower N.L k₀
  have hImg:C.H ''B=⋃r:Fin q,(criticalIter d F.a)^[r.val] ''littleFill F.L.L:=by
    simpa only [(F.ctx k₀).2.2.2] using Fat.bushImage
  have hDis:Disjoint (C.H ''B) (Fat.V 1).reg:=hImg.symm ▸ Fat.firstDisjoint
  have hOld:C.H.symm (Fat.V 1).x∈B:=by
    obtain ⟨w,hw,he⟩:=(hImg.symm ▸ Fat.firstMem)
    rw [←he,C.H.symm_apply_apply]
    exact hw
  obtain ⟨hEP,hBP,_,_,_⟩:=GeneralMultibrot.ActualALMeasuredSelection.actual_H4_fat_model_full_inverse F k₀ hq hE hBase hBc hBp hBn
  have hβ:F.β∈filledJuliaSet d F.a:=periodicPoint_bounded_orbit ⟨one_pos,F.βfix⟩
  exact actual_H4_literal_common_target_lower C (Fat.V 1) hBc hBP hU hUb hUf hCU hOld hDis
    hβ (Fat.βmem 1) Λ₀ Λ₁ hΛ₀ hΛ₁ A RA HT b E₀ ζ₀ ζ₁ hP₀ hP₁ hβpin

end GeneralMultibrot.ActualDLRealAttachment

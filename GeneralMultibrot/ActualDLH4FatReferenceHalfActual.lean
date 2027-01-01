/- Build the actual physical matched near or far β half directly
from the SAME selected Fat phase and full Ephys component.
The periodic divider supplies its own genuine local regular
inverse section. No independent inverse branch or star
reference path is assumed. Source-only. -/
module
public import GeneralMultibrot.ActualDLH4ContextJordanHalfPairSimple
public import GeneralMultibrot.ActualDLH4FixedPeriodicPhysicalSection
public import GeneralMultibrot.ActualDLH4FatModelFullInverse
@[expose] public section
open Set Function Filter Topology Complex unitInterval
open GeneralMultibrot GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualDLPhysicalMarkContext
open GeneralMultibrot.ActualDLContextFatBundle GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualDLContextFiniteConjugacy
noncomputable section
open GeneralMultibrot.ActualPhaseAFlowerGrowth (actualFlower)
open GeneralMultibrot.PolynomialCovering (criticalValueSet)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 4400000

theorem actual_H4_fat_reference_half_actual
    {d p q s:ℕ}{hd:2≤d}{c:ℂ}(hp:0<p)(hq:2≤q)(hs:0<s)(hc:c∈RepellingInfinite d)
    {O:MarkedReturnData d p c}{N:MarkedReturnData d (p*q) c}
    (F:OriginalFatStagePacket (hd:=hd) O N)(k:Fin p)
    {Ephys:Set ℂ}{y:ℂ}
    (hE:Ephys=connectedComponentIn (((criticalIter d c)^[p*s])⁻¹'actualFlower N.L k) y)
    (hBase:actualFlower N.L k⊆Ephys)(hBc:IsCompact (actualFlower N.L k))
    (hBp:IsPreconnected (actualFlower N.L k))(hBn:(actualFlower N.L k).Nonempty)
    {Ω W:Set ℂ}(hΩ:TauCeti.IsJordanDomain Ω)(hW:IsOpen W)
    (hCW:(F.C k).K⊆W)
    (hHost:(F.C k).K\{(F.C k).H.symm F.β}⊆Ω)
    (hFr:(F.C k).H.symm F.β∈frontier Ω)
    (hβOut:(F.C k).H.symm F.β∉actualFlower N.L k):
    ∃Γ:Path ((F.C k).H.symm ((F.fat k).V (s+1)).x) ((F.C k).H.symm F.β),
      ∃Λ:Path ((F.C k).H.symm ((F.fat k).V 1).x) ((F.C k).H.symm F.β),
      (∀t:I,((criticalIter d c)^[p*s]) (Γ t)=Λ t)∧
      (∀t∈Ioo (0:I) 1,Λ t∈Ω\actualFlower N.L k)∧
      (∀t∈Ioo (0:I) 1,Γ t ∉Ephys)∧
      (∀t:I,0<t→Γ t∈W∧Λ t∈W)∧
      (∀t:I,0<t→Γ t∈(F.C k).H.symm '' ((F.fat k).V 1).reg∧
        Λ t∈(F.C k).H.symm '' ((F.fat k).V 1).reg)∧
      InjOn Γ (Icc (0:I) ⟨1/8,by norm_num,by norm_num⟩)∧
      InjOn Λ (Icc (0:I) ⟨1/8,by norm_num,by norm_num⟩):=by
  let C:=F.C k
  let Fat:=F.fat k
  let β:=C.H.symm F.β
  let B:=actualFlower N.L k
  let g:=criticalIter d F.a
  have hβ:F.β∈filledJuliaSet d F.a:=periodicPoint_bounded_orbit ⟨one_pos,F.βfix⟩
  have hβK:β∈C.K:=by
    obtain ⟨z,hz,he⟩:=(C.Himg.symm ▸ hβ:F.β∈C.H ''C.K)
    dsimp[β];rwa [←he,C.H.symm_apply_apply]
  obtain ⟨hEP,hBP,hImg,hInv,hConj⟩:=actual_H4_fat_model_full_inverse F k hq hE hBase hBc hBp hBn
  obtain ⟨Wc,_,hKc,hComm⟩:=actual_context_finite_conjugacy C s
  have hFix:((criticalIter d c)^[p*s]) β=β:=C.H.injective (by
    rw [iterate_mul,hComm β (hKc hβK) s le_rfl]
    have hb:C.H β=F.β:=C.H.apply_symm_apply _
    rw [hb,Function.iterate_fixed F.βfix])
  obtain ⟨hX,hY,hCov,Z,hZo,hZY,hZc,hβZ,l,hlc,hlm,hlF,hlβ⟩:=
    actual_H4_fixed_period_physical_section hd hc (Nat.mul_pos hp hs) hFix
  have hMW:C.H.symm ''(closure (Fat.V 1).reg∩filledJuliaSet d F.a)⊆W:=by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,hw,he⟩:=(C.Himg.symm ▸ hz.2 : z∈C.H '' C.K)
    rw [←he,C.H.symm_apply_apply]
    exact hCW hw
  have hα:Fat.α=F.α:=by rw [Fat.αId,(F.ctx k).2.1,(F.ctx k).2.2.1,F.αeq]
  have hβne:(Fat.V 0).x≠F.β:=by rw [Fat.Vzero,hα];exact F.βneq.symm
  have hEret:MapsTo ((criticalIter d c)^[p])^[s] Ephys B:=by
    rw [←iterate_mul,hE]
    exact connectedComponentIn_subset _ _
  let Y:=(criticalValueSet d c (p*s))ᶜ
  let X:=((criticalIter d c)^[p*s])⁻¹'Y
  have hFM:MapsTo ((criticalIter d c)^[p])^[s] X Y:=by rw [←iterate_mul];exact fun _ hz=>hz
  have hCov':IsCoveringMap hFM.restrict:=by
    have hTr : ∀ (f:ℂ→ℂ) (hf:MapsTo f X Y), f=(criticalIter d c)^[p*s] → IsCoveringMap hf.restrict := by
      intro f hf he
      subst f
      exact hCov
    exact hTr _ hFM (iterate_mul _ _ _).symm
  have hlF':∀z∈Z,((criticalIter d c)^[p])^[s] (l z)=z:=by rw [←iterate_mul];exact hlF
  obtain ⟨Γ,Λ,hRet,hΛ,hΓ,hW',hV,hInj,hInj'⟩:=
    actual_H4_beta_host_pair_jordan_simple C s Fat.V Fat.neg Fat.pos Fat.angleA Fat.angleB Fat.step
      F.βfix F.βray Fat.βmem hβne Fat.notCritical Fat.noCritical (Fat.openNested (s+1) (by omega))
      hΩ hW hMW hHost hFr hBc hBP hβOut hX hZo hZY hZc hFM hCov' hlc hlm hlF' hβZ hlβ hEret
  exact ⟨Γ,Λ,by simpa only [iterate_mul] using hRet,hΛ,
    fun t ht=>(hΓ t ht).2,hW',hV,hInj,hInj'⟩

end GeneralMultibrot.ActualALMeasuredSelection

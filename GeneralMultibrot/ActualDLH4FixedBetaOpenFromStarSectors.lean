/- Correct actual inclusion selection: the source inflated endpoint
need not belong to the old hole. The OLD inclusion reference is an
OPEN path, not an alleged proper old path. Pin at the genuine regular
β, then propagate each open half in its whole original host. -/
module
public import GeneralMultibrot.ActualDLH4ReferenceAnalyticInclusion
public import GeneralMultibrot.ActualDLH4FixedBetaOpenInclusion
public import GeneralMultibrot.ActualDLWholeCollarDeck
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
open GeneralMultibrot.CanonicalActualALCoverPinning
namespace GeneralMultibrot.ActualDLRealAttachment
local notation "Ipar"=>Ioo (0:ℝ) 1

/-- Native inclusion lift through the exact physical common β of
the selected positive-return source path. Unlike a target proper
reference assumption, no endpoint of the inclusion is asserted
to lie on the old hole. -/
theorem actual_H4_fixed_beta_open_analytic_reference_whole_lows
    {ι κ:Type*}{Y Y' W₀ W₁ Δ:Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys Y N P h)(HT:Sys Y' N' Q k)(a:Arc P h)(b:Arc Q k){inc:ℂ→ℂ}(incd:DifferentiableOn ℂ inc Y)(incm:MapsTo inc Y Y')
    {F:ℂ→ℂ}(C:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))
    {P₀ P₁ L₀ L₁ L:ℂ→ℂ}{h₀ h₁:ℝ}{N₀ N₁:Filter ℂ}
    (A₀:AF W₀ N₀ P₀ h₀)(A₁:AF W₁ N₁ P₁ h₁)
    (hW₀:IsOpen W₀)(hW₁:IsOpen W₁)(hWY₀:W₀⊆Y')(hWY₁:W₁⊆Y')
    (L₀d:DifferentiableOn ℂ L₀ (S h₀))(L₀m:MapsTo L₀ (S h₀) (S (k b.e)))
    (L₀e:∀z∈S h₀,Q b.e (L₀ z)=P₀ z)
    (L₁d:DifferentiableOn ℂ L₁ (S h₁))(L₁m:MapsTo L₁ (S h₁) (S (k b.f)))
    (L₁e:∀z∈S h₁,Q b.f (L₁ z)=P₁ z)
    (Lc:ContinuousOn L Δ)(Lm:MapsTo L Δ (S (k b.e)))(Le:∀z∈Δ,Q b.e (L z)=z)
    (π:ProperIdealPath (h a.e) 0 (h a.e) univ a.J)
    {s tβ t:ℝ}(hs:0<s)(hsβ:s<tβ)(hβt:tβ<t)(ht:t<1)
    (hLocal:∀r∈Icc s t,inc (P a.e ((actualProperPath π).extend r))∈Δ)
    (hAmber:L (inc (P a.e ((actualProperPath π).extend tβ)))=C.T ((actualProperPath π).extend tβ))
    (hNear:∀r∈Ioo (0:ℝ) tβ,inc (P a.e ((actualProperPath π).extend r))∈W₀)
    (hFar:∀r∈Ioo tβ (1:ℝ),inc (P a.e ((actualProperPath π).extend r))∈W₁)
    (hAnchor₀:L (inc (P a.e ((actualProperPath π).extend s)))∈L₀ '' S h₀)
    (hAnchor₁:L (inc (P a.e ((actualProperPath π).extend t)))∈(b.T'∘ L₁) '' S h₁)
    {r₀ r₁:ℝ}(hr₀:r₀∈Ioo 0 (h a.e))(hr₁:r₁∈Ioo 0 (h a.f))
    (hP₀:∀z∈S r₀,inc (P a.e z)∈W₀)(hP₁:∀z∈S r₁,inc (P a.f z)∈W₁):
    ∃J:ℂ→ℂ,DifferentiableOn ℂ J (S (h a.e))∧MapsTo J (S (h a.e)) (S (k b.e))∧
      (∀z∈S (h a.e),Q b.e (J z)=inc (P a.e z))∧
      J ((actualProperPath π).extend tβ)=C.T ((actualProperPath π).extend tβ)∧
      (∀r∈Ioo (0:ℝ) tβ,J ((actualProperPath π).extend r)∈L₀ '' S h₀)∧
      (∀r∈Ioo tβ (1:ℝ),J ((actualProperPath π).extend r)∈(b.T'∘ L₁) '' S h₁)∧
      (∀z∈S r₀,J z∈L₀ '' S h₀)∧
      (∀z∈S r₁,J (a.T' z)∈(b.T'∘ L₁) '' S h₁)∧
      ∀α:ProperIdealPath (h a.e) 0 (h a.e) univ a.J,
        (∀ᶠ r in 𝓝[>] (0:ℝ),J ((actualProperPath α).extend r)∈L₀ '' S h₀)∧
        (∀ᶠ r in 𝓝[<] (1:ℝ),J ((actualProperPath α).extend r)∈(b.T'∘ L₁) '' S h₁):=by
  let ζ:ℝ→ℂ:=(actualProperPath π).extend
  obtain ⟨_,ζc,ζm,_,_⟩:=actual_H4_proper_marked_limits HS a π
  have hI:Icc s t⊆Ipar:=fun _ hr=>⟨hs.trans_le hr.1,hr.2.trans_lt ht⟩
  have hβ:tβ∈Ipar:=hI ⟨hsβ.le,hβt.le⟩
  have hβΔ:inc (P a.e (ζ tβ))∈Δ:=hLocal _ ⟨hsβ.le,hβt.le⟩
  have hβRel:Q b.e (C.T (ζ tβ))=inc (P a.e (ζ tβ)):=by rw [←hAmber,Le _ hβΔ]
  obtain ⟨J,Jd,Jm,Je,hJβ⟩:=(HT.af b.e).lift (S (h a.e)) (isOpen_S _) (convex_S _)
    (inc∘P a.e) (incd.comp (HS.af a.e).diff (HS.af a.e).maps) (incm.comp (HS.af a.e).maps)
    (ζ tβ) (ζm hβ) (C.T (ζ tβ)) (C.Tm (ζm hβ)) hβRel
  let χ:ℝ→ℂ:=J∘ζ
  have χc:ContinuousOn χ Ipar:=Jd.continuousOn.comp ζc ζm
  have χm:MapsTo χ Ipar (S (k b.e)):=Jm.comp ζm
  have hχ(t:ℝ)(ht:t∈Ipar):Q b.e (χ t)=inc (P a.e (ζ t)):=Je _ (ζm ht)
  let lref:ℝ→ℂ:=L∘inc∘P a.e∘ζ
  have hLambdaArgc:ContinuousOn lref (Icc s t):=Lc.comp
    ((incd.continuousOn.comp (HS.af a.e).diff.continuousOn (HS.af a.e).maps).comp (ζc.mono hI) (ζm.mono_left hI)) hLocal
  have hEq:∀r∈Icc s t,χ r=lref r:=(HT.af b.e).uniq isPreconnected_Icc
    (χc.mono hI) hLambdaArgc (χm.mono_left hI)
    (fun r hr=>(hχ _ (hI hr)).trans (Le _ (hLocal _ hr)).symm)
    ⟨hsβ.le,hβt.le⟩ (hJβ.trans hAmber.symm)
  have hSub₀:Ioo (0:ℝ) tβ⊆Ipar:=fun _ hr=>⟨hr.1,hr.2.trans (hβt.trans ht)⟩
  have hSub₁:Ioo tβ (1:ℝ)⊆Ipar:=fun _ hr=>⟨(hs.trans hsβ).trans hr.1,hr.2⟩
  have hOld₀:∀r∈Ioo (0:ℝ) tβ,χ r∈L₀ '' S h₀:=
    actual_H4_open_half_stays_in_collar HT A₀ hW₀ hWY₀ L₀d.continuousOn L₀m L₀e
      isPreconnected_Ioo (χc.mono hSub₀) (χm.mono_left hSub₀)
      (fun r hr=>(hχ _ (hSub₀ hr)).symm ▸ (hNear _ hr))
      ⟨hs,hsβ⟩ ((hEq s ⟨le_rfl,hsβ.le.trans hβt.le⟩).symm ▸ hAnchor₀)
  let Lfar:=b.T'∘ L₁
  have Lfarc:ContinuousOn Lfar (S h₁):=b.L.d'.continuousOn.comp L₁d.continuousOn L₁m
  have Lfarm:MapsTo Lfar (S h₁) (S (k b.e)):=b.L.m'.comp L₁m
  have Lfare:∀z∈S h₁,Q b.e (Lfar z)=P₁ z:=by
    intro z hz
    change Q b.e (b.T' (L₁ z))=P₁ z
    rw [b.L.symm.c _ (L₁m hz),L₁e _ hz]
  have hOld₁:∀r∈Ioo tβ (1:ℝ),χ r∈Lfar '' S h₁:=
    actual_H4_open_half_stays_in_collar HT A₁ hW₁ hWY₁ Lfarc Lfarm Lfare
      isPreconnected_Ioo (χc.mono hSub₁) (χm.mono_left hSub₁)
      (fun r hr=>(hχ _ (hSub₁ hr)).symm ▸ hFar _ hr)
      ⟨hβt,ht⟩ ((hEq t ⟨hsβ.le.trans hβt.le,le_rfl⟩).symm ▸ hAnchor₁)
  have hEv₀:∀ᶠ r in 𝓝[>] (0:ℝ),χ r∈L₀ '' S h₀:=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT (hs.trans hsβ)) hOld₀
  have hEv₁:∀ᶠ r in 𝓝[<] (1:ℝ),χ r∈Lfar '' S h₁:=
    Filter.eventually_of_mem (Ioo_mem_nhdsLT (hβt.trans ht)) hOld₁
  obtain ⟨J',J'd,J'm,J'e,hRef,hLow₀,hLow₁,hAll⟩:=actual_H4_common_analytic_inclusion_from_reference HS HT a b incd incm
    A₀ A₁ hW₀ hW₁ hWY₀ hWY₁ L₀d L₀m L₀e L₁d L₁m L₁e hr₀ hr₁ hP₀ hP₁ π
    χc χm hχ hEv₀ hEv₁
  exact ⟨J',J'd,J'm,J'e,(hRef _ hβ).trans hJβ,
    fun r hr=>(hRef _ (hSub₀ hr)).symm ▸ hOld₀ _ hr,
    fun r hr=>(hRef _ (hSub₁ hr)).symm ▸ hOld₁ _ hr,hLow₀,hLow₁,hAll⟩

theorem actual_H4_fixed_beta_open_reference_from_star_sectors
    {ι κ:Type*}{Y Y' W₀ W₁ Δ:Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys Y N P h)(HT:Sys Y' N' Q k)(a:Arc P h)(b:Arc Q k){inc:ℂ→ℂ}(incd:DifferentiableOn ℂ inc Y)(incm:MapsTo inc Y Y')
    {F:ℂ→ℂ}(C:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))
    {P₀ P₁ L₀ L₁ L:ℂ→ℂ}{h₀ h₁:ℝ}{N₀ N₁:Filter ℂ}
    (A₀:AF W₀ N₀ P₀ h₀)(A₁:AF W₁ N₁ P₁ h₁)
    (hW₀:IsOpen W₀)(hW₁:IsOpen W₁)(hWY₀:W₀⊆Y')(hWY₁:W₁⊆Y')
    (L₀d:DifferentiableOn ℂ L₀ (S h₀))(L₀m:MapsTo L₀ (S h₀) (S (k b.e)))
    (L₀e:∀z∈S h₀,Q b.e (L₀ z)=P₀ z)
    (L₁d:DifferentiableOn ℂ L₁ (S h₁))(L₁m:MapsTo L₁ (S h₁) (S (k b.f)))
    (L₁e:∀z∈S h₁,Q b.f (L₁ z)=P₁ z)
    (Lc:ContinuousOn L Δ)(Lm:MapsTo L Δ (S (k b.e)))(Le:∀z∈Δ,Q b.e (L z)=z)
    (π:ProperIdealPath (h a.e) 0 (h a.e) univ a.J)
    {tβ:ℝ}(hβI:tβ∈Ipar)(hΔ:IsOpen Δ)
    (hβΔ:inc (P a.e ((actualProperPath π).extend tβ))∈Δ)
    (hAmber:L (inc (P a.e ((actualProperPath π).extend tβ)))=C.T ((actualProperPath π).extend tβ))
    (hNear:∀r∈Ioo (0:ℝ) tβ,inc (P a.e ((actualProperPath π).extend r))∈W₀)
    (hFar:∀r∈Ioo tβ (1:ℝ),inc (P a.e ((actualProperPath π).extend r))∈W₁)
    (hSector₀:∀z∈Δ∩W₀,L z∈L₀ '' S h₀)
    (hSector₁:∀z∈Δ∩W₁,L z∈(b.T'∘ L₁) '' S h₁)
    {r₀ r₁:ℝ}(hr₀:r₀∈Ioo 0 (h a.e))(hr₁:r₁∈Ioo 0 (h a.f))
    (hP₀:∀z∈S r₀,inc (P a.e z)∈W₀)(hP₁:∀z∈S r₁,inc (P a.f z)∈W₁):
    ∃J:ℂ→ℂ,DifferentiableOn ℂ J (S (h a.e))∧MapsTo J (S (h a.e)) (S (k b.e))∧
      (∀z∈S (h a.e),Q b.e (J z)=inc (P a.e z))∧
      J ((actualProperPath π).extend tβ)=C.T ((actualProperPath π).extend tβ)∧
      (∀r∈Ioo (0:ℝ) tβ,J ((actualProperPath π).extend r)∈L₀ '' S h₀)∧
      (∀r∈Ioo tβ (1:ℝ),J ((actualProperPath π).extend r)∈(b.T'∘ L₁) '' S h₁)∧
      (∀z∈S r₀,J z∈L₀ '' S h₀)∧
      (∀z∈S r₁,J (a.T' z)∈(b.T'∘ L₁) '' S h₁)∧
      ∀α:ProperIdealPath (h a.e) 0 (h a.e) univ a.J,
        (∀ᶠ r in 𝓝[>] (0:ℝ),J ((actualProperPath α).extend r)∈L₀ '' S h₀)∧
        (∀ᶠ r in 𝓝[<] (1:ℝ),J ((actualProperPath α).extend r)∈(b.T'∘ L₁) '' S h₁):=by
  let g:ℝ→ℂ:=inc∘P a.e∘(actualProperPath π).extend
  obtain ⟨_,πc,πm,_,_⟩:=actual_H4_proper_marked_limits HS a π
  have gc:ContinuousOn g Ipar:=
    (incd.continuousOn.comp (HS.af a.e).diff.continuousOn (HS.af a.e).maps).comp πc πm
  have hN:g⁻¹'Δ∈𝓝 tβ:=(gc.continuousAt (isOpen_Ioo.mem_nhds hβI)).preimage_mem_nhds
    (hΔ.mem_nhds hβΔ)
  obtain ⟨ε,hε,hE⟩:=Metric.mem_nhds_iff.1 hN
  let r:=min (ε/2) (min (tβ/2) ((1-tβ)/2))
  have hr:0<r:=lt_min (half_pos hε) (lt_min (half_pos hβI.1) (half_pos (sub_pos.mpr hβI.2)))
  have hrE:r<ε:=(min_le_left _ _).trans_lt (half_lt_self hε)
  have hrt:r<tβ:=((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hβI.1)
  have hr1:r<1-tβ:=((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self (sub_pos.mpr hβI.2))
  let s:=tβ-r
  let t:=tβ+r
  have hs:0<s:=by dsimp[s];linarith
  have hsβ:s<tβ:=by dsimp[s];linarith
  have hβt:tβ<t:=by dsimp[t];linarith
  have ht:t<1:=by dsimp[t];linarith
  have hLocal:∀u∈Icc s t,g u∈Δ:=by
    intro u hu
    apply hE
    rw [Metric.mem_ball,Real.dist_eq]
    have hL:-r≤u-tβ:=by dsimp[s] at hu;linarith[hu.1]
    have hR:u-tβ≤r:=by dsimp[t] at hu;linarith[hu.2]
    exact (abs_le.2 ⟨hL,hR⟩).trans_lt hrE
  have hAnchor₀:L (g s)∈L₀ '' S h₀:=hSector₀ _ ⟨hLocal _ ⟨le_rfl,hsβ.le.trans hβt.le⟩,
    hNear _ ⟨hs,hsβ⟩⟩
  have hAnchor₁:L (g t)∈(b.T'∘ L₁) '' S h₁:=hSector₁ _ ⟨hLocal _ ⟨hsβ.le.trans hβt.le,le_rfl⟩,
    hFar _ ⟨hβt,ht⟩⟩
  exact actual_H4_fixed_beta_open_analytic_reference_whole_lows HS HT a b incd incm C A₀ A₁
    hW₀ hW₁ hWY₀ hWY₁ L₀d L₀m L₀e L₁d L₁m L₁e Lc Lm Le π
    hs hsβ hβt ht hLocal hAmber hNear hFar hAnchor₀ hAnchor₁ hr₀ hr₁ hP₀ hP₁

end GeneralMultibrot.ActualDLRealAttachment

/- Glue the physical interpolation seed on the upper transition band
to the actual external annulus. The lower cutoff transition is NOT
inserted into the first-exit coefficient: below trap height the
refined support gap supplies zero. Exact coefficient matching holds
on both real overlapping collars of the same external return.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveExternalAnnulusConjugacy
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open scoped ComplexConjugate
open NoWanderingDomains hiding dz dzbar
open GeneralMultibrot
open GeneralMultibrot.RigidityBeltrami
open GeneralMultibrot.ActualPrimitiveFixedFirstExitLinear
open GeneralMultibrot.ActualPrimitiveExternalAnnulusConjugacy
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
namespace GeneralMultibrot.ActualPrimitiveExternalSeedAnnulusGlue
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- The literal compact restriction of a holomorphic seed to its
upper transition band is bounded complex-linear. -/
theorem actual_compact_seed_restrict {K C:Set ℂ}(hK:IsCompact K)(hC:IsCompact C)(hKC:K⊆C):
    letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
    letI:CompactSpace C:=isCompact_iff_compactSpace.1 hC
    ∃T:C(C,ℂ)→L[ℂ]C(K,ℂ),(∀g,‖T g‖≤‖g‖)∧
      ∀g:C(C,ℂ),∀z:K,T g z=g ⟨z,hKC z.2⟩:=by
  letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
  letI:CompactSpace C:=isCompact_iff_compactSpace.1 hC
  let L:C(C,ℂ)→ₗ[ℂ]C(K,ℂ):=
    {toFun:=fun g=>⟨fun z=>g ⟨z,hKC z.2⟩,g.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
     map_add':=by intro g h;ext z;rfl
     map_smul':=by intro a g;ext z;rfl}
  have hB:∀g,‖L g‖≤‖g‖:=by
    intro g;apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
    intro z;exact g.norm_coe_le_norm _
  let T:=L.mkContinuous 1 (by intro g;rw[one_mul];exact hB g)
  exact ⟨T,hB,fun g z=>rfl⟩

/-- Literal identity or matching holomorphic branch wherever the
actual cutoff is locally constant, so no seed coefficient there. -/
theorem actual_interpolation_ratio_off_upper_band
    {τ:ℂ→ℝ}(hτ:Continuous τ){a b c:ℝ}
    {χ:ℂ→ℝ}{H Φ:ℂ→ℂ}{U:Set ℂ}(hU:IsOpen U)
    (hH:DifferentiableOn ℂ H U)
    (hΦ:∀z,Φ z=z+χ z•(H z-z))
    (hLow:∀z,a≤τ z→τ z≤b→χ z=1)
    (hHigh:∀z,c<τ z→χ z=0)
    {z:ℂ}(hz:z∈U)(haz:a<τ z)
    (hBand:τ z∉Icc b c):
    dzbar Φ z/dz Φ z=0:=by
  have hCase:τ z<b∨c<τ z:=by
    by_contra hn
    push_neg at hn
    exact hBand hn
  have hComplex:DifferentiableAt ℂ Φ z:=by
    rcases hCase with hzB|hzC
    · have hEq:Φ=ᶠ[𝓝 z]H:=by
        filter_upwards[hτ.continuousAt.tendsto.eventually_mem (Ioo_mem_nhds haz hzB)] with w hw
        rw[hΦ,hLow w hw.1.le hw.2.le,one_smul];ring
      exact (hH.differentiableAt (hU.mem_nhds hz)).congr_of_eventuallyEq hEq
    · have hEq:Φ=ᶠ[𝓝 z]id:=by
        filter_upwards[hτ.continuousAt.tendsto.eventually_mem (Ioi_mem_nhds hzC)] with w hw
        rw[hΦ,hHigh w hw,zero_smul,add_zero];rfl
      exact differentiableAt_id.congr_of_eventuallyEq hEq
  rw[dzbar_eq_zero_of_differentiableAt_complex hComplex,zero_div]

/-- The seed on the true upper transition compact is joined to the
actual first-exit coefficient on the ENTIRE external overlap
annulus. The points below the trap height are treated by the
proved Green support gap, not by the first-exit out identity. -/
theorem actual_external_band_ratio
    {d:ℕ}(hd:2≤d){a₀:ℂ}{R:ℂ≃ₜℂ}
    {b c h ℓ:ℝ}(hcb:c/(d:ℝ)<ℓ)(hhb:h<b)
    {τ:ℂ→ℝ}{U V K:Set ℂ}{I J Φ:ℂ→ℂ}{ν:C(I '' K,ℂ)}{β:BeltramiCoeff}
    (hKU:K={z:ℂ|τ z∈Icc b c})
    (hJm:MapsTo J V U)(hJI:∀z∈U,J (I z)=z)(hIJ:∀w∈V,I (J w)=w)
    (hHeight:∀w∈V,τ (J w)=matedGreen d a₀ R w)
    (hVlow:∀w∈V,ℓ<matedGreen d a₀ R w)
    (hOff:∀w∈V,τ (J w)∉Icc b c→dzbar Φ (J w)/dz Φ (J w)=0)
    (hν:∀z:K,ν ⟨I z,mem_image_of_mem I z.2⟩=
      (deriv I z/conj (deriv I z))*(dzbar Φ z/dz Φ z))
    (hOut:∀w,matedGreen d a₀ R w≥h→β.μ w=seedExt ν w)
    (hSupp:∀w,β.μ w≠0→matedGreen d a₀ R w∈Icc 0 (c/(d:ℝ))∪Icc b c):
    ∀w∈V,β.μ w=(deriv I (J w)/conj (deriv I (J w)))*
      (dzbar Φ (J w)/dz Φ (J w)):=by
  intro w hw
  by_cases hBand:τ (J w)∈Icc b c
  · have hzK:J w∈K:=by rw[hKU];exact hBand
    have hG: h≤matedGreen d a₀ R w:=by rw[←hHeight w hw];exact hhb.le.trans hBand.1
    rw[hOut w hG]
    have he:w=I (J w):=(hIJ w hw).symm
    have hwK:w∈I '' K:=⟨J w,hzK,hIJ w hw⟩
    change seedExt ν (⟨w,hwK⟩:I '' K)=_
    rw[seedExt_mem]
    have hSub:(⟨w,hwK⟩:I '' K)=⟨I (J w),mem_image_of_mem I hzK⟩:=Subtype.ext he
    rw[hSub]
    exact hν ⟨J w,hzK⟩
  · rw[hOff w hw hBand,mul_zero]
    by_contra hn
    rcases hSupp w hn with hL|hB
    · linarith[hVlow w hw,hL.2]
    · exact hBand (by rwa[hHeight w hw])

/-- Exact physical inner-to-outer boundary identity. H is the
actual source-indexed matching branch; χ equals one on the inner
overlap and zero on its actual image, so the interpolated map
conjugates the original nearby return there. -/
theorem actual_interpolation_inner_outer_dynamics
    {g f H Φ:ℂ→ℂ}{χ:ℂ→ℝ}{W:Set ℂ}
    (hΦ:∀z,Φ z=z+χ z•(H z-z))
    (hOne:∀z∈W,χ z=1)(hZero:∀z∈W,χ (g z)=0)
    (hMatch:∀z∈W,f (H z)=g z):
    ∀z∈W,f (Φ z)=Φ (g z):=by
  intro z hz
  rw[hΦ z,hOne z hz,one_smul,show z+(H z-z)=H z by ring,hMatch z hz]
  rw[hΦ (g z),hZero z hz,zero_smul,add_zero]

end GeneralMultibrot.ActualPrimitiveExternalSeedAnnulusGlue

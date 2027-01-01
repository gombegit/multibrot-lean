/- Closing ray limits are carried from the actual calibrated cycle
back to its SAME full returned band, using the literal exact
full-cycle disk equality. The raw end uses positive height rescale
D*s, not an independently chosen lift or an angular reindexing. -/
module
public import GeneralMultibrot.ActualRawBandReturnLifts
public import GeneralMultibrot.ActualFullBandRoundClosing
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2300000

theorem actual_full_band_endpoint_path_transfer {D α β A B:ℝ}{k:ℤ}(hD:0<D)
    (hβ:β=D*α-k)(hβI:β∈Icc A B)
    {p P:ℂ→ℂ}{h:ℝ}(L:ActualLiftedEnd p P h)
    {zret zraw:ℝ×ℝ→ℂ}{I:ℂ→ℂ}{q:ℕ}
    (hExact:∀z∈Icc A B×ˢIoo (0:ℝ) 1,(Nat.iterate I q) (zraw z)=zret ((z.1+k)/D,z.2/D))
    {γ₀ γq:ℝ→ℂ}
    (hγ₀:∀t∈Ioo (0:ℝ) 1,γ₀ t=L.T (zret (β,t)))
    (hγq:∀t∈Ioo (0:ℝ) 1,γq t=L.T ((Nat.iterate I q) (zraw (β,t))))
    (hLow₀:Tendsto (fun t=>(γ₀ t).im) (𝓝[>]0) (𝓝 0))
    (hLowq:Tendsto (fun t=>(γq t).im) (𝓝[>]0) (𝓝 0))
    {ξ l₀ lq:ℂ→ℂ}
    (hEnd₀:Tendsto (fun t=>l₀ (ξ (γ₀ t))) (𝓝[>]0) (𝓝 0))
    (hEndq:Tendsto (fun t=>lq (ξ (γq t))) (𝓝[>]0) (𝓝 0)):
    Tendsto (fun s:ℝ=>(L.T (zret (β,s))).im) (𝓝[>]0) (𝓝 0)∧
    Tendsto (fun s:ℝ=>(L.T (zret (α,s))).im) (𝓝[>]0) (𝓝 0)∧
    Tendsto (fun s:ℝ=>l₀ (ξ (L.T (zret (β,s))))) (𝓝[>]0) (𝓝 0)∧
    Tendsto (fun s:ℝ=>lq (ξ (L.T (zret (α,s))))) (𝓝[>]0) (𝓝 0):=by
  have hScale:Tendsto (fun s:ℝ=>D*s) (𝓝[>]0) (𝓝[>]0):=by
    convert (actual_tendsto_positive_rescale (inv_pos.mpr hD)) using 1
    funext s;rw[div_inv_eq_mul,mul_comm]
  have hβeq:(β+k)/D=α:=by
    apply (div_eq_iff hD.ne').2
    rw[hβ]
    ring
  have hRaw:∀ᶠ s:ℝ in 𝓝[>]0,γq (D*s)=L.T (zret (α,s)):=by
    filter_upwards[hScale.eventually (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num))] with s hs
    rw[hγq _ hs,hExact (β,D*s) ⟨hβI,hs⟩]
    change L.T (zret ((β+k)/D,D*s/D))=_
    rw[hβeq,show D*s/D=s by field_simp]
  have hRet:∀ᶠ s:ℝ in 𝓝[>]0,γ₀ s=L.T (zret (β,s)):=
    (show ∀ᶠ s:ℝ in 𝓝[>]0,s∈Ioo 0 1 from Ioo_mem_nhdsGT one_pos).mono fun _ hs=>hγ₀ _ hs
  exact ⟨hLow₀.congr' (hRet.mono fun _ h=>congrArg Complex.im h),
    (hLowq.comp hScale).congr' (hRaw.mono fun _ h=>congrArg Complex.im h),
    hEnd₀.congr' (hRet.mono fun _ h=>congrArg (l₀∘ξ) h),
    (hEndq.comp hScale).congr' (hRaw.mono fun _ h=>congrArg (lq∘ξ) h)⟩

end GeneralMultibrot.ActualNormalizedFilledEnd

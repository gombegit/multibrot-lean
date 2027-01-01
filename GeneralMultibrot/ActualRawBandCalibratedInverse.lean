/- Same actual Q0-band normalization, fixed reference ray, arbitrary
true raw-channel endpoint, and one genuine full inverse return.
The correction j is forced by the physical ordinary degree-d
return and lies in [-d,0], including all internal channels. -/
module
public import GeneralMultibrot.ActualRawBandReturnLifts
public import GeneralMultibrot.ActualInternalChannelWholeSheet
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOrdinaryAccessCommonLog
open GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.ActualDLRealAttachment
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3100000

theorem actual_raw_band_calibrated_full_inverse {d n:ℕ}(hd:2≤d){c a v:ℂ}
    (hc:c∈multibrotSet d){W Q:Set ℂ}(hQ:IsCompact Q)(hQG:Q⊆filledJuliaSet d c)
    (A:RingCoordinates W Q)(RA:ReflectedOrdinaryEnd A.theta A.P A.h)
    {α β U V:ℝ}{k:ℤ}(hαβ:α<β)(hβ1:β<α+1)
    (hU:(d:ℝ)^n*U=α+k)(hV:(d:ℝ)^n*V=β+k)
    (hAU:α≤U)(hVB:V≤β)(hαfix:(phaseAngle α)^(d^n)=phaseAngle α)
    (hα:α∈landingAngles d hd c a)(hβ:β∈landingAngles d hd c a)(ha:a∈Q)
    (hUL:U∈landingAngles d hd c v)(hv:v∈Q)
    {B:ℝ×ℝ→ℂ}(hBc:ContinuousOn B (Icc α β×ˢIoo 0 1))
    (hBm:MapsTo B (Icc α β×ˢIoo 0 1) (S A.h))
    (hBP:∀z∈Icc α β×ˢIoo 0 1,A.P (B z)=physicalStrip hd c (z.2,z.1))
    {p P:ℂ→ℂ}{h:ℝ}(M:ActualLiftedEnd p P h)
    {J R G:ℂ→ℂ}
    (hJd:DifferentiableOn ℂ J (S A.h))(hJm:MapsTo J (S A.h) (S h))
    (hJp:∀z∈S A.h,J (z+1)=J z+1)
    (hJP:∀z∈S A.h,R (M.T' (J z))=A.P z)
    (hRd:DifferentiableOn ℂ R (ball 0 1))(hRreg:∀z∈ball (0:ℂ) 1,deriv R z≠0)
    (hGd:DifferentiableOn ℂ G (ball 0 1))(hGm:MapsTo G (ball 0 1) (ball 0 1))(hG0:G 0=0)
    (hBack:∀z∈ball (0:ℂ) 1,(criticalIter d c)^[n] (R (G z))=R z)
    (hRef:Tendsto (fun t:ℝ=>M.T' (J (B (α,t)))) (𝓝[>]0) (𝓝 0))
    {ε:ℝ}(hε:0<ε)(hεh:ε≤A.h){T:ℂ→ℂ}
    (hTd:DifferentiableOn ℂ T (S ε))(hTm:MapsTo T (S ε) (S A.h))
    (hTe:∀z∈S ε,A.P (T z)=((criticalIter d c)^[n]) (A.P z))
    (hTp:∀z∈S ε,T (z+1)=T z+(d:ℂ))
    {μ:ℝ→ℝ}(hμm:StrictMono μ)(hμp:∀x,μ (x+1)=μ x+(d:ℝ))
    (hLim:∀x:ℝ,Tendsto T (𝓝[S A.h] (x:ℂ)) (𝓝[S A.h] (μ x:ℂ))):
    let D:ℝ:=(d:ℝ)^n
    let C:=Icc α β×ˢIoo 0 1
    ∃j:ℤ,-(d:ℤ)≤j∧j≤0∧
       ∀z∈C,G (M.T' (J (B z)+j))=M.T' (J (B ((z.1+k)/D,z.2/D))):=by
  intro D C
  have hD:0<D:=by dsimp[D];positivity
  have hUV:U<V:=by
    apply lt_of_mul_lt_mul_left _ hD.le
    change (d:ℝ)^n*U<(d:ℝ)^n*V
    rw[hU,hV];linarith
  obtain ⟨x,y,hx,hy,hyx,hxy⟩:=actual_full_band_endpoint_order hd hc hQ hQG A RA hαβ hβ1
    ⟨hAU,hUV.le.trans hVB⟩ one_pos hα hβ ha hUL hv hBc hBm hBP
  let u:ℝ×ℝ→ℂ:=fun z=>B ((z.1+k)/D,z.2/D)
  let w:ℝ×ℝ→ℂ:=B
  let γ:ℝ→ℂ:=fun t=>B (α,t/D)
  let δ:ℝ→ℂ:=fun t=>B (U,t/D)
  let γ':ℝ→ℂ:=fun t=>B (α,t)
  let η:ℝ→ℝ×ℝ:=fun t=>(α,t)
  obtain ⟨huc,hwc,hum,hwm,hUVret,hη,hFγ,hFδ⟩:=actual_raw_band_return_lifts hd hc A hαβ
    hU hV hAU hVB hαfix hBc hBm hBP
  have hScale:=actual_tendsto_positive_rescale hD
  have hγ:Tendsto γ (𝓝[>]0) (𝓝[S A.h] (x:ℂ)):=hx.comp hScale
  have hδ:Tendsto δ (𝓝[>]0) (𝓝[S A.h] (y:ℂ)):=hy.comp hScale
  have hγ':Tendsto γ' (𝓝[>]0) (𝓝[S A.h] (x:ℂ)):=hx
  have hγ0:Tendsto (fun t=>M.T' (J (γ t))) (𝓝[>]0) (𝓝 0):=hRef.comp hScale
  have hC:IsPreconnected C:=isPreconnected_Icc.prod isPreconnected_Ioo
  exact actual_internal_channel_whole_sheet_calibration A RA hε hεh M hJd hJm hJp hJP hRd hRreg
    (iterate_holo d c n) hGd hGm hG0 hBack hTd hTm hTe hTp hμm hμp hLim hyx hxy
    hγ hδ hγ' hFγ hFδ hγ0 hRef hC huc hwc hum hwm hUVret (η:=η) hη

end GeneralMultibrot.ActualNormalizedFilledEnd

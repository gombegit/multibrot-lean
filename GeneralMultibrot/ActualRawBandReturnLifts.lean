/- Paired raw-channel and returned paths inside one physical band
ring lift. They have literal same-domain parametrizations, true
physical return equality and the same reference ray on both scales. -/
module
public import GeneralMultibrot.ActualFullBandEndpointOrder
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOrdinaryAccessCommonLog GeneralMultibrot.ActualTubeSheetSelection
open GeneralMultibrot.ActualCoLandingPeriod
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2500000

theorem actual_tendsto_positive_rescale {D:ℝ}(hD:0<D):
    Tendsto (fun t:ℝ=>t/D) (𝓝[>]0) (𝓝[>]0):=by
  refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
  · have h:Continuous (fun t:ℝ=>t/D):=continuous_id.div_const _
    have h0:ContinuousAt (fun t:ℝ=>t/D) 0:=h.continuousAt
    simpa only[zero_div] using h0.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  · filter_upwards[(self_mem_nhdsWithin:∀ᶠ t:ℝ in 𝓝[>]0,t∈Ioi (0:ℝ))] with t ht
    exact div_pos ht hD

theorem actual_raw_band_return_lifts {d n:ℕ}(hd:2≤d){c:ℂ}
    (hc:c∈multibrotSet d){W Q:Set ℂ}(A:RingCoordinates W Q)
    {α β U V:ℝ}{k:ℤ}(hαβ:α<β)
    (hU:(d:ℝ)^n*U=α+k)(hV:(d:ℝ)^n*V=β+k)
    (hAU:α≤U)(hVB:V≤β)(hαfix:(phaseAngle α)^(d^n)=phaseAngle α)
    {B:ℝ×ℝ→ℂ}(hBc:ContinuousOn B (Icc α β×ˢIoo 0 1))
    (hBm:MapsTo B (Icc α β×ˢIoo 0 1) (S A.h))
    (hBP:∀z∈Icc α β×ˢIoo 0 1,A.P (B z)=physicalStrip hd c (z.2,z.1)):
    let D:ℝ:=(d:ℝ)^n
    let C:=Icc α β×ˢIoo 0 1
    let u:ℝ×ℝ→ℂ:=fun z=>B ((z.1+k)/D,z.2/D)
    let v:ℝ×ℝ→ℂ:=B
    let γ:ℝ→ℂ:=fun t=>B (α,t/D)
    let δ:ℝ→ℂ:=fun t=>B (U,t/D)
    let γ':ℝ→ℂ:=fun t=>B (α,t)
    let η:ℝ→(ℝ×ℝ):=fun t=>(α,t)
    ContinuousOn u C∧ContinuousOn v C∧MapsTo u C (S A.h)∧MapsTo v C (S A.h)∧
      (∀z∈C,(criticalIter d c)^[n] (A.P (u z))=A.P (v z))∧
      (∀ᶠ t in 𝓝[>]0,η t∈C∧u (η t)=δ t∧v (η t)=γ' t)∧
      (∀ᶠ t in 𝓝[>]0,(criticalIter d c)^[n] (A.P (γ t))=A.P (γ' t))∧
      (∀ᶠ t in 𝓝[>]0,(criticalIter d c)^[n] (A.P (δ t))=A.P (γ' t)):=by
  intro D C u v γ δ γ' η
  have hD:0<D:=by dsimp[D];positivity
  have hD1:1≤D:=one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))
  have hUV:U<V:=by
    apply lt_of_mul_lt_mul_left _ hD.le
    change (d:ℝ)^n*U<(d:ℝ)^n*V
    rw[hU,hV];linarith
  let g:ℝ×ℝ→ℝ×ℝ:=fun z=>((z.1+k)/D,z.2/D)
  have hg:MapsTo g C C:=by
    intro z hz
    have hLo:U≤(z.1+k)/D:=(le_div_iff₀ hD).2 (by rw[mul_comm U];change (d:ℝ)^n*U≤z.1+k;rw[hU];linarith[hz.1.1])
    have hHi:(z.1+k)/D≤V:=(div_le_iff₀ hD).2 (by rw[mul_comm V];change z.1+k≤(d:ℝ)^n*V;rw[hV];linarith[hz.1.2])
    exact ⟨⟨hAU.trans hLo,hHi.trans hVB⟩,⟨div_pos hz.2.1 hD,(div_lt_one hD).2 (hz.2.2.trans_le hD1)⟩⟩
  have huC:ContinuousOn u C:=hBc.comp (show Continuous g by dsimp[g];fun_prop).continuousOn hg
  have huM:MapsTo u C (S A.h):=hBm.comp hg
  have hMap:∀z∈C,(criticalIter d c)^[n] (A.P (u z))=A.P (v z):=by
    intro z hz
    change (criticalIter d c)^[n] (A.P (B (g z)))=A.P (B z)
    rw[hBP _ (hg hz),hBP _ hz,physicalStrip_iterate hd hc (div_pos hz.2.1 hD)]
    change physicalStrip hd c (D*(z.2/D),D*((z.1+k)/D))=physicalStrip hd c (z.2,z.1)
    rw[show D*(z.2/D)=z.2 by field_simp,show D*((z.1+k)/D)=z.1+k by field_simp,physical_turn]
  have hUeq:(α+k)/D=U:=by apply (div_eq_iff hD.ne').2;rw[mul_comm];exact hU.symm
  have hUα:U∈Icc α β:=⟨hAU,hUV.le.trans hVB⟩
  have hAα:α∈Icc α β:=left_mem_Icc.2 hαβ.le
  have hη:∀ᶠ t:ℝ in 𝓝[>]0,η t∈C∧u (η t)=δ t∧v (η t)=γ' t:=by
    filter_upwards[Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
    exact ⟨⟨hAα,ht⟩,by simp[u,η,δ,hUeq],rfl⟩
  have hFix:phaseAngle (D*α)=phaseAngle α:=by
    dsimp[D];rw[show (d:ℝ)^n=((d^n:ℕ):ℝ) by norm_cast,phaseAngle_pow];exact hαfix
  obtain ⟨l,hl⟩:=phaseAngle_eq_iff.1 hFix
  have hγF:∀ᶠ t:ℝ in 𝓝[>]0,(criticalIter d c)^[n] (A.P (γ t))=A.P (γ' t):=by
    filter_upwards[Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
    have htd:t/D∈Ioo 0 1:=⟨div_pos ht.1 hD,(div_lt_one hD).2 (ht.2.trans_le hD1)⟩
    change (criticalIter d c)^[n] (A.P (B (α,t/D)))=A.P (B (α,t))
    rw[hBP _ ⟨hAα,htd⟩,hBP _ ⟨hAα,ht⟩,physicalStrip_iterate hd hc htd.1]
    change physicalStrip hd c (D*(t/D),D*α)=physicalStrip hd c (t,α)
    rw[show D*(t/D)=t by field_simp,hl,physical_turn]
  have hδF:∀ᶠ t:ℝ in 𝓝[>]0,(criticalIter d c)^[n] (A.P (δ t))=A.P (γ' t):=
    hη.mono fun t ht=>by rw[←ht.2.1,←ht.2.2];exact hMap _ ht.1
  exact ⟨huC,hBc,huM,hBm,hMap,hη,hγF,hδF⟩

end GeneralMultibrot.ActualNormalizedFilledEnd

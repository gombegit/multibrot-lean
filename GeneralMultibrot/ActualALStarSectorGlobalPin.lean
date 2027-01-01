/- S5 actual model star sector → chosen common global end lift.
One genuine sampled local ideal mark determines the full deck
on that connected physical sector. Any actual proper reference
approaching the same sector has the same whole end line up to
its true integer deck. Source-only, no width comparison. -/
module
public import GeneralMultibrot.ActualALTransferredStarLink
public import GeneralMultibrot.ActualALSameHostStarExclusion

@[expose] public section
open Set Filter Topology Complex Function unitInterval Metric
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.ActualCutCellSetup GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.BoundedCoverWidth (verticalStrip)
open GeneralMultibrot.ActualDiskMarkedWidth (disk)
open GeneralMultibrot.ActualDiskRectangleExistence
open GeneralMultibrot.SatelliteTwoCoords (chi cay)
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3000000

/-- The exact common cover lift of one actual star has the same
lower global end deck throughout the whole chosen local sector.
The sample limit is the true mark produced by the four-side model
construction, so the sector deck is pinned, never guessed. -/
theorem actual_AL_star_sample_sector_deck {d:ℕ}{hd:2≤d}{c:ℂ}{H₀:ℝ}{X Ω K Δ Y:Set ℂ}
    (B:CutCell hd c X Ω K H₀)(j:Fin B.m){ι:Type*}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(e base:ι)
    {ψ L:ℂ→ℂ}(hψc:ContinuousOn ψ Δ)(hψm:MapsTo ψ Δ disk)
    (hLc:ContinuousOn L disk)(hLm:MapsTo L disk (S (h base)))
    (hLz:∀z∈Δ,P base (L (ψ z))=z)(hSec:B.sector j⊆Δ)
    {T R:ℂ→ℂ}(W:Lift (P e) (P base) (h e) (h base) T R)(v:ℝ)
    (E:EndTransport (fun z=>B.R (-Complex.I*z)) (P e) id B.h (h e))
    {s:ℝ}(hs:s∈Ioo (B.r j) (B.r (j.val+1))){x:ℂ}
    (hJ:Tendsto (ψ∘B.R) (𝓝[cutSector B.h (B.r j) (B.r (j.val+1))] ((s:ℂ)*Complex.I)) (𝓝 x))
    (hMark:Tendsto (chi∘se (h base) ∘ L) (𝓝[disk] x) (𝓝 (chi (hpEndMark H W v:ℂ)))):
    ∃n:ℤ,∀z∈horizontalCutSector B j,R (L (ψ (B.R (-Complex.I*z))))=E.T z+n:=by
  let V:=horizontalCutSector B j
  let f:=fun z:ℂ=>R (L (ψ (B.R (-Complex.I*z))))
  let g:=E.T
  have hReg:MapsTo (fun z=>B.R (-Complex.I*z)) V Δ:=
    fun z hz=>hSec (mem_image_of_mem _ (actual_AL_horizontalSector_rotate B j hz))
  have hRc:ContinuousOn (fun z=>B.R (-Complex.I*z)) V:=
    B.ann.holo.continuousOn.comp (by fun_prop) (fun z hz=>rotate_to_vertical hz.1)
  have hF:MapsTo f V (S (h e)):=W.m'.comp (hLm.comp (hψm.comp hReg))
  have hG:MapsTo g V (S (h e)):=fun z hz=>E.m hz.1
  have hFc:ContinuousOn f V:=W.d'.continuousOn.comp
    (hLc.comp (hψc.comp hRc hReg) (hψm.comp hReg)) (hLm.comp (hψm.comp hReg))
  have hGc:ContinuousOn g V:=E.d.continuousOn.mono (fun z hz=>hz.1)
  have hProj:∀z∈V,P e (g z)=P e (f z):=by
    intro z hz
    change P e (E.T z)=P e (R (L (ψ (B.R (-Complex.I*z)))))
    rw [E.c _ hz.1,W.symm.c _ (hLm (hψm (hReg hz))),hLz _ (hReg hz)] <;> rfl
  let q:ℝ→ℂ:=fun t=>((-s:ℝ):ℂ)+(t:ℂ)*Complex.I
  have hqc:Continuous q:=by unfold q;fun_prop
  have hq:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),q t∈V:=by
    filter_upwards [Ioo_mem_nhdsGT B.ann.pos] with t ht
    change q t∈S B.h∧(q t).re∈Ioo (-B.r (j.val+1)) (-B.r j)
    simpa [q,S] using And.intro ht (show -s∈Ioo (-B.r (j.val+1)) (-B.r j) from ⟨by linarith [hs.2],by linarith [hs.1]⟩)
  have hqLim:Tendsto q (𝓝[>] (0:ℝ)) (𝓝[S B.h] ((-s:ℝ):ℂ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,hq.mono (fun t ht=>ht.1)⟩
    simpa [q] using (hqc.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hGLim:Tendsto (g∘q) (𝓝[>] (0:ℝ)) (𝓝 (E.k (-s):ℂ)):=(E.low (-s)).comp hqLim
  have hVertical:Tendsto (fun t=>-Complex.I*q t) (𝓝[>] (0:ℝ))
      (𝓝[cutSector B.h (B.r j) (B.r (j.val+1))] ((s:ℂ)*Complex.I)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,hq.mono (fun t ht=>actual_AL_horizontalSector_rotate B j ht)⟩
    have hh:Continuous (fun t=>-Complex.I*q t):=continuous_const.mul hqc
    have h0:-Complex.I*q 0=(s:ℂ)*Complex.I:=by simp [q] <;> ring
    simpa only [h0] using (hh.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hψLim:Tendsto (fun t=>ψ (B.R (-Complex.I*q t))) (𝓝[>] (0:ℝ)) (𝓝[disk] x):=
    tendsto_nhdsWithin_iff.mpr ⟨hJ.comp hVertical,hq.mono (fun t ht=>hψm (hReg ht))⟩
  let x₀:=hpEndMark H W v
  have hcay:ContinuousAt cay (chi (x₀:ℂ)):=by
    unfold cay
    fun_prop (disch:=exact sub_ne_zero.2 (chi_real_ne_one x₀).symm)
  have hHP₀:=hcay.tendsto.comp (hMark.comp hψLim)
  rw [cay_chi_real] at hHP₀
  have hHP:Tendsto (fun t=>se (h base) (L (ψ (B.R (-Complex.I*q t))))) (𝓝[>] (0:ℝ)) (𝓝[upperHP] (x₀:ℂ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,hq.mono (fun t ht=>se_maps (H.pos base) (hLm (hψm (hReg ht))))⟩
    refine hHP₀.congr' ?_
    filter_upwards [hq] with t ht
    exact SatelliteTwoCoords.cay_chi (se_maps (H.pos base) (hLm (hψm (hReg ht))))
  have hFLim:Tendsto (f∘q) (𝓝[>] (0:ℝ)) (𝓝 (v:ℂ)):=by
    refine (((hpEndOrdinaryPoint H W v).inverse_limit.comp hHP).mono_right nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hq] with t ht
    change R (sl (h base) (se (h base) (L (ψ (B.R (-Complex.I*q t))))))=R (L (ψ (B.R (-Complex.I*q t))))
    rw [sl_se (H.pos base) (hLm (hψm (hReg ht)))]
  obtain ⟨ε,hε,hInj⟩:=(H.af e).inj
  have hgLow:∀ᶠ t in 𝓝[>] (0:ℝ),(g (q t)).im<ε:=
    ((continuous_im.tendsto _).comp hGLim).eventually (Iio_mem_nhds (by simpa using hε))
  have hfLow:∀ᶠ t in 𝓝[>] (0:ℝ),(f (q t)).im<ε:=
    ((continuous_im.tendsto _).comp hFLim).eventually (Iio_mem_nhds (by simpa using hε))
  obtain ⟨t,ht,hg,hf⟩:=((hq.and (hgLow.and hfLow))).exists
  obtain ⟨n,hn⟩:=hInj _ (hG ht) _ (hF ht) hg hf (hProj _ ht)
  refine ⟨n,(H.af e).uniq (actual_AL_horizontalSector_convex B j).isPreconnected
    hFc (hGc.add continuousOn_const) hF ?_ ht hn⟩
  intro z hz
  rw [(H.af e).per (hG hz) n,hProj z hz]

/-- A true proper (near or far) reference lift which legitimately
approaches that sector shares its EXACT common-cover line. Only
one genuinely low point on the literal path is needed; the entire
proper curve then follows by actual covering uniqueness. -/
theorem actual_AL_star_reference_from_sector_pin {d:ℕ}{hd:2≤d}{c:ℂ}{H₀:ℝ}{X Ω K Δ Y:Set ℂ}
    (B:CutCell hd c X Ω K H₀)(j:Fin B.m){ι:Type*}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(e base:ι){T R:ℂ→ℂ}(W:Lift (P e) (P base) (h e) (h base) T R)
    {ψ L:ℂ→ℂ}(hψc:ContinuousOn ψ Δ)(hψm:MapsTo ψ Δ disk)
    (hLc:ContinuousOn L disk)(hLm:MapsTo L disk (S (h base)))(hLz:∀z∈Δ,P base (L (ψ z))=z)
    (E:EndTransport (fun z=>B.R (-Complex.I*z)) (P e) id B.h (h e))
    {r τ:ℝ}(hrh:r<B.h)(hτ:0<τ)(hBand:S τ⊆E.T '' S r)
    (n:ℤ)(hDeck:∀z∈horizontalCutSector B j,R (L (ψ (B.R (-Complex.I*z))))=E.T z+n)
    (ξ:C(I,ℂ))(hξ:∀u∈Ioo (0:I) 1,ξ u∈Δ)
    {η:I→ℂ}(hηc:ContinuousOn η (Ioo (0:I) 1))(hηm:MapsTo η (Ioo (0:I) 1) (S (h e)))
    (hPhys:∀u∈Ioo (0:I) 1,P e (η u)=ξ u)
    (hNear:∀ε>0,∃u∈Ioo (0:I) 1,ξ u∈B.sector j∧(η u).im<ε):
    ∃m:ℤ,∀u∈Ioo (0:I) 1,L (ψ (ξ u))=T (η u+m):=by
  obtain ⟨ε,hε,hI⟩:=(H.af e).inj
  obtain ⟨u,hu,hU,hLow⟩:=hNear (min ε τ) (lt_min hε hτ)
  have hLτ:(η u).im<τ:=hLow.trans_le (min_le_right _ _)
  have hLε:(η u).im<ε:=hLow.trans_le (min_le_left _ _)
  obtain ⟨z,hz,hProj,hIm⟩:=actual_AL_fixed_sector_low_lift B j E hrh hBand
    ⟨(hηm hu).1,hLτ⟩ (hPhys u hu) hU
  obtain ⟨a,ha⟩:=hI _ (hηm hu) _ (E.m hz.1) hLε (by rw [hIm];exact hLε) ((hPhys u hu).trans hProj.symm)
  have hLocal:B.R (-Complex.I*z)=ξ u:=by
    have he:=E.c _ hz.1
    rw [hProj] at he
    exact he.symm
  have hAt:L (ψ (ξ u))=T (η u+(a+n:ℤ)):=by
    have hh:=hDeck z hz
    rw [hLocal,ha] at hh
    have he:=congrArg T hh
    rw [W.r _ (hLm (hψm (hξ u hu)))] at he
    calc L (ψ (ξ u))=T (η u+(a:ℂ)+(n:ℂ)):=he
      _=T (η u+(a+n:ℤ)):=by congr 1;push_cast;ring
  refine ⟨a+n,(H.af base).uniq isPreconnected_Ioo
    (hLc.comp (hψc.comp ξ.continuous.continuousOn hξ) (hψm.comp hξ))
    (W.d.continuousOn.comp (hηc.add continuousOn_const) (fun u hu=>CanonicalIdeal.add_mem (hηm hu) (a+n)))
    (hLm.comp (hψm.comp hξ)) ?_ hu hAt⟩
  intro u hu
  rw [hLz _ (hξ u hu),W.c _ (CanonicalIdeal.add_mem (hηm hu) (a+n)),(H.af e).per (hηm hu) (a+n),hPhys u hu]

end GeneralMultibrot.ActualALMeasuredSelection

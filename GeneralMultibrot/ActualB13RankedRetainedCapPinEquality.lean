/- SOURCE ONLY. Retain equality on the complete normalized
rectangle and identify the already numbered raw deck, using
no nonzero period rather than false global injectivity. -/
module
public import GeneralMultibrot.ActualB13RawBandDeckUniqueness
public import GeneralMultibrot.ActualB13RankedBandLeftCaps
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualCircleEnergySeparation (ActualLiftedEnd)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
set_option maxHeartbeats 5000000

theorem actual_regular_rectangle_lifts_eq {E:Type*}[TopologicalSpace E]
    {S:Set E}(hS:IsPreconnected S){P:ℂ→ℂ}
    (hPd:DifferentiableOn ℂ P 𝔻)(hPreg:∀z∈𝔻,deriv P z≠0)
    {f g:E→ℂ}(hfC:ContinuousOn f S)(hgC:ContinuousOn g S)
    (hfM:MapsTo f S 𝔻)(he:∀z∈S,P (f z)=P (g z))
    {z₀:E}(hz₀:z₀∈S)(h0:f z₀=g z₀):EqOn f g S:=by
  refine local_lift_eq hS hfC hgC (fun z hz=>?_) he hz₀ h0
  have h:=((hPd.analyticOnNhd isOpen_ball) _ (hfM hz)).hasStrictDerivAt.hasStrictFDerivAt_equiv
    (hPreg _ (hfM hz))
  exact ⟨_,(h.toOpenPartialHomeomorph _).open_source,h.mem_toOpenPartialHomeomorph_source,
    (h.toOpenPartialHomeomorph _).injOn⟩

theorem actual_returned_rectangles_eq_at_same_base
    {P:ℂ→ℂ}(hPd:DifferentiableOn ℂ P 𝔻)(hPreg:∀z∈𝔻,deriv P z≠0)
    {A B:ℝ}(hAB:A≤B){f g:ℝ×ℝ→ℂ}
    (hfC:ContinuousOn f (Icc A B×ˢIoo (0:ℝ) 1))
    (hgC:ContinuousOn g (Icc A B×ˢIoo (0:ℝ) 1))
    (hfM:MapsTo f (Icc A B×ˢIoo (0:ℝ) 1) 𝔻)
    (he:∀z∈Icc A B×ˢIoo (0:ℝ) 1,P (f z)=P (g z))
    (hf0:Tendsto (fun t:ℝ=>f (A,t)) (𝓝[>]0) (𝓝 0))
    (hg0:Tendsto (fun t:ℝ=>g (A,t)) (𝓝[>]0) (𝓝 0)):
    EqOn f g (Icc A B×ˢIoo (0:ℝ) 1):=by
  have hz:(0:ℂ)∈𝔻:=mem_ball_self one_pos
  have hInv:=((hPd.analyticOnNhd isOpen_ball) _ hz).hasStrictDerivAt.hasStrictFDerivAt_equiv (hPreg _ hz)
  let U:=(hInv.toOpenPartialHomeomorph P).source
  have hU:IsOpen U:=(hInv.toOpenPartialHomeomorph P).open_source
  have h0U:(0:ℂ)∈U:=hInv.mem_toOpenPartialHomeomorph_source
  obtain ⟨t,ht,hf,hg⟩:=((eventually_mem_set.mpr (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num))).and
    ((hf0.eventually (hU.mem_nhds h0U)).and (hg0.eventually (hU.mem_nhds h0U)))).exists
  have hPt:(A,t)∈Icc A B×ˢIoo (0:ℝ) 1:=⟨⟨le_rfl,hAB⟩,ht⟩
  exact actual_regular_rectangle_lifts_eq (isPreconnected_Icc.prod isPreconnected_Ioo)
    hPd hPreg hfC hgC hfM he hPt ((hInv.toOpenPartialHomeomorph P).injOn hf hg (he _ hPt))

theorem actual_retained_raw_rectangle_eq
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    {n:ℕ}{ϑ Emax:ℝ}(R:RetainedActualB10PinRectangle X n ϑ Emax):
    EqOn (R.base.D∘R.base.returned) R.base.raw
      (Icc (T.cell (n+1)).A (T.cell (n+1)).B×ˢIoo (0:ℝ) 1):=by
  let W:=V.W n (b13PinZero T n)
  let S:=Icc (T.cell (n+1)).A (T.cell (n+1)).B×ˢIoo (0:ℝ) 1
  let hp:GeneralMultibrot.CanonicalHyperbolic.Univ W.Ω W.p:=
    ⟨W.cover.diff,W.cover.maps,W.cover.deriv_ne,W.cover.lift⟩
  obtain ⟨hPd,hPreg⟩:=actual_filled_projection_regular W.A W.D hp sdiff_subset
  have hEq:∀z∈S,W.Φ ((R.base.D∘R.base.returned) z)=W.Φ (R.base.raw z):=by
    intro z hz
    change W.σ (W.p (R.base.D (R.base.returned z)))=_
    rw[R.base.Ddeck _ (R.base.returnedMap hz)]
    exact (R.base.returnedPhysical _ hz).trans (R.rawPhysical _ hz).symm
  have hPt:(R.base.β,1/2)∈S:=⟨R.base.betaI,by norm_num⟩
  exact actual_regular_rectangle_lifts_eq (isPreconnected_Icc.prod isPreconnected_Ioo) hPd hPreg
    (R.base.Ddiff.continuousOn.comp R.retCont R.base.returnedMap) R.rawCont
    (R.base.Dmaps.comp R.base.returnedMap) hEq hPt (R.base.Dfirst (1/2) (by norm_num))

/-- Exact rank selected from the normalized rectangle; all
remaining low-strip premises describe the already constructed
ordinary return chart, not an invented conjugacy. -/
theorem actual_same_raw_band_deck_from_rectangle
    {d N:ℕ}{hd:2≤d}{c a:ℂ}{A B H:ℝ}{Q W:Set ℂ}
    (R:RawRankCensus hd c N a A B H Q W)
    {p P:ℂ→ℂ}{h:ℝ}(L:ActualLiftedEnd p P h)
    {Φ G:ℂ→ℂ}{zret zret':ℝ×ℝ→ℂ}{m C:ℝ}
    (Aold:RankedBandLeftCaps R L Φ G zret' m C)
    (hG:DifferentiableOn ℂ G 𝔻)(hPd:DifferentiableOn ℂ Φ 𝔻)(hPreg:∀z∈𝔻,deriv Φ z≠0)
    (hAB:A≤B)(hN:0<N)(hc:c∈multibrotSet d)(hΦ0:Φ 0∈filledJuliaSet d c)
    (hzC:ContinuousOn zret (Icc A B×ˢIoo (0:ℝ) 1))
    (hz'C:ContinuousOn zret' (Icc A B×ˢIoo (0:ℝ) 1))
    (hzM:MapsTo zret (Icc A B×ˢIoo (0:ℝ) 1) 𝔻)
    (hzP:∀z∈Icc A B×ˢIoo (0:ℝ) 1,Φ (zret z)=physicalStrip hd c (z.2,z.1))
    (hz'P:∀z∈Icc A B×ˢIoo (0:ℝ) 1,Φ (zret' z)=physicalStrip hd c (z.2,z.1))
    (hz0:Tendsto (fun t:ℝ=>zret (A,t)) (𝓝[>]0) (𝓝 0))
    (hz'0:Tendsto (fun t:ℝ=>zret' (A,t)) (𝓝[>]0) (𝓝 0))
    (j:Fin d){k:ℤ}
    (hBack:∀z∈Icc A B×ˢIoo (0:ℝ) 1,G (actual_deck_translate L k (zret z))=
       zret ((z.1+R.k j)/(d:ℝ)^N,z.2/(d:ℝ)^N))
    {r ε:ℝ}{σ U:ℂ→ℂ}
    (hσ:MapsTo σ (S r) 𝔻)(hU:MapsTo U (S ε) (S r))
    (hσp:∀z∈S r,∀k:ℤ,σ (z+k)=actual_deck_translate L k (σ z))
    (hUp:∀z∈S ε,∀k:ℤ,U (z+k)=U z+((d:ℤ)*k:ℤ))
    (hInv:∀z∈S ε,G (σ (U z))=σ z)(hSub:S ε⊆S r)
    {z₀:ℂ}(hz₀:z₀∈S ε):k=Aold.j j:=by
  let S₀:=Icc A B×ˢIoo (0:ℝ) 1
  let D:ℝ:=(d:ℝ)^N
  have hD:0<D:=by positivity
  have hD1:1≤D:=one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))
  have hzEq:EqOn zret zret' S₀:=actual_returned_rectangles_eq_at_same_base hPd hPreg hAB
    hzC hz'C hzM (fun z hz=>(hzP _ hz).trans (hz'P _ hz).symm) hz0 hz'0
  have hRay:∀ᶠ t:ℝ in 𝓝[>]0,(A,t)∈S₀:=(eventually_mem_set.mpr (Ioo_mem_nhdsGT (one_pos : (0:ℝ)<1))).mono fun _ ht=>⟨⟨le_rfl,hAB⟩,ht⟩
  have hzNe:∀ᶠ t:ℝ in 𝓝[>]0,zret (A,t)≠0:=by
    filter_upwards[hRay] with t ht he
    have h:=hzP _ ht
    rw[he] at h
    have hP:=physicalStrip_green hd hc (q:=(t,A)) ht.2.1
    rw[←h,greenPotential_zero_of_mem_filled hd hΦ0] at hP
    exact ht.2.1.ne' hP.symm
  have hEqual:∀ᶠ t:ℝ in 𝓝[>]0,G (actual_deck_translate L k (zret (A,t)))=
      G (actual_deck_translate L (Aold.j j) (zret (A,t))):=by
    filter_upwards[hRay] with t ht
    have hU:(A+(R.k j:ℝ))/D=R.Uall j:=by
      apply (div_eq_iff hD.ne').2;rw[mul_comm];exact (R.left j).symm
    have ht':((A+(R.k j:ℝ))/D,t/D)∈S₀:=by
      rw[hU]
      refine ⟨⟨(R.bounds j).1,(R.bounds j).2.1.le.trans (R.bounds j).2.2⟩,
        div_pos ht.2.1 hD,?_⟩
      exact (div_lt_iff₀ hD).2 (by simpa using ht.2.2.trans_le hD1)
    rw[hBack _ ht,hzEq ht,hzEq ht']
    exact (Aold.bandBack j _ ht).symm
  exact actual_ordinary_rank_deck_unique L hG hσ hU hσp hUp hInv hSub hz₀ hz0
    (hRay.mono fun _ ht=>hzM ht) hzNe hEqual

end GeneralMultibrot.ActualNormalizedFilledEnd

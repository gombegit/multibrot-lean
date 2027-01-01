/- A lifted physical sector in the actual Q-petal exterior has
literal real ideal endpoints with at most one turn separation.
The comparison uses a single common ordinary exterior logarithm,
so it cannot silently change the winding between two accesses. -/
module
public import GeneralMultibrot.ActualOrdinaryAccessLiteralOrder
public import GeneralMultibrot.ActualDLFilteredOrdinaryAccess
public import GeneralMultibrot.ActualRingMarkedLog
public import GeneralMultibrot.CanonicalOrdinaryLiftTransfer
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualDLFilteredOrdinaryAccess
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualOrdinaryAccessCommonLog
set_option maxHeartbeats 3000000

theorem actual_reflected_ring_log_limit_forces_lift_limit {U K:Set ℂ}
    (A:RingCoordinates U K)(R:ReflectedOrdinaryEnd A.theta A.P A.h)
    {ι:Type*}{l:Filter ι}{G:ι→ℂ}{x:ℝ}
    (hG:∀ᶠ t in l,G t∈S A.h)
    (hLog:Tendsto (R.l∘G) l (𝓝 ((R.b x:ℂ)*I))):
    Tendsto G l (𝓝[S A.h] (x:ℂ)):=by
  have hPhase:Tendsto (A.theta∘A.P∘G) l (𝓝 (R.axisPhase x)):=by
    have H: Tendsto (exp∘R.l∘G) l (𝓝 (R.axisPhase x)):=
      continuous_exp.continuousAt.tendsto.comp hLog
    exact H.congr' (hG.mono fun t ht=>R.le _ ht)
  obtain ⟨g,hg,hgP⟩:=actual_filtered_physical_approach_lifts_to_mark
    A.exteriorPair (show U\K⊆Kᶜ from fun _ hz=>hz.2) A.chart.af R x (hG.mono fun _ ht=>A.chart.af.maps ht) hPhase
  have hgLog:Tendsto (R.l∘g) l (𝓝 ((R.b x:ℂ)*I)):=by
    have H:Tendsto (R.L∘g) l (𝓝 (R.L (x:ℂ))):=
      R.Lc.continuousAt.tendsto.comp (hg.mono_right nhdsWithin_le_nhds)
    rw[R.ax] at H
    refine H.congr' ?_
    have hi:Tendsto (fun t=>(g t).im) l (𝓝 0):=by
      simpa [Function.comp_def] using continuous_im.continuousAt.tendsto.comp (hg.mono_right nhdsWithin_le_nhds)
    filter_upwards[hg.eventually self_mem_nhdsWithin,hi.eventually (Iio_mem_nhds R.ρpos)] with t ht hti
    exact R.Le ⟨ht.1,hti⟩
  have hSmall:∀ᶠ t in l,‖R.l (G t)-R.l (g t)‖<2*π:=by
    have H:=((hLog.sub hgLog).norm)
    rw[sub_self,norm_zero] at H
    exact H.eventually (Iio_mem_nhds Real.two_pi_pos)
  have hEq:∀ᶠ t in l,G t=g t:=by
    filter_upwards[hG,hg.eventually self_mem_nhdsWithin,hgP,hSmall] with t ht hs he hsm
    obtain ⟨k,hk⟩:=A.fibers _ hs _ ht he
    have hL:=actual_marked_log_integer_shift R.lp k (g t) hs
    have hDiff:R.l (G t)-R.l (g t)=-(k:ℂ)*(2*π*I):=by rw[hk,hL];ring
    have he0:exp (R.l (G t)-R.l (g t))=1:=by
      rw[exp_sub,R.le _ ht,R.le _ hs,←he,←R.le _ hs,div_self (exp_ne_zero _)]
    have hZero:R.l (G t)-R.l (g t)=0:=by
      by_contra hn
      exact (CanonicalWinding.two_pi_le he0 hn).not_gt hsm
    have hk0:(k:ℂ)=0:=by
      have hp:(2*π*I:ℂ)≠0:=two_pi_I_ne_zero
      exact neg_eq_zero.mp ((mul_eq_zero.mp (hDiff.symm.trans hZero)).resolve_right hp)
    have hk':k=0:=by exact_mod_cast hk0
    simpa [hk'] using hk
  exact hg.congr' (hEq.mono fun _ ht=>ht.symm)

theorem actual_sector_ring_ideal_endpoint_order {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {Q U:Set ℂ}(hQ:IsCompact Q)(hQG:Q⊆filledJuliaSet d c)
    (A:RingCoordinates U Q)(R:ReflectedOrdinaryEnd A.theta A.P A.h)
    {L:ℂ→ℂ}(hLd:DifferentiableOn ℂ L half)
    (hLE:∀z∈half,exp (L z)=A.theta (globalChi d hd c (exp z)))
    (hLp:∀z∈half,L (z+2*π*I)=L z+2*π*I)
    {b:ℂ}(hInf:Tendsto (fun z=>L z-z) (comap re atTop) (𝓝 b))
    {α β a a' H:ℝ}(hAB:α<β)(hB1:β<α+1)(hH:0<H)
    (hA:Tendsto (fun t:ℝ=>L ((t:ℂ)+(2*π*α:ℝ)*I)) (𝓝[>]0) (𝓝 ((2*π*a:ℝ)*I)))
    (hB:Tendsto (fun t:ℝ=>L ((t:ℂ)+(2*π*β:ℝ)*I)) (𝓝[>]0) (𝓝 ((2*π*a':ℝ)*I)))
    {V:ℝ×ℝ→ℂ}
    (hVc:ContinuousOn V (Icc α β×ˢIoo 0 H))
    (hVm:MapsTo V (Icc α β×ˢIoo 0 H) (S A.h))
    (hVP:∀z∈Icc α β×ˢIoo 0 H,A.P (V z)=physicalStrip hd c (z.2,z.1)):
    ∃x y:ℝ,Tendsto (fun t:ℝ=>V (α,t)) (𝓝[>]0) (𝓝[S A.h] (x:ℂ))∧
      Tendsto (fun t:ℝ=>V (β,t)) (𝓝[>]0) (𝓝[S A.h] (y:ℂ))∧
      y≤x∧x≤y+1:=by
  let D:=Icc α β×ˢIoo 0 H
  let q:ℝ×ℝ→ℂ:=fun z=>(z.2:ℂ)+(2*π*z.1:ℝ)*I
  let G:=L∘q
  let J:=R.l∘V
  have hQm:MapsTo q D half:=by
    intro z hz
    change 0<((z.2:ℂ)+(2*π*z.1:ℝ)*I).re
    simpa only[add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero,add_zero] using hz.2.1
  have hGc:ContinuousOn G D:=hLd.continuousOn.comp (by unfold q;fun_prop) hQm
  have hJc:ContinuousOn J D:=R.ld.continuousOn.comp hVc hVm
  have hE:∀z∈D,exp (J z)=exp (G z):=by
    intro z hz
    change exp (R.l (V z))=exp (L (q z))
    rw[R.le _ (hVm hz),hVP _ hz,hLE _ (hQm hz)]
    congr 1
    rw[physicalStrip_eq_angle_ray]
    unfold rayPt q phaseAngle
    rw[exp_add,←ofReal_exp]
  let z0:ℝ×ℝ:=(α,H/2)
  have hz0:z0∈D:=⟨left_mem_Icc.2 hAB.le,half_pos hH,half_lt_self hH⟩
  let C:=J z0-G z0
  have hCexp:exp C=1:=by dsimp[C];rw[exp_sub,hE _ hz0,div_self (exp_ne_zero _)]
  have hCr:C.re=0:=by
    have he:=congrArg norm hCexp
    rwa[norm_exp,norm_one,Real.exp_eq_one_iff] at he
  have hEq:∀z∈D,J z=G z+C:=by
    intro z hz
    have H:=CanonicalWinding.log_unique (isPreconnected_Icc.prod isPreconnected_Ioo) hJc hGc hE hz0 hz
    dsimp[C];linear_combination H
  obtain ⟨x,hx⟩:=R.b_surj (2*π*a+C.im)
  obtain ⟨y,hy⟩:=R.b_surj (2*π*a'+C.im)
  have hxC:((2*π*a:ℝ)*I)+C=(R.b x:ℂ)*I:=by
    apply Complex.ext <;> simp [hCr,hx]
  have hyC:((2*π*a':ℝ)*I)+C=(R.b y:ℂ)*I:=by
    apply Complex.ext <;> simp [hCr,hy]
  have hXmaps:∀ᶠ t:ℝ in 𝓝[>]0,V (α,t)∈S A.h:=(show ∀ᶠ t:ℝ in 𝓝[>]0,t∈Ioo 0 H from Ioo_mem_nhdsGT hH).mono fun _ ht=>hVm ⟨left_mem_Icc.2 hAB.le,ht⟩
  have hYmaps:∀ᶠ t:ℝ in 𝓝[>]0,V (β,t)∈S A.h:=(show ∀ᶠ t:ℝ in 𝓝[>]0,t∈Ioo 0 H from Ioo_mem_nhdsGT hH).mono fun _ ht=>hVm ⟨right_mem_Icc.2 hAB.le,ht⟩
  have hXlog:Tendsto (R.l∘fun t:ℝ=>V (α,t)) (𝓝[>]0) (𝓝 ((R.b x:ℂ)*I)):=by
    have Hlim:=hA.add_const C
    rw[hxC] at Hlim
    exact Hlim.congr' ((show ∀ᶠ t:ℝ in 𝓝[>]0,t∈Ioo 0 H from Ioo_mem_nhdsGT hH).mono fun t ht=>(hEq (α,t) ⟨left_mem_Icc.2 hAB.le,ht⟩).symm)
  have hYlog:Tendsto (R.l∘fun t:ℝ=>V (β,t)) (𝓝[>]0) (𝓝 ((R.b y:ℂ)*I)):=by
    have Hlim:=hB.add_const C
    rw[hyC] at Hlim
    exact Hlim.congr' ((show ∀ᶠ t:ℝ in 𝓝[>]0,t∈Ioo 0 H from Ioo_mem_nhdsGT hH).mono fun t ht=>(hEq (β,t) ⟨right_mem_Icc.2 hAB.le,ht⟩).symm)
  have hOrder:=actual_common_ordinary_log_one_turn hd hc A.exteriorPair hQ hQG hLd hLE hLp hInf hAB hB1 hA hB
  have hYX:y≤x:=by
    by_contra! hn
    have he:=R.ba hn
    rw[hx,hy] at he
    linarith[mul_le_mul_of_nonneg_left hOrder.1 Real.two_pi_pos.le]
  have hXY:x≤y+1:=by
    by_contra! hn
    have he:=R.ba hn
    rw[hx,R.bp,hy] at he
    linarith[mul_le_mul_of_nonneg_left hOrder.2 Real.two_pi_pos.le]
  exact ⟨x,y,actual_reflected_ring_log_limit_forces_lift_limit A R hXmaps hXlog,
    actual_reflected_ring_log_limit_forces_lift_limit A R hYmaps hYlog,hYX,hXY⟩

end GeneralMultibrot.ActualOrdinaryAccessCommonLog

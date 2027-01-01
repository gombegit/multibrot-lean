/-
DL5 vertical slit from the genuine larger-obstacle strip, followed
through the exact old-strip inclusion. First-hit truncations at any
old height create true simple crosscuts at the exact common free
real mark. No physical landing at that mark is required.
-/
module
public import GeneralMultibrot.ActualDLNestedRingLift
public import GeneralMultibrot.ActualDLVerticalCutContinuum
public import GeneralMultibrot.CanonicalActualCoarsePrefixMark

@[expose] public section
open Set Filter Topology Function Complex Metric unitInterval
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1500000

def vert (a t:ℝ):ℂ:=(a:ℂ)+(t:ℂ)*Complex.I
lemma vert_mem {a t k:ℝ}(ht:t∈Ioo 0 k):vert a t∈S k:=by simpa [vert,S] using ht
lemma vert_re (a t:ℝ):(vert a t).re=a:=by simp [vert]
lemma vert_im (a t:ℝ):(vert a t).im=t:=by simp [vert]
lemma vert_cont (a:ℝ):Continuous (vert a):=by unfold vert;fun_prop

/-- Simple old strip vertical cut from the true inclusion image of
one vertical line in the new strip. -/
theorem actual_nested_vertical_cut {h k:ℝ}(hk:0<k){J:ℂ→ℂ}
    (Jd:DifferentiableOn ℂ J (S k))(Jm:MapsTo J (S k) (S h))(Ji:InjOn J (S k))
    {a x:ℝ}(hLow:Tendsto J (𝓝[S k] (a:ℂ)) (𝓝 (x:ℂ)))
    {r:ℝ}(hr:0<r)(hrh:r<h)
    (hTop:∃ δ > 0, ∀ z ∈ S k, k - δ < z.im → r < (J z).im):
    ∃α:ProperIdealPath r 0 r univ univ,α.path 0=(x:ℂ)∧Injective α.path∧
      ∀t:I,0<t→∃s∈Ioo 0 k,α.path t=J (vert a s):=by
  obtain ⟨δ,hδ,hδTop⟩:=hTop
  let T:=k-min δ k/2
  have hT:0<T:=by dsimp [T];linarith [min_le_right δ k]
  have hTk:T<k:=by dsimp [T];linarith [lt_min hδ hk]
  have hTδ:k-δ<T:=by dsimp [T];linarith [min_le_left δ k]
  let ξ:ℝ→ℂ:=fun t=>J (vert a t)
  have hξm:MapsTo ξ (Ioo 0 k) (S h):=fun t ht=>Jm (vert_mem ht)
  have hξc:ContinuousOn ξ (Ioo 0 k):=Jd.continuousOn.comp (vert_cont a).continuousOn (fun t ht=>vert_mem ht)
  have hξ0:Tendsto ξ (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)):=hLow.comp (actual_lower_strip_radial_tendsto hk a)
  have hξI:InjOn ξ (Ioo 0 k):=fun s hs t ht he=>by
    have he':vert a s=vert a t:=Ji (vert_mem hs) (vert_mem ht) he
    simpa [vert_im] using congrArg Complex.im he'
  have hTh:r<(ξ T).im:=hδTop _ (vert_mem ⟨hT,hTk⟩) (by simpa [vert_im] using hTδ)
  have hEnd:Tendsto ξ (𝓝[<] T) (𝓝 (ξ T)):=
    ((hξc.continuousAt (isOpen_Ioo.mem_nhds ⟨hT,hTk⟩)).tendsto).mono_left nhdsWithin_le_nhds
  let B:=Path.ofContinuousOnIoo hT (hξc.mono (Ioo_subset_Ioo_right hTk.le)) hξ0 hEnd
  have hB(t:I)(ht:t∈Ioo (0:I) 1):B t=ξ ((t:ℝ)*T):=by
    rw [show B t=ξ (AffineMap.lineMap (0:ℝ) T (t:ℝ)) from Path.ofContinuousOnIoo_apply_of_mem_Ioo _ _ _ _ ht]
    simp [AffineMap.lineMap_apply_ring,mul_comm]
  let b:I→ℝ:=fun t=>(B t).im
  have bc:Continuous b:=continuous_im.comp B.continuous
  have hb0:b 0=0:=by simp [b,B.source]
  have hb1:b 1=(ξ T).im:=by simp [b,B.target]
  let D:Set I:=b⁻¹' {r}
  have hDn:D.Nonempty:=by
    obtain ⟨t,_,he⟩:=isPreconnected_univ.intermediate_value (mem_univ (0:I)) (mem_univ (1:I))
      bc.continuousOn (by rw [hb0,hb1];exact ⟨hr.le,hTh.le⟩)
    exact ⟨t,he⟩
  have hDc:IsCompact D:=(isClosed_singleton.preimage bc).isCompact
  obtain ⟨t₀,ht₀,hMin⟩:=hDc.exists_isMinOn hDn continuous_subtype_val.continuousOn
  have hEq:b t₀=r:=ht₀
  have h0:0<t₀:=lt_of_le_of_ne t₀.2.1 (fun he=>by
    have hh:=hEq;rw [←he,hb0] at hh;exact hr.ne' hh.symm)
  have h1:t₀<1:=lt_of_le_of_ne t₀.2.2 (fun he=>by
    have hh:=hEq;rw [he,hb1] at hh;exact hTh.ne hh.symm)
  have hBefore {t:I}(ht:t<t₀):b t<r:=by
    by_contra! hh
    obtain ⟨s,hs,he⟩:=intermediate_value_Icc (show (0:I)≤t from t.2.1)
      bc.continuousOn (show r∈Icc (b 0) (b t) from by rw [hb0];exact ⟨hr.le,hh⟩)
    exact (not_lt_of_ge (hMin (show s∈D from he))) (hs.2.trans_lt ht)
  have hConv(t:I):((Icc.convexComb (0:I) t₀ t:I):ℝ)=(t:ℝ)*(t₀:ℝ):=by simp [Icc.coe_convexComb]
  have hI(t:I)(ht:0<t):Icc.convexComb (0:I) t₀ t∈Ioo (0:I) 1:=by
    change 0<((Icc.convexComb (0:I) t₀ t:I):ℝ)∧((Icc.convexComb (0:I) t₀ t:I):ℝ)<1
    rw [hConv]
    exact ⟨mul_pos ht h0,(mul_le_of_le_one_left t₀.2.1 t.2.2).trans_lt h1⟩
  let α₀:=B.subpath 0 t₀
  have hArg(t:I)(ht:0<t):((Icc.convexComb (0:I) t₀ t:I):ℝ)*T∈Ioo 0 k:=
    ⟨mul_pos (hI t ht).1 hT,(mul_le_of_le_one_left hT.le (hI t ht).2.le).trans_lt hTk⟩
  let α:ProperIdealPath r 0 r univ univ:=
    ⟨α₀.toContinuousMap,fun t ht=>by
      have he:=hBefore (t:=Icc.convexComb 0 t₀ t) (by
        change ((Icc.convexComb (0:I) t₀ t:I):ℝ)<(t₀:ℝ)
        rw [hConv];exact mul_lt_of_lt_one_left h0 ht.2)
      change (B (Icc.convexComb 0 t₀ t)).im∈Ioo 0 r
      exact ⟨by rw [hB _ (hI t ht.1)];exact (hξm (hArg t ht.1)).1,he⟩,
      by simp [α₀,B.source],by simp [α₀,b,show b t₀=r from ht₀]⟩
  have hA0:α.path 0=(x:ℂ):=by simp [α,α₀,B.source]
  have hAP(t:I)(ht:0<t):α.path t=ξ (((Icc.convexComb (0:I) t₀ t:I):ℝ)*T):=
    hB _ (hI t ht)
  refine ⟨α,hA0,?_ ,fun t ht=>⟨_,hArg t ht,hAP t ht⟩⟩
  intro s t he
  by_cases hs:s=0
  · subst s
    by_contra hne
    have ht:0<t:=lt_of_le_of_ne t.2.1 hne
    have hp:0<(α.path t).im:=by rw [hAP t ht];exact (hξm (hArg t ht)).1
    rw [←he,hA0] at hp;simp at hp
  by_cases ht:t=0
  · subst t
    have hp:0<(α.path s).im:=by
      rw [hAP s (lt_of_le_of_ne s.2.1 (Ne.symm hs))]
      exact (hξm (hArg s (lt_of_le_of_ne s.2.1 (Ne.symm hs)))).1
    rw [he,hA0] at hp;simp at hp
  have hs0:0<s:=lt_of_le_of_ne s.2.1 (Ne.symm hs)
  have ht0:0<t:=lt_of_le_of_ne t.2.1 (Ne.symm ht)
  rw [hAP s hs0,hAP t ht0] at he
  have he':=hξI (hArg s hs0) (hArg t ht0) he
  rw [hConv,hConv] at he'
  exact Subtype.ext (mul_right_cancel₀ (show (t₀:ℝ)≠0 from (show 0<(t₀:ℝ) from h0).ne') (mul_right_cancel₀ hT.ne' he'))

/-- A true full vertical image of the new strip avoids a small
neighborhood of every DIFFERENT old lower real point. This uses
the actual lower limit and upper-height escape, not any global
verticality of the mapped curve. -/
theorem actual_nested_vertical_avoids_other_axis {h k:ℝ}(hk:0<k){J:ℂ→ℂ}
    (Jd:DifferentiableOn ℂ J (S k))(Jm:MapsTo J (S k) (S h))
    {a x y:ℝ}(hLow:Tendsto J (𝓝[S k] (a:ℂ)) (𝓝 (x:ℂ)))(hxy:x≠y)
    (hh:0<h)(hTop:∃δ>0,∀z∈S k,k-δ<z.im→h/2<(J z).im):
    ∃ε>0,∀t∈Ioo 0 k,J (vert a t)∉ball (y:ℂ) ε:=by
  let ξ:=J∘vert a
  have hc:ContinuousOn ξ (Ioo 0 k):=Jd.continuousOn.comp (vert_cont a).continuousOn (fun t ht=>vert_mem ht)
  have hl:Tendsto ξ (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)):=hLow.comp (actual_lower_strip_radial_tendsto hk a)
  let D:=(dist (x:ℂ) (y:ℂ))/3
  have hD:0<D:=by dsimp [D];exact div_pos (dist_pos.mpr (fun he=>hxy (ofReal_injective he))) (by norm_num)
  obtain ⟨U,hU,hUL⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hl.eventually (ball_mem_nhds _ hD))
  obtain ⟨s,hs,hsU⟩:=Metric.mem_nhds_iff.mp hU
  obtain ⟨δ,hδ,hδT⟩:=hTop
  let e:=min s (k/4)/2
  let f:=min δ (k/4)/2
  have he:0<e:=half_pos (lt_min hs (by positivity))
  have hf:0<f:=half_pos (lt_min hδ (by positivity))
  have heS:e<s:=(half_lt_self (lt_min hs (by positivity))).trans_le (min_le_left _ _)
  have hfδ:f<δ:=(half_lt_self (lt_min hδ (by positivity))).trans_le (min_le_left _ _)
  have heF:e≤k-f:=by dsimp [e,f];linarith [min_le_right s (k/4),min_le_right δ (k/4)]
  let C:=ξ '' Icc e (k-f)
  have hCi:Icc e (k-f)⊆Ioo 0 k:=fun t ht=>⟨he.trans_le ht.1,ht.2.trans_lt (sub_lt_self _ hf)⟩
  have hCc:IsCompact C:=isCompact_Icc.image_of_continuousOn (hc.mono hCi)
  have hyC:(y:ℂ)∉C:=by rintro ⟨t,ht,heq⟩;have hP:0<(ξ t).im:=(Jm (vert_mem (hCi ht))).1;rw [heq] at hP;simp at hP
  obtain ⟨η,hη,hηC⟩:=Metric.isOpen_iff.mp hCc.isClosed.isOpen_compl _ hyC
  refine ⟨min η (min D (h/2)),lt_min hη (lt_min hD (half_pos hh)),fun t ht hN=>?_⟩
  have hNd:dist (ξ t) (y:ℂ)<min η (min D (h/2)):=hN
  by_cases hte:t<e
  · have htU:t∈U:=hsU (mem_ball.mpr (by rw [Real.dist_eq,sub_zero,abs_of_pos ht.1];exact hte.trans heS))
    have hD':dist (ξ t) (x:ℂ)<D:=hUL ⟨htU,ht.1⟩
    have hNd':dist (ξ t) (y:ℂ)<D:=hNd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have htri:=dist_triangle (x:ℂ) (ξ t) (y:ℂ)
    rw [dist_comm (x:ℂ) (ξ t)] at htri
    dsimp [D] at hD hD' hNd'
    linarith
  by_cases htf:k-f<t
  · have hP:h/2<(ξ t).im:=hδT _ (vert_mem ht) (by rw [vert_im];linarith)
    have he':‖ξ t-(y:ℂ)‖<h/2:=by rw [←dist_eq_norm];exact hNd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hle:=Complex.abs_im_le_norm (ξ t-(y:ℂ))
    simp only [sub_im,ofReal_im,sub_zero] at hle
    rw [abs_of_pos (by linarith : 0<(ξ t).im)] at hle
    linarith
  · exact hηC (mem_ball.mpr (hNd.trans_le (min_le_left _ _))) ⟨t,⟨le_of_not_gt hte,le_of_not_gt htf⟩,rfl⟩

end GeneralMultibrot.ActualDLRealAttachment

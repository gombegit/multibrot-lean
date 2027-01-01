/-
Private general-degree Multibrot DL-waves §1 Lemma 3. Genuine
conformal core past width four cannot intersect ANY nonzero integer
deck translate. Uses actual ordered real endpoint marks, Jordan
closure geometry, selected physical leaf width, and double crossing
of a real width-one conformal window.
-/
module
public import GeneralMultibrot.ActualDLCoreGeometry
public import GeneralMultibrot.ActualDLCoreWindow

@[expose] public section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalQuadCore (S bx_pt)
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.ActualDLCoreGeometry GeneralMultibrot.ActualDLCoreWindow
open GeneralMultibrot.ActualDLOrderedStrip GeneralMultibrot.ActualDLVerticalMeasure
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
noncomputable section
namespace GeneralMultibrot.ActualDLEmbeddedCore
set_option maxHeartbeats 2500000

variable {h u v K:ℝ}{Q q:ℂ→ℂ}{X Y:ℝ→ℝ}

lemma shifted_span_out {x y t:ℝ}(hSpan:y-x<1)(ht:t∈Icc x y){j:ℤ}(hj:j≠0):
    t+(j:ℝ)∉Icc x y∧t-(j:ℝ)∉Icc x y:=by
  have hj':(1:ℝ)≤|(j:ℝ)|:=by
    have h:(1:ℤ)≤|j|:=by
      have hp : (0:ℤ) < |j| := abs_pos.mpr hj
      omega
    exact_mod_cast h
  rcases le_or_gt (0:ℝ) (j:ℝ) with h|h
  · rw [abs_of_nonneg h] at hj'
    exact ⟨fun h=>by linarith [h.2,ht.1],fun h=>by linarith [h.1,ht.2]⟩
  · rw [abs_of_neg h] at hj'
    exact ⟨fun h=>by linarith [h.1,ht.2],fun h=>by linarith [h.2,ht.1]⟩

lemma add_real_strip {h:ℝ}{z:ℂ}(hz:z∈S h)(a:ℝ):z+(a:ℂ)∈S h:=by
  simpa [S,add_im] using hz
lemma sub_real_strip {h:ℝ}{z:ℂ}(hz:z∈S h)(a:ℝ):z-(a:ℂ)∈S h:=by
  simpa [S,sub_im] using hz

/-- If two true width-(a+1) trimmed sides overlap after nonzero
deck shift, every intervening translated leaf a<σ<a+1 must enter
the unshifted deeper side. It enters from outside the a-side
and eventually leaves it, giving two physical window crossings. -/
theorem actual_overlap_translated_leaf (H:WaveRect h u v K Q q X Y)
    {a:ℝ}(ha:3<a)(hb:a+1<K){j:ℤ}(hj:j≠0)
    {z:ℂ}(hz:z∈rightOf h (a+1) Q)(hz':z-(j:ℂ)∈rightOf h (a+1) Q)
    {σ:ℝ}(hσ:σ∈Ioo a (a+1)):
    ∃r t s:ℝ,r∈Ioo (0:ℝ) 1∧t∈Ioo (0:ℝ) 1∧s∈Ioo (0:ℝ) 1∧r<t∧t<s∧
      (Q (q (line σ r)+(j:ℂ))).re≤a∧a+1≤(Q (q (line σ t)+(j:ℂ))).re∧
      (Q (q (line σ s)+(j:ℂ))).re≤a:=by
  have haK:a∈Ioo 0 K:=⟨by linarith,by linarith⟩
  have hbK:a+1∈Ioo 0 K:=⟨by linarith,hb⟩
  have hσK:σ∈Ioo 0 K:=⟨by linarith [hσ.1],hσ.2.trans hb⟩
  have hSpan:=actual_core_span_lt_one H haK ha
  have hXσ:X σ∈Icc (X a) (Y a):=⟨(H.Xmono haK hσK hσ.1).le,
    ((H.Xmem hσK).2.trans (H.order.trans (H.Ymem haK).1)).le⟩
  have hYσ:Y σ∈Icc (X a) (Y a):=⟨((H.Xmem haK).2.trans (H.order.trans (H.Ymem hσK).1)).le,
    (H.Yanti haK hσK hσ.1).le⟩
  have hXout:((X σ+(j:ℝ):ℝ):ℂ)∉closure (rightOf h a Q):=
    fun hn=>(shifted_span_out hSpan hXσ hj).1 (actual_rightOf_real_closure H haK hn)
  have hYout:((Y σ+(j:ℝ):ℝ):ℂ)∉closure (rightOf h a Q):=
    fun hn=>(shifted_span_out hSpan hYσ hj).1 (actual_rightOf_real_closure H haK hn)
  let b:=(a+1+K)/2
  have hb':b∈Ioo (a+1) K:=by dsimp [b];constructor <;> linarith
  have hb'K:b∈Ioo 0 K:=⟨hbK.1.trans hb'.1,hb'.2⟩
  have hXb:X b∈Icc (X a) (Y a):=⟨(H.Xmono haK hb'K (by linarith [hb'.1])).le,
    ((H.Xmem hb'K).2.trans (H.order.trans (H.Ymem haK).1)).le⟩
  have hBOut:((X b-(j:ℝ):ℝ):ℂ)∉closure (rightOf h σ Q):=by
    intro he
    have hMarked:=actual_rightOf_real_closure H hσK he
    have hSub:Icc (X σ) (Y σ)⊆Icc (X a) (Y a):=fun x hx=>⟨hXσ.1.trans hx.1,hx.2.trans hYσ.2⟩
    exact (shifted_span_out hSpan hXb hj).2 (hSub hMarked)
  let f:ℝ→ℂ:=fun t=>q (line b t)-(j:ℂ)
  have fLim:Tendsto f (𝓝[>] (0:ℝ)) (𝓝 ((X b-(j:ℝ):ℝ):ℂ)):=by
    simpa [f,Function.comp_apply,Complex.ofReal_sub] using (H.Xlim b hb'K).sub_const (j:ℂ)
  have hEv:∀ᶠ t:ℝ in 𝓝[>] 0,f t∉closure (rightOf h σ Q):=
    fLim.eventually (isClosed_closure.isOpen_compl.mem_nhds hBOut)
  have hEvI:∀ᶠ t:ℝ in 𝓝[>] 0,t∈Ioo (0:ℝ) 1:=Ioo_mem_nhdsGT one_pos
  obtain ⟨t₀,ht₀,ht₀'⟩:∃t₀∈Ioo (0:ℝ) 1,f t₀∉closure (rightOf h σ Q):=(hEvI.and hEv).exists
  let w:=q (line b t₀)
  have hw:w∈rightOf h (a+1) Q:=⟨H.rect.qm (line_maps hb'K ht₀),by rw [H.rect.right _ (line_maps hb'K ht₀)];simpa [line] using hb'.1⟩
  have hwS:w-(j:ℂ)∈S h:=by exact_mod_cast sub_real_strip hw.1 (j:ℝ)
  have hwR:(Q (w-(j:ℂ))).re≤σ:=by
    by_contra! hn
    exact ht₀' (subset_closure ⟨hwS,hn⟩)
  have hC:ContinuousOn (fun w=>(Q (w-(j:ℂ))).re) (rightOf h (a+1) Q):=
    continuous_re.comp_continuousOn (H.rect.Qd.continuousOn.comp (continuous_id.sub continuous_const).continuousOn
      (fun w hw=>by exact_mod_cast sub_real_strip hw.1 (j:ℝ)))
  obtain ⟨w',hw',hEq⟩:∃w'∈rightOf h (a+1) Q,(Q (w'-(j:ℂ))).re=σ:=
    (rightOf_preconnected H hbK).intermediate_value hw hz hC ⟨hwR,(hσ.2.trans hz'.2).le⟩
  have hw'S:w'-(j:ℂ)∈S h:=by exact_mod_cast sub_real_strip hw'.1 (j:ℝ)
  let t:ℝ:=(Q (w'-(j:ℂ))).im
  have ht:t∈Ioo 0 1:=(H.rect.Qm hw'S).2
  have he:q (line σ t)+(j:ℂ)=w':=by
    have hv:line σ t=Q (w'-(j:ℂ)):=by
      change (σ:ℂ)+((Q (w'-(j:ℂ))).im:ℂ)*Complex.I=_
      rw [←hEq];exact re_add_im _
    rw [hv,H.rect.inv _ hw'S,sub_add_cancel]
  let g:ℝ→ℂ:=fun t=>q (line σ t)+(j:ℂ)
  have gLo:Tendsto g (𝓝[>] (0:ℝ)) (𝓝 ((X σ+(j:ℝ):ℝ):ℂ)):=by
    simpa [g,Function.comp_apply,Complex.ofReal_add] using (H.Xlim σ hσK).add_const (j:ℂ)
  have gHi:Tendsto g (𝓝[<] (1:ℝ)) (𝓝 ((Y σ+(j:ℝ):ℝ):ℂ)):=by
    simpa [g,Function.comp_apply,Complex.ofReal_add] using (H.Ylim σ hσK).add_const (j:ℂ)
  have hLo:∀ᶠ r:ℝ in 𝓝[>] 0,g r∉closure (rightOf h a Q):=
    gLo.eventually (isClosed_closure.isOpen_compl.mem_nhds hXout)
  have hHi:∀ᶠ s:ℝ in 𝓝[<] 1,g s∉closure (rightOf h a Q):=
    gHi.eventually (isClosed_closure.isOpen_compl.mem_nhds hYout)
  have hLoI:∀ᶠ r:ℝ in 𝓝[>] 0,r∈Ioo (0:ℝ) t:=Ioo_mem_nhdsGT ht.1
  have hHiI:∀ᶠ s:ℝ in 𝓝[<] 1,s∈Ioo t 1:=Ioo_mem_nhdsLT ht.2
  obtain ⟨r,hr,hr'⟩:∃r∈Ioo (0:ℝ) t,g r∉closure (rightOf h a Q):=(hLoI.and hLo).exists
  obtain ⟨s,hs,hs'⟩:∃s∈Ioo t 1,g s∉closure (rightOf h a Q):=(hHiI.and hHi).exists
  have hrI:r∈Ioo (0:ℝ) 1:=⟨hr.1,hr.2.trans ht.2⟩
  have hsI:s∈Ioo (0:ℝ) 1:=⟨ht.1.trans hs.1,hs.2⟩
  have hgm:MapsTo g (Ioo (0:ℝ) 1) (S h):=fun t ht=>by exact_mod_cast add_real_strip (H.rect.qm (line_maps hσK ht)) (j:ℝ)
  have hR:(Q (g r)).re≤a:=by
    by_contra! hn;exact hr' (subset_closure ⟨hgm hrI,hn⟩)
  have hS:(Q (g s)).re≤a:=by
    by_contra! hn;exact hs' (subset_closure ⟨hgm hsI,hn⟩)
  exact ⟨r,t,s,hrI,ht,hsI,hr.2,hs.1,hR,by change a+1≤(Q (q (line σ t)+(j:ℂ))).re;rw [he];exact hw'.2.le,hS⟩

/-- True embedded conformal core: no point of it and its nonzero
integer translate lie in the core simultaneously. No bound on the
number of covering sheets or the total renormalization period. -/
theorem actual_embedded_core (H:WaveRect h u v K Q q X Y){j:ℤ}(hj:j≠0)
    {z:ℂ}(hz:z∈rightOf h 4 Q)(hz':z-(j:ℂ)∈rightOf h 4 Q):False:=by
  have hK:4<K:=hz.2.trans (H.rect.Qm hz.1).1.2
  let a:ℝ:=3+min ((Q z).re-4) ((Q (z-(j:ℂ))).re-4)/2
  have ha:3<a:=by dsimp [a];linarith [lt_min (sub_pos.mpr hz.2) (sub_pos.mpr hz'.2)]
  have ha1:a+1<(Q z).re:=by
    dsimp [a];linarith [min_le_left ((Q z).re-4) ((Q (z-(j:ℂ))).re-4),hz.2]
  have ha2:a+1<(Q (z-(j:ℂ))).re:=by
    dsimp [a];linarith [min_le_right ((Q z).re-4) ((Q (z-(j:ℂ))).re-4),hz'.2]
  have hb:a+1<K:=ha1.trans (H.rect.Qm hz.1).1.2
  let A:=Ioo a (a+1)
  have hA:A⊆Ioo 0 K:=fun x hx=>⟨(by linarith [hx.1,ha]:0<x),hx.2.trans hb⟩
  let qj:ℂ→ℂ:=fun z=>q z+(j:ℂ)
  have qjd:DifferentiableOn ℂ qj (Bx K):=H.rect.qd.add_const _
  have qji:InjOn qj (Bx K):=fun x hx y hy he=>H.qi hx hy (add_right_cancel he)
  let Γ:=leafFamily qjd A hA
  have hW:width volume Γ=1:=by
    rw [actual_smooth_leaf_width qjd qji A hA measurableSet_Ioo]
    change volume (Ioo a (a+1))=1
    rw [Real.volume_Ioo,add_sub_cancel_left,ENNReal.ofReal_one]
  let Z:=window a
  let ρ:=pulledFlatMetric (S h) Z Q
  have hρ:Measurable ρ:=pulledFlatMetric_measurable H.rect.op (window_open a) H.rect.Qd
  have hZ:Z⊆Q '' S h:=by
    rw [H.rect.Qcov];intro w hw
    exact ⟨hA hw.1,hw.2⟩
  have hArea:(∫⁻w,(ρ w)^2)=1:=by
    rw [show ρ=pulledFlatMetric (S h) Z Q from rfl,actual_pulled_flat_area H.rect.op (window_open a) H.rect.Qd H.rect.Qi hZ,
      window,GeneralMultibrot.CanonicalIdeal.vol_Bx']
    simp
  have hLen:∀γ∈Γ,2≤length γ ρ:=by
    intro γ hγ
    obtain ⟨σ,hσ,hσK,rfl⟩:=hγ
    obtain ⟨r,t,s,hr,ht,hs,hrt,hts,hR,hT,hS⟩:=
      actual_overlap_translated_leaf H ha hb hj ⟨hz.1,ha1⟩ ⟨hz'.1,ha2⟩ hσ
    let g:=qj ∘ line σ
    have gd:DifferentiableOn ℝ g Ipar:=(qjd.restrictScalars ℝ).comp (line_d σ).differentiableOn (line_maps hσK)
    have gm:MapsTo g Ipar (S h):=fun t ht=>by
      change q (line σ t)+(j:ℂ)∈S h
      exact_mod_cast add_real_strip (H.rect.qm (line_maps hσK ht)) (j:ℝ)
    exact actual_double_window_crossing H.rect gd gm hr ht hs hrt hts hR hT hS
  have hW2:=ActualDLSeriesMetric.width_times_len_square hρ (show (0:ℝ)<2 by norm_num)
    (fun γ hγ=>by simpa using hLen γ hγ)
  rw [hW,hArea] at hW2
  norm_num at hW2

end GeneralMultibrot.ActualDLEmbeddedCore

/-
Private general-degree Multibrot, DL overlapping-support series law.
True physical smooth subsegment length and first exit from an actual
embedded conformal rectangle. No artificial metric/geodesic premise.
-/
module
public import GeneralMultibrot.ActualDLSeriesMetric

@[expose] public section
open Set Filter Topology Complex Function Metric MeasureTheory
open scoped ENNReal
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.FoliatedRectangleFlow (Bx isOpen_Bx)
open GeneralMultibrot.ActualSmoothSubsegmentLength
noncomputable section
namespace GeneralMultibrot.ActualDLSeriesMetric
set_option maxHeartbeats 2400000

variable {K:ℝ}{U:Set ℂ}{Q q:ℂ→ℂ}

/-- Any true coordinate difference across a compact subsegment
inside the physical embedded rectangle is a lower bound for its
physical flat-coordinate metric length. -/
theorem actual_rect_coordinate_subsegment (H:PhysicalRect K U Q q)
    {g:ℝ→ℂ}(gd:DifferentiableOn ℝ g Ipar){r t:ℝ}
    (hr:0<r)(hrt:r<t)(ht:t<1)(hG:MapsTo g (Icc r t) U)
    (φ:ℂ→L[ℝ] ℝ)(hφ:∀z,|φ z|≤‖z‖):
    ENNReal.ofReal |φ (Q (g t))-φ (Q (g r))|≤
      ∫⁻s in Ioo r t,‖deriv g s‖ₑ*rectMetric U Q K (g s):=by
  obtain ⟨sd,hsLen⟩:=actual_smooth_subsegment_length gd hr.le hrt ht.le (rectMetric_meas H)
  let τ:ℝ→ℝ:=fun s=>r+s*(t-r)
  let f:=g∘τ
  have hτ:MapsTo τ (Icc (0:ℝ) 1) (Icc r t):=by
    intro s hs
    change r≤r+s*(t-r)∧r+s*(t-r)≤t
    constructor <;> nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hrt.le),
      mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hrt.le)]
  have fm:MapsTo f Ipar U:=fun s hs=>hG (hτ (Ioo_subset_Icc_self hs))
  let G:=Q∘f
  have Gd:DifferentiableOn ℝ G Ipar:=(H.Qd.restrictScalars ℝ).comp sd fm
  have Gm:MapsTo G Ipar (Bx K):=H.Qm.comp fm
  have Gc:ContinuousOn G (Icc (0:ℝ) 1):=
    H.Qd.continuousOn.comp (gd.continuousOn.comp
      ((show Continuous τ by unfold τ;fun_prop).continuousOn)
      (hτ.mono_right (fun s hs=>⟨hr.trans_le hs.1,hs.2.trans_lt ht⟩))) (hG.comp hτ)
  have e0:G 0=Q (g r):=by simp [G,f,τ]
  have e1:G 1=Q (g t):=by
    have he:τ 1=t:=by dsimp [τ];ring
    simp [G,f,he,τ]
  let a:=min (φ (G 0)) (φ (G 1))
  let b:=max (φ (G 0)) (φ (G 1))
  have hCover:Ioo a b⊆(φ∘G) '' (Ipar∩G ⁻¹' Bx K):=by
    intro u hu
    have hC:ContinuousOn (φ∘G) (Icc (0:ℝ) 1):=φ.continuous.comp_continuousOn Gc
    obtain ⟨s,hs,hsVal⟩:∃s∈Icc (0:ℝ) 1,(φ∘G) s=u:=by
      have h₀:(0:ℝ)∈Icc 0 1:=⟨le_rfl,zero_le_one⟩
      have h₁:(1:ℝ)∈Icc 0 1:=⟨zero_le_one,le_rfl⟩
      rcases le_total (φ (G 0)) (φ (G 1)) with h|h
      · apply isPreconnected_Icc.intermediate_value h₀ h₁ hC
        change φ (G 0)≤u∧u≤φ (G 1)
        simpa [a,b,min_eq_left h,max_eq_right h] using Ioo_subset_Icc_self hu
      · apply isPreconnected_Icc.intermediate_value h₁ h₀ hC
        change φ (G 1)≤u∧u≤φ (G 0)
        simpa [a,b,min_eq_right h,max_eq_left h] using Ioo_subset_Icc_self hu
    have hs0:s≠0:=by
      intro e;rw [e] at hsVal
      change φ (G 0)=u at hsVal
      rw [←hsVal] at hu
      have hh:=hu.1
      change min (φ (G 0)) (φ (G 1))<φ (G 0) at hh
      have hj:=hu.2
      change φ (G 0)<max (φ (G 0)) (φ (G 1)) at hj
      rcases le_total (φ (G 0)) (φ (G 1)) with h|h
      · rw [min_eq_left h] at hh;exact lt_irrefl _ hh
      · rw [max_eq_left h] at hj;exact lt_irrefl _ hj
    have hs1:s≠1:=by
      intro e;rw [e] at hsVal
      change φ (G 1)=u at hsVal
      rw [←hsVal] at hu
      have hh:=hu.1
      change min (φ (G 0)) (φ (G 1))<φ (G 1) at hh
      have hj:=hu.2
      change φ (G 1)<max (φ (G 0)) (φ (G 1)) at hj
      rcases le_total (φ (G 0)) (φ (G 1)) with h|h
      · rw [max_eq_right h] at hj;exact lt_irrefl _ hj
      · rw [min_eq_right h] at hh;exact lt_irrefl _ hh
    have hsI:s∈Ipar:=⟨lt_of_le_of_ne hs.1 (Ne.symm hs0),lt_of_le_of_ne hs.2 hs1⟩
    exact ⟨s,⟨hsI,Gm hsI⟩,hsVal⟩
  have hLen:ENNReal.ofReal (b-a)≤length (smoothCurve G Gd.continuousOn) (flatMetric (Bx K)):=by
    have h:volume (Ioo a b)≤length (smoothCurve G Gd.continuousOn) (flatMetric (Bx K)):=
      (measure_mono hCover).trans (coordinate_image_length Gd (isOpen_Bx K).measurableSet φ hφ)
    rwa [Real.volume_Ioo] at h
  have hBA:b-a=|φ (Q (g t))-φ (Q (g r))|:=by
    dsimp [a,b];rw [e0,e1]
    rcases le_total (φ (Q (g r))) (φ (Q (g t))) with h|h
    · rw [max_eq_right h,min_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [max_eq_left h,min_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)];ring
  rw [←hBA]
  refine hLen.trans_eq ?_
  calc
    _=length (smoothCurve f sd.continuousOn) (rectMetric U Q K):=
      (actual_pulled_flat_length H.op (isOpen_Bx K) H.Qd sd fm).symm
    _=_:=hsLen

/-- A true smooth physical curve that starts at a point deep in
the rectangle and reaches its complement spends that full depth
in the flat-coordinate metric before its exit. -/
theorem actual_rect_exit_length (H:PhysicalRect K U Q q)
    {g:ℝ→ℂ}(gd:DifferentiableOn ℝ g Ipar){η r s:ℝ}
    (hη:0<η)(hr:r∈Ipar)(hs:s∈Ipar)(hrs:r<s)
    (hin:g r∈inner U Q K η)(hout:g s∉U):
    ENNReal.ofReal η≤∫⁻x in Ioo 0 s,‖deriv g x‖ₑ*rectMetric U Q K (g x):=by
  have hsub:Icc r s⊆Ipar:=fun x hx=>⟨hr.1.trans_le hx.1,hx.2.trans_lt hs.2⟩
  let A:=Icc r s∩g ⁻¹' Uᶜ
  have hAc:IsCompact A:=isCompact_Icc.of_isClosed_subset
    ((gd.continuousOn.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc H.op.isClosed_compl) inter_subset_left
  obtain ⟨e,he,hMin⟩:=hAc.exists_isLeast (show A.Nonempty from ⟨s,⟨hrs.le,le_rfl⟩,hout⟩)
  have hre:r<e:=lt_of_le_of_ne he.1.1 (by intro h;exact he.2 (h ▸ hin.1))
  have hD:MapsTo g (Ico r e) U:=by
    intro x hx
    by_contra! hn
    exact hx.2.not_ge (hMin ⟨⟨hx.1,hx.2.le.trans he.1.2⟩,hn⟩)
  have key(ε:ℝ)(hε:0<ε):ENNReal.ofReal (η-ε)≤
      ∫⁻x in Ioo 0 s,‖deriv g x‖ₑ*rectMetric U Q K (g x):=by
    obtain ⟨t,ht,hout'⟩:∃t∈Ioo r e,g t∉inner U Q K ε:=by
      by_contra! hAll
      have ht:Tendsto g (𝓝[<] e) (𝓝 (g e)):=
        ((gd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds (hsub he.1))).tendsto).mono_left nhdsWithin_le_nhds
      have hh:IsClosed (inner U Q K ε):=(inner_compact H hε).isClosed
      have hg:∀ᶠ x in 𝓝[<] e,g x∈inner U Q K ε:=by
        filter_upwards [Ioo_mem_nhdsLT hre] with x hx using hAll x hx
      exact he.2 (hh.mem_of_tendsto ht hg).1
    have htI:t∈Ipar:=⟨hr.1.trans ht.1,(ht.2.trans_le he.1.2).trans hs.2⟩
    have htU:g t∈U:=hD ⟨ht.1.le,ht.2⟩
    have hG:MapsTo g (Icc r t) U:=fun x hx=>hD ⟨hx.1,hx.2.trans_lt ht.2⟩
    have hR:Q (g t)∉Rin K ε:=fun h=>hout' ⟨htU,h⟩
    have hCase:(Q (g t)).re<ε∨K-ε<(Q (g t)).re∨(Q (g t)).im<ε∨1-ε<(Q (g t)).im:=by
      by_contra! h
      exact hR ⟨⟨h.1,h.2.1⟩,h.2.2.1,h.2.2.2⟩
    have hStart:Q (g r)∈Rin K η:=hin.2
    have hLen(φ:ℂ→L[ℝ] ℝ)(hφ:∀z,|φ z|≤‖z‖):ENNReal.ofReal |φ (Q (g t))-φ (Q (g r))|≤
        ∫⁻x in Ioo 0 s,‖deriv g x‖ₑ*rectMetric U Q K (g x):=
      (actual_rect_coordinate_subsegment H gd hr.1 ht.1 htI.2 hG φ hφ).trans
        (lintegral_mono_set (Ioo_subset_Ioo hr.1.le (ht.2.le.trans he.1.2)))
    rcases hCase with h|h|h|h
    · refine (ENNReal.ofReal_le_ofReal ?_).trans (hLen reCLM abs_re_le_norm)
      change η-ε≤|(Q (g t)).re-(Q (g r)).re|
      exact le_trans (by linarith [hStart.1.1]) (neg_le_abs _)
    · refine (ENNReal.ofReal_le_ofReal ?_).trans (hLen reCLM abs_re_le_norm)
      change η-ε≤|(Q (g t)).re-(Q (g r)).re|
      exact le_trans (by linarith [hStart.1.2]) (le_abs_self _)
    · refine (ENNReal.ofReal_le_ofReal ?_).trans (hLen imCLM abs_im_le_norm)
      change η-ε≤|(Q (g t)).im-(Q (g r)).im|
      exact le_trans (by linarith [hStart.2.1]) (neg_le_abs _)
    · refine (ENNReal.ofReal_le_ofReal ?_).trans (hLen imCLM abs_im_le_norm)
      change η-ε≤|(Q (g t)).im-(Q (g r)).im|
      exact le_trans (by linarith [hStart.2.2]) (le_abs_self _)
  refine le_of_tendsto (f:=fun ε:ℝ=>ENNReal.ofReal (η-ε)) (x:=𝓝[>] (0:ℝ)) ?_
    (by filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε)
  have hc:Continuous (fun ε:ℝ=>ENNReal.ofReal (η-ε)):=ENNReal.continuous_ofReal.comp (by fun_prop)
  simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))

end GeneralMultibrot.ActualDLSeriesMetric

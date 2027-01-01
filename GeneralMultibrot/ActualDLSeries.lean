/-
Private general-degree Multibrot, DL-waves Lemma 4. Actual overlapping
series law for physical smooth curve families and literal conformal
rectangle. The early arc may traverse the main rectangle repeatedly.
-/
module
public import GeneralMultibrot.ActualDLSeriesLength

@[expose] public section
open Set Filter Topology Complex Function Metric MeasureTheory
open scoped ENNReal
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.FoliatedRectangleFlow (Bx isOpen_Bx)
open GeneralMultibrot.ActualSmoothSubsegmentLength
noncomputable section
namespace GeneralMultibrot.ActualDLSeriesMetric
set_option maxHeartbeats 2800000

variable {K:ℝ}{U:Set ℂ}{Q q:ℂ→ℂ}

/-- A genuine actual smooth subsegment joining the base and roof of
the embedded rectangle spends at least one unit in the actual
pulled-back flat metric. The two one-sided approach conditions are
expressed with actual interior points; no LC or endpoint extension. -/
theorem actual_rect_crossing_length (H:PhysicalRect K U Q q)
    {g:ℝ→ℂ}(gd:DifferentiableOn ℝ g Ipar){s e:ℝ}
    (hs:0≤s)(hse:s<e)(he:e≤1)(hU:MapsTo g (Ioo s e) U)
    (hLo:∀t>0,∃r∈Ioo s e,(Q (g r)).im<t)
    (hHi:∀t<1,∃r∈Ioo s e,t<(Q (g r)).im):
    1≤∫⁻r in Ioo s e,‖deriv g r‖ₑ*rectMetric U Q K (g r):=by
  obtain ⟨sd,hLen⟩:=actual_smooth_subsegment_length gd hs hse he (rectMetric_meas H)
  let τ:ℝ→ℝ:=fun t=>s+t*(e-s)
  let f:=g∘τ
  have τImg:τ '' Ipar=Ioo s e:=actual_affine_interval_image hse
  have fm:MapsTo f Ipar U:=fun t ht=>hU (τImg ▸ mem_image_of_mem τ ht)
  let F:=Q∘f
  have Fd:DifferentiableOn ℝ F Ipar:=(H.Qd.restrictScalars ℝ).comp sd fm
  have Fm:MapsTo F Ipar (Bx K):=H.Qm.comp fm
  rw [←hLen]
  unfold rectMetric
  rw [actual_pulled_flat_length H.op (isOpen_Bx K) H.Qd sd fm]
  apply unit_of_coordinate Fd (isOpen_Bx K).measurableSet imCLM abs_im_le_norm (a:=0)
  intro u hu
  have hu1:u<1:=by simpa using hu.2
  obtain ⟨x,hx,hxlo⟩:=hLo u hu.1
  obtain ⟨y,hy,hyhi⟩:=hHi u hu1
  obtain ⟨a,ha,hae⟩:=show x∈τ '' Ipar from τImg.symm ▸ hx
  obtain ⟨b,hb,hbe⟩:=show y∈τ '' Ipar from τImg.symm ▸ hy
  have hlo:(F a).im<u:=by change (Q (g (τ a))).im<u;rw [hae];exact hxlo
  have hhi:u<(F b).im:=by change u<(Q (g (τ b))).im;rw [hbe];exact hyhi
  obtain ⟨t,ht,hval⟩:=isPreconnected_Ioo.intermediate_value ha hb
    (continuous_im.comp_continuousOn Fd.continuousOn) ⟨hlo.le,hhi.le⟩
  exact ⟨t,⟨ht,Fm ht⟩,hval⟩

/-- True ordered physical curve data: a prior inserted subarc
belongs to Γ, then the path is outside the embedded rectangle at
the split time, then a genuine base-to-roof crossing. -/
def SeriesPath (Γ:Set (Curve Ipar ℂ))(U:Set ℂ)(Q:ℂ→ℂ)
    (γ:Curve Ipar ℂ):Prop:=
  ∃ (g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar),γ=smoothCurve g gd.continuousOn∧
    ∃ s∈Ipar, g s∉U∧
      (∃a b:ℝ,0≤a∧a<b∧b≤s∧
        ∃ld:DifferentiableOn ℝ (fun t:ℝ=>g (a+t*(b-a))) Ipar,
          smoothCurve (fun t:ℝ=>g (a+t*(b-a))) ld.continuousOn∈Γ)∧
      (∃ e:ℝ,s<e∧e≤1∧MapsTo g (Ioo s e) U∧
        (∀t>0,∃r∈Ioo s e,(Q (g r)).im<t)∧
        (∀t<1,∃r∈Ioo s e,t<(Q (g r)).im))

/-- The actual combined metric gives every such physical path
length at least 1+η. The early subarc either entirely misses the
inner core, in which case admissibility of σ applies, or hits the
inner core and must leave the whole rectangle before the later
crossing. Thus overlapping supports are handled without assuming a
disjointness false for general almost-periodic rectangles. -/
theorem actual_series_path_length (H:PhysicalRect K U Q q)
    {η:ℝ}(hη:0<η){Γ:Set (Curve Ipar ℂ)}{σ:ℂ→ℝ≥0∞}
    (hσ:admissible Γ σ){γ:Curve Ipar ℂ}(hγ:SeriesPath Γ U Q γ):
    ENNReal.ofReal (1+η)≤length γ (seriesMetric U Q K η σ):=by
  obtain ⟨g,gd,rfl,s,hs,hout,⟨a,b,ha,hab,hbs,ld,hL⟩,e,hse,he,hTail,hLo,hHi⟩:=hγ
  let ρ:=seriesMetric U Q K η σ
  let m:=rectMetric U Q K
  let G:=inner U Q K η
  have hρ:Measurable ρ:=seriesMetric_meas H hη hσ.1
  have hm:Measurable m:=rectMetric_meas H
  have h₁:ENNReal.ofReal η≤∫⁻t in Ioo 0 s,‖deriv g t‖ₑ*ρ (g t):=by
    by_cases hin:∃r∈Ioo a b,g r∈G
    · obtain ⟨r,hr,hrG⟩:=hin
      have hrI:r∈Ipar:=⟨ha.trans_lt hr.1,(hr.2.trans_le hbs).trans hs.2⟩
      refine (actual_rect_exit_length H gd hη hrI hs (hr.2.trans_le hbs) hrG hout).trans ?_
      exact lintegral_mono fun t=>mul_le_mul_right (le_self_add (a:=m (g t))) _
    · push_neg at hin
      obtain ⟨_,hLL⟩:=actual_smooth_subsegment_length gd ha hab (hbs.trans hs.2.le) hσ.1
      have hL₁:1≤∫⁻t in Ioo a b,‖deriv g t‖ₑ*σ (g t):=by
        rw [←hLL];exact hσ.2 _ hL
      have hmul:ENNReal.ofReal η≤ENNReal.ofReal η*(∫⁻t in Ioo a b,‖deriv g t‖ₑ*σ (g t)):=by
        simpa using mul_le_mul_right hL₁ (ENNReal.ofReal η)
      refine hmul.trans ?_
      rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (setLIntegral_mono' measurableSet_Ioo (fun t ht=>?_)).trans (lintegral_mono_set (Ioo_subset_Ioo ha hbs))
      have hGt:g t∈Gᶜ:=hin t ht
      change ENNReal.ofReal η * (‖deriv g t‖ₑ*σ (g t))≤‖deriv g t‖ₑ*ρ (g t)
      rw [show ρ (g t)=m (g t)+ENNReal.ofReal η*σ (g t) from by
        simp [ρ,seriesMetric,m,G,hGt]]
      calc
        _=‖deriv g t‖ₑ*(ENNReal.ofReal η*σ (g t)):=by ring
        _≤_:=mul_le_mul_right le_add_self _
  have h₂:1≤∫⁻t in Ioo s 1,‖deriv g t‖ₑ*ρ (g t):=by
    refine (actual_rect_crossing_length H gd hs.1.le hse he hTail hLo hHi).trans
      ((lintegral_mono_set (Ioo_subset_Ioo le_rfl he)).trans ?_)
    exact lintegral_mono fun t=>mul_le_mul_right (le_self_add (a:=m (g t))) _
  have hd:Disjoint (Ioo (0:ℝ) s) (Ioo s 1):=disjoint_left.mpr fun t ht ht'=>lt_asymm ht.2 ht'.1
  rw [actual_smooth_length_integral gd hρ,add_comm,ENNReal.ofReal_add hη.le zero_le_one,ENNReal.ofReal_one]
  refine (add_le_add h₁ h₂).trans ?_
  rw [←lintegral_union measurableSet_Ioo hd]
  exact lintegral_mono_set (union_subset (Ioo_subset_Ioo_right hs.2.le) (Ioo_subset_Ioo_left hs.1.le))

/-- For a physical family with lengths ≥L, width times L² is at
most the energy of the metric. No compactness of the family. -/
lemma width_times_len_square {Γ:Set (Curve Ipar ℂ)}{ρ:ℂ→ℝ≥0∞}
    (hρ:Measurable ρ){L:ℝ}(hL:0<L)(hLen:∀γ∈Γ,ENNReal.ofReal L≤length γ ρ):
    width volume Γ*ENNReal.ofReal (L^2)≤∫⁻z,ρ z^2:=by
  let σ:ℂ→ℝ≥0∞:=fun z=>ENNReal.ofReal L⁻¹*ρ z
  have hσ:admissible Γ σ:=by
    refine ⟨hρ.const_mul _,fun γ hγ=>?_⟩
    change 1≤∫⁻ t,ENNReal.ofReal L⁻¹*ρ (γ.path t) ∂γ.len
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (le_of_eq ?_).trans (mul_le_mul_right (hLen γ hγ) _)
    rw [←ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ hL.ne',ENNReal.ofReal_one]
  have hArea:=width_le_area (ν:=volume) hσ
  change width volume Γ≤∫⁻z,(ENNReal.ofReal L⁻¹*ρ z)^2 at hArea
  simp only [mul_pow] at hArea
  rw [lintegral_const_mul' _ _ (by simp)] at hArea
  calc
    _≤(ENNReal.ofReal L⁻¹^2*(∫⁻z,ρ z^2))*ENNReal.ofReal (L^2):=mul_le_mul_left hArea _
    _=(ENNReal.ofReal L⁻¹^2*ENNReal.ofReal (L^2))*(∫⁻z,ρ z^2):=by ring
    _=_:=by rw [←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul (by positivity),
      ←mul_pow,inv_mul_cancel₀ hL.ne'];simp

/-- Genuine physical DL series law, no disjoint-support assumption.
The lower bound is uniform in every conformal embedding, both
source and target widths are actual parametric metric widths. -/
theorem actual_overlapping_series_law (H:PhysicalRect K U Q q)
    (hK:1≤K){δ:ℝ}(hδ:0<δ)(hδ':δ<1/4){Γ G:Set (Curve Ipar ℂ)}
    (hG:ENNReal.ofReal ((1-δ)*K)≤width volume G)
    (hPaths:∀γ∈G,SeriesPath Γ U Q γ):
    ENNReal.ofReal (K/(100*δ))≤width volume Γ:=by
  unfold width
  refine le_iInf fun σ=>?_
  let A:=∫⁻z,σ.val z^2
  by_cases hAt:A=⊤
  · change _≤A;rw [hAt];exact le_top
  change _≤A
  refine ENNReal.ofReal_le_of_le_toReal (actual_series_scalar hK hδ hδ' ENNReal.toReal_nonneg ?_)
  intro η t hη hη' ht
  let ρ:=seriesMetric U Q K η σ.val
  have hρ:Measurable ρ:=seriesMetric_meas H hη σ.prop.1
  have hLen:∀γ∈G,ENNReal.ofReal (1+η)≤length γ ρ:=
    fun γ hγ=>actual_series_path_length H hη σ.prop (hPaths γ hγ)
  have hW:=width_times_len_square hρ (show 0<1+η by linarith) hLen
  have hE:=actual_series_metric_energy H hK hη hη' ht σ.prop.1
  have hK0:0≤K:=H.pos.le
  have hδ0:0≤1-δ:=by linarith
  have hNum:ENNReal.ofReal ((1-δ)*K*(1+η)^2)≤
      ENNReal.ofReal (K+η*t*(4*η*K)+(η/t+η^2)*A.toReal):=by
    rw [ENNReal.ofReal_mul (by positivity : 0<=(1-δ)*K),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity :0≤η*t),ENNReal.ofReal_mul (by positivity :0≤η/t+η^2),
      ENNReal.ofReal_toReal hAt]
    exact ((mul_le_mul_left hG _).trans hW).trans hE
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hNum

end GeneralMultibrot.ActualDLSeriesMetric

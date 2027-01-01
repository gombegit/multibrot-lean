/-
Private general-degree Multibrot. The overlapping physical series
law needs only unit flat metric length on the actual later part.
This permits the middle lift to leave and return to the embedded
canonical core; no false full base-to-roof confinement hypothesis.
-/
module
public import GeneralMultibrot.ActualDLSeries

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

/-- The physically relevant earlier/later split. The earlier
portion ends outside the open rectangle. Only actual flat
length at least one on the later part is required; the path
may leave and reenter the core (for AL central trimmed leaves). -/
def SeriesMetricPath (Γ:Set (Curve Ipar ℂ))(U:Set ℂ)(Q:ℂ→ℂ)(K:ℝ)
    (γ:Curve Ipar ℂ):Prop:=
  ∃ (g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar),γ=smoothCurve g gd.continuousOn∧
    ∃ s∈Ipar,g s∉U∧
      (∃a b:ℝ,0≤a∧a<b∧b≤s∧
        ∃ld:DifferentiableOn ℝ (fun t:ℝ=>g (a+t*(b-a))) Ipar,
          smoothCurve (fun t:ℝ=>g (a+t*(b-a))) ld.continuousOn∈Γ)∧
      1≤∫⁻t in Ioo s 1,‖deriv g t‖ₑ*rectMetric U Q K (g t)

theorem actual_series_path_to_metric (H:PhysicalRect K U Q q)
    {Γ:Set (Curve Ipar ℂ)}{γ:Curve Ipar ℂ}(hγ:SeriesPath Γ U Q γ):
    SeriesMetricPath Γ U Q K γ:=by
  obtain ⟨g,gd,rfl,s,hs,hout,hPrev,e,hse,he,hTail,hLo,hHi⟩:=hγ
  exact ⟨g,gd,rfl,s,hs,hout,hPrev,
    (actual_rect_crossing_length H gd hs.1.le hse he hTail hLo hHi).trans
      (lintegral_mono_set (Ioo_subset_Ioo le_rfl he))⟩

/-- Actual series-path metric bound, with no middle rectangle
confinement assumption. -/
theorem actual_series_metric_path_length (H:PhysicalRect K U Q q)
    {η:ℝ}(hη:0<η){Γ:Set (Curve Ipar ℂ)}{σ:ℂ→ℝ≥0∞}
    (hσ:admissible Γ σ){γ:Curve Ipar ℂ}(hγ:SeriesMetricPath Γ U Q K γ):
    ENNReal.ofReal (1+η)≤length γ (seriesMetric U Q K η σ):=by
  obtain ⟨g,gd,rfl,s,hs,hout,⟨a,b,ha,hab,hbs,ld,hL⟩,hTail⟩:=hγ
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
    refine hTail.trans ?_
    exact lintegral_mono fun t=>mul_le_mul_right (le_self_add (a:=m (g t))) _
  have hd:Disjoint (Ioo (0:ℝ) s) (Ioo s 1):=disjoint_left.mpr fun t ht ht'=>lt_asymm ht.2 ht'.1
  rw [actual_smooth_length_integral gd hρ,add_comm,ENNReal.ofReal_add hη.le zero_le_one,ENNReal.ofReal_one]
  refine (add_le_add h₁ h₂).trans ?_
  rw [←lintegral_union measurableSet_Ioo hd]
  exact lintegral_mono_set (union_subset (Ioo_subset_Ioo_right hs.2.le) (Ioo_subset_Ioo_left hs.1.le))

theorem actual_overlapping_series_metric_law (H:PhysicalRect K U Q q)
    (hK:1≤K){δ:ℝ}(hδ:0<δ)(hδ':δ<1/4){Γ G:Set (Curve Ipar ℂ)}
    (hG:ENNReal.ofReal ((1-δ)*K)≤width volume G)
    (hPaths:∀γ∈G,SeriesMetricPath Γ U Q K γ):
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
    fun γ hγ=>actual_series_metric_path_length H hη σ.prop (hPaths γ hγ)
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

/-
Private general-degree Multibrot. Actual arbitrary smooth proper
arc landing at a prescribed real endpoint crosses the annular
point bands, and the corresponding metric length is bounded
below. Used for the closed interval endpoints of DL near arcs,
not just for selected vertical canonical leaf mass.
-/
module
public import GeneralMultibrot.CanonicalActualPointEndpointNull
public import GeneralMultibrot.ActualDLFarArcs

@[expose] public section
open Set Filter Topology Complex Function Metric MeasureTheory unitInterval
open scoped ENNReal
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualSmoothSubsegmentLength
open GeneralMultibrot.CanonicalIdeal (pointRadius pointBand pointBandMetric pointRadius_pos pointRadius_strictAnti pointRadius_succ pointBand_open pointBandMetric_meas actual_either_landed_path_crosses_band)
noncomputable section
namespace GeneralMultibrot.ActualDLPointBandLength
set_option maxHeartbeats 1900000
abbrev Ipar:=Ioo (0:ℝ) 1

/-- Actual compact completed path for the given true endpoint
limits, regardless of local connectivity of the projected compact. -/
theorem actual_completed_smooth_path {g:ℝ→ℂ}(gd:DifferentiableOn ℝ g Ipar)
    {x y:ℂ}(h0:Tendsto g (𝓝[>] (0:ℝ)) (𝓝 x))(h1:Tendsto g (𝓝[<] (1:ℝ)) (𝓝 y)):
    ∃α:Path x y,∀t∈Ioo (0:unitInterval) 1,α t=g t:=by
  let f:=TauCeti.extendIoo (0:ℝ) 1 x y g
  have fc:ContinuousOn f (Icc (0:ℝ) 1):=TauCeti.continuousOn_Icc_extendIoo gd.continuousOn h0 h1
  let α:Path x y:={
    toContinuousMap:=⟨fun t=>f t,continuousOn_iff_continuous_domRestrict.mp fc⟩
    source':=TauCeti.extendIoo_apply_of_le_left le_rfl
    target':=TauCeti.extendIoo_apply_of_left_lt_of_right_le one_pos le_rfl}
  exact ⟨α,fun t ht=>TauCeti.extendIoo_apply_of_mem_Ioo ht⟩

/-- An actual coordinate interval between two interior time
points is covered by a genuine smooth subarc in its physical
annular band. General measurable band B and either coordinate. -/
theorem actual_band_coordinate_length {g:ℝ→ℂ}(gd:DifferentiableOn ℝ g Ipar)
    {B:Set ℂ}(hB:MeasurableSet B){a b:ℝ}(ha:a∈Ipar)(hb:b∈Ipar)(hab:a<b)
    (hG:MapsTo g (Ioo a b) B)(φ:ℂ→L[ℝ] ℝ)(hφ:∀z,|φ z|≤‖z‖):
    ENNReal.ofReal |φ (g b)-φ (g a)|≤length (smoothCurve g gd.continuousOn) (flatMetric B):=by
  let u:=min (φ (g a)) (φ (g b))
  let v:=max (φ (g a)) (φ (g b))
  have hc:ContinuousOn (φ∘g) (Icc a b):=φ.continuous.comp_continuousOn (gd.continuousOn.mono (fun t ht=>⟨ha.1.trans_le ht.1,ht.2.trans_lt hb.2⟩))
  have hSub:Ioo u v⊆(φ∘g) '' (Ipar∩g ⁻¹'B):=by
    intro z hz
    have h0:a∈Icc a b:=⟨le_rfl,hab.le⟩
    have h1:b∈Icc a b:=⟨hab.le,le_rfl⟩
    obtain ⟨t,ht,hVal⟩:∃t∈Icc a b,(φ∘g) t=z:=by
      rcases le_total (φ (g a)) (φ (g b)) with h|h
      · apply isPreconnected_Icc.intermediate_value h0 h1 hc
        change φ (g a)≤z∧z≤φ (g b)
        simpa [u,v,min_eq_left h,max_eq_right h] using Ioo_subset_Icc_self hz
      · apply isPreconnected_Icc.intermediate_value h1 h0 hc
        change φ (g b)≤z∧z≤φ (g a)
        simpa [u,v,min_eq_right h,max_eq_left h] using Ioo_subset_Icc_self hz
    have ht0:t≠a:=by
      intro e;rw [e] at hVal
      change φ (g a)=z at hVal
      rcases le_total (φ (g a)) (φ (g b)) with h|h
      · have he:=hz.1;change min (φ (g a)) (φ (g b))<z at he;rw [min_eq_left h,←hVal] at he;exact lt_irrefl _ he
      · have he:=hz.2;change z<max (φ (g a)) (φ (g b)) at he;rw [max_eq_left h,←hVal] at he;exact lt_irrefl _ he
    have ht1:t≠b:=by
      intro e;rw [e] at hVal
      change φ (g b)=z at hVal
      rcases le_total (φ (g a)) (φ (g b)) with h|h
      · have he:=hz.2;change z<max (φ (g a)) (φ (g b)) at he;rw [max_eq_right h,←hVal] at he;exact lt_irrefl _ he
      · have he:=hz.1;change min (φ (g a)) (φ (g b))<z at he;rw [min_eq_right h,←hVal] at he;exact lt_irrefl _ he
    have htO:t∈Ioo a b:=⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),lt_of_le_of_ne ht.2 ht1⟩
    exact ⟨t,⟨⟨ha.1.trans htO.1,htO.2.trans hb.2⟩,hG htO⟩,hVal⟩
  have hL:volume (Ioo u v)≤length (smoothCurve g gd.continuousOn) (flatMetric B):=
    (measure_mono hSub).trans (coordinate_image_length gd hB φ hφ)
  rw [Real.volume_Ioo] at hL
  have he:v-u=|φ (g b)-φ (g a)|:=by
    dsimp [u,v]
    rcases le_total (φ (g a)) (φ (g b)) with h|h
    · rw [max_eq_right h,min_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [max_eq_left h,min_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)];ring
  rwa [he] at hL

/-- At least half a unit in the genuine radius-normalized point
band, whenever the actual arc lands at p and reaches its outer
radius. The metric energy of the band is fixed. -/
theorem actual_smooth_point_band {g:ℝ→ℂ}(gd:DifferentiableOn ℝ g Ipar)
    {x y p:ℂ}(h0:Tendsto g (𝓝[>] (0:ℝ)) (𝓝 x))(h1:Tendsto g (𝓝[<] (1:ℝ)) (𝓝 y))
    (hEnd:x=p∨y=p)(j:ℕ){w:ℝ}(hw:w∈Ipar)(hwR:pointRadius j≤dist (g w) p):
    (1:ℝ≥0∞)/2≤length (smoothCurve g gd.continuousOn) (pointBandMetric p j):=by
  obtain ⟨α,hα⟩:=actual_completed_smooth_path gd h0 h1
  let w':unitInterval:=⟨w,hw.1.le,hw.2.le⟩
  have hw':w'∈Ioo (0:unitInterval) 1:=hw
  have hwR':pointRadius j≤dist (α w') p:=by rw [hα _ hw'];exact hwR
  obtain ⟨a,b,ha,hab,hb,hEnds,hBand⟩:=actual_either_landed_path_crosses_band α hEnd
    (pointRadius_pos (j+1)) (pointRadius_strictAnti (Nat.lt_succ_self j)) hw' hwR'
  have haI:a∈Ioo (0:unitInterval) 1:=⟨ha,hab.trans hb⟩
  have hbI:b∈Ioo (0:unitInterval) 1:=⟨ha.trans hab,hb⟩
  have haR:(a:ℝ)∈Ipar:=haI
  have hbR:(b:ℝ)∈Ipar:=hbI
  have habR:(a:ℝ)<(b:ℝ):=hab
  have hBand':MapsTo g (Ioo (a:ℝ) (b:ℝ)) (pointBand p j):=by
    intro t ht
    let t':unitInterval:=⟨t,haR.1.le.trans ht.1.le,ht.2.le.trans hbR.2.le⟩
    have ht':t'∈Ioo a b:=ht
    have htI:t'∈Ioo (0:unitInterval) 1:=⟨ha.trans ht'.1,ht'.2.trans hb⟩
    have h:=hBand _ ht'
    rw [hα _ htI] at h;exact h
  have hDist:pointRadius j/2≤dist (g a) (g b):=by
    rw [←hα _ haI,←hα _ hbI]
    rcases hEnds with ⟨hA,hB⟩|⟨hA,hB⟩
    · have h:=dist_triangle (α b) (α a) p
      rw [hA,hB,pointRadius_succ,dist_comm (α b) (α a)] at h
      linarith
    · have h:=dist_triangle (α a) (α b) p
      rw [hA,hB,pointRadius_succ] at h
      linarith
  have hSum:pointRadius j/2≤|(g b).re-(g a).re|+|(g b).im-(g a).im|:=by
    rw [dist_comm,dist_eq_norm] at hDist
    have h:=norm_le_abs_re_add_abs_im (g b-g a)
    rw [sub_re,sub_im] at h
    exact hDist.trans h
  have hOne:ENNReal.ofReal (pointRadius j/4)≤length (smoothCurve g gd.continuousOn) (flatMetric (pointBand p j)):=by
    by_cases hR:pointRadius j/4≤|(g b).re-(g a).re|
    · exact (ENNReal.ofReal_le_ofReal hR).trans
       (actual_band_coordinate_length gd (pointBand_open p j).measurableSet haR hbR habR hBand' reCLM abs_re_le_norm)
    · exact (ENNReal.ofReal_le_ofReal (show pointRadius j/4≤|(g b).im-(g a).im| by linarith)).trans
       (actual_band_coordinate_length gd (pointBand_open p j).measurableSet haR hbR habR hBand' imCLM abs_im_le_norm)
  have hEq:pointBandMetric p j=fun z=>ENNReal.ofReal (2/pointRadius j)*flatMetric (pointBand p j) z:=by
    funext z;by_cases hz:z∈pointBand p j <;> simp [pointBandMetric,flatMetric,hz]
  rw [hEq]
  change _≤∫⁻ t,ENNReal.ofReal (2/pointRadius j)*flatMetric (pointBand p j) (g t) ∂(smoothCurve g gd.continuousOn).len
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  change _≤ENNReal.ofReal (2/pointRadius j)*length (smoothCurve g gd.continuousOn) (flatMetric (pointBand p j))
  refine (le_of_eq ?_).trans (mul_le_mul_right hOne _)
  rw [←ENNReal.ofReal_mul (div_nonneg (by norm_num) (pointRadius_pos j).le)]
  have he:(2/pointRadius j)*(pointRadius j/4)=(1:ℝ)/2:=by field_simp [(pointRadius_pos j).ne'];ring
  rw [he,ENNReal.ofReal_div_of_pos zero_lt_two];simp

end GeneralMultibrot.ActualDLPointBandLength

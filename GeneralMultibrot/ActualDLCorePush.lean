/-
Private general-degree Multibrot. Supporting physical metric push
for DL two-wave crossing: actual square-sum pushdown preserves
energy and stays inside the genuine image of its designated support.
-/
module
public import GeneralMultibrot.ActualDLSmoothMetricPush

@[expose] public section
open Set Filter Topology Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.PhysicalHolomorphicWidth GeneralMultibrot.HolomorphicImmersionArea
open GeneralMultibrot.LocalPathWidthTransfer GeneralMultibrot.CoverPathWidthTransfer
open GeneralMultibrot.GaloisModulus
noncomputable section
namespace GeneralMultibrot.ActualDLCorePush
set_option maxHeartbeats 2100000
abbrev Ipar:=Ioo (0:ℝ) 1

/-- An actual prescribed supported Borel density is pushed through
the physical holomorphic local immersion with exact energy. Its
physical support is contained in the genuine image of the original
support, even with infinitely many other sheets. -/
theorem actual_supported_metric_push {U E:Set ℂ}(hU:IsOpen U)
    {P:ℂ→ℂ}(Pd:DifferentiableOn ℂ P U)(Pn:∀z∈U,deriv P z≠0)
    {ρ:ℂ→ℝ≥0∞}(hρ:Measurable ρ)(hOff:∀z∈U,z∉E→ρ z=0):
    ∃σ:ℂ→ℝ≥0∞,Measurable σ∧(∫⁻z,σ z^2)=∫⁻z in U,ρ z^2∧
      (∀z∉P '' (U∩E),σ z=0)∧
      ∀(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar U),
        length (smoothCurve g gd.continuousOn) ρ≤
          length (smoothCurve (P ∘ g) (Pd.continuousOn.comp gd.continuousOn gm)) σ:=by
  letI:PolishSpace U:=hU.polishSpace
  let p:U→ℂ:=fun z=>P z
  have hp:Continuous p:=continuousOn_iff_continuous_domRestrict.mp Pd.continuousOn
  have hl:=actual_holomorphic_local_inj hU Pd Pn
  let w:U→ℝ≥0∞:=fun z=>scale P z
  have hw:Measurable w:=(scale_measurable P).comp measurable_subtype_coe
  have hw0(z:U):w z≠0:=by simpa [w,scale] using Pn z z.2
  have hwt(z:U):w z≠⊤:=by simp [w,scale]
  let r:U→ℝ≥0∞:=fun z=>ρ z
  let τ:U→ℝ≥0∞:=fun z=>r z*(w z)⁻¹
  have hr:Measurable r:=hρ.comp measurable_subtype_coe
  have hτ:Measurable τ:=hr.mul hw.inv
  have he(z:U):τ z*w z=r z:=by dsimp [τ];rw [mul_assoc,ENNReal.inv_mul_cancel (hw0 z) (hwt z),mul_one]
  let σ:=squarePush p τ
  have hσ:Measurable σ:=ENNReal.continuous_rpow_const.measurable.comp
    (local_fiber_measurable hp hl (hτ.pow_const 2))
  have hEnergy:(∫⁻z,σ z^2)=∫⁻z,r z^2 ∂physicalArea U:=by
    calc
      _=∫⁻z,(τ z)^2 ∂localArea hp hl volume:=by
        simp only [σ,squarePush_sq]
        exact local_integral_fiber hp hl volume (hτ.pow_const 2)
      _=_:=by
        rw [sheet_area_eq_jacobian hU Pd hp hl]
        change (∫⁻z,(τ z)^2 ∂(physicalArea U).withDensity (fun z=>(w z)^2))=_
        rw [lintegral_withDensity_eq_lintegral_mul _ (hw.pow_const 2) (g:=fun z=>(τ z)^2) (hτ.pow_const 2)]
        apply lintegral_congr;intro z
        change w z^2*τ z^2=r z^2
        rw [mul_comm,←mul_pow,he]
  have hSupp(z:ℂ)(hz:z∉P '' (U∩E)):σ z=0:=by
    have ht(a:U)(ha:a∈p ⁻¹' {z}):τ a=0:=by
      have hE:(a:ℂ)∉E:=fun h=>hz ⟨a,⟨a.2,h⟩,ha⟩
      simp [τ,r,hOff _ a.2 hE]
    have hh:fiberMass p (fun a=>(τ a)^2) z=0:=by
      unfold fiberMass
      calc
        (∫⁻a in p ⁻¹' {z},(τ a)^2 ∂Measure.count)=(∫⁻a in p ⁻¹' {z},(0:ℝ≥0∞) ∂Measure.count):=setLIntegral_congr_fun
           (isClosed_singleton.preimage hp).measurableSet (fun a ha=>by rw [ht a ha,zero_pow two_ne_zero])
        _=0:=lintegral_zero
    simp [σ,squarePush,hh,ENNReal.zero_rpow_of_pos (by norm_num:(0:ℝ)<1/2)]
  refine ⟨σ,hσ,?_,hSupp,?_⟩
  · rw [hEnergy]
    exact lintegral_subtype_comap hU.measurableSet (fun z=>ρ z^2)
  · intro g gd gm
    let β:=smoothCurveIn g gd.continuousOn gm
    have hLen:length β r=length (scaleCurve w β) τ:=by rw [length_scale hw hτ,funext he]
    calc
      _=length β r:=rfl
      _=length (scaleCurve w β) τ:=hLen
      _≤length (ParametricWidth.project hp (scaleCurve w β)) σ:=by
        unfold length ParametricWidth.project σ
        exact lintegral_mono fun t=>local_le_squarePush τ ((scaleCurve w β).path t)
      _=_:=by rw [show w=(fun z:U=>scale P z) from rfl,smooth_projection_scale hU Pd hp gd gm]

/-- Disjoint genuine physical support images allow simultaneous
two-arc test metrics to be averaged with only HALF the energy of
a single same-width core. The arc pieces themselves need not be
disjoint as parameter intervals. -/
theorem actual_two_supported_cores {U E₁ E₂:Set ℂ}(hU:IsOpen U)
    {P:ℂ→ℂ}(Pd:DifferentiableOn ℂ P U)(Pn:∀z∈U,deriv P z≠0)
    (ρ₁ ρ₂:ℂ→ℝ≥0∞)(h₁:Measurable ρ₁)(h₂:Measurable ρ₂)
    (hoff₁:∀z∈U,z∉E₁→ρ₁ z=0)(hoff₂:∀z∈U,z∉E₂→ρ₂ z=0)
    (hDis:Disjoint (P '' (U∩E₁)) (P '' (U∩E₂)))
    {B:ℝ≥0∞}(hArea₁:(∫⁻z in U,ρ₁ z^2)≤B)(hArea₂:(∫⁻z in U,ρ₂ z^2)≤B)
    (Γ:Set (Curve Ipar ℂ))
    (hΓ:∀γ∈Γ,
      ∃(g₁ g₂:ℝ→ℂ)(d₁:DifferentiableOn ℝ g₁ Ipar)(d₂:DifferentiableOn ℝ g₂ Ipar)
        (m₁:MapsTo g₁ Ipar U)(m₂:MapsTo g₂ Ipar U),
      Subcurve γ (smoothCurve (P ∘ g₁) (Pd.continuousOn.comp d₁.continuousOn m₁))∧
      Subcurve γ (smoothCurve (P ∘ g₂) (Pd.continuousOn.comp d₂.continuousOn m₂))∧
      1≤length (smoothCurve g₁ d₁.continuousOn) ρ₁∧1≤length (smoothCurve g₂ d₂.continuousOn) ρ₂):
    width volume Γ≤B/2:=by
  obtain ⟨σ₁,s₁,ha₁,hs₁,hL₁⟩:=actual_supported_metric_push hU Pd Pn h₁ hoff₁
  obtain ⟨σ₂,s₂,ha₂,hs₂,hL₂⟩:=actual_supported_metric_push hU Pd Pn h₂ hoff₂
  let σ:ℂ→ℝ≥0∞:=fun z=>(1/2:ℝ≥0∞)*(σ₁ z+σ₂ z)
  have hσ:Measurable σ:=(s₁.add s₂).const_mul _
  have hAd:admissible Γ σ:=by
    refine ⟨hσ,?_⟩
    intro γ hγ
    obtain ⟨g₁,g₂,d₁,d₂,m₁,m₂,hsub₁,hsub₂,hg₁,hg₂⟩:=hΓ γ hγ
    have l₁:=hg₁.trans ((hL₁ g₁ d₁ m₁).trans (subcurve_length_le hsub₁ s₁))
    have l₂:=hg₂.trans ((hL₂ g₂ d₂ m₂).trans (subcurve_length_le hsub₂ s₂))
    unfold length σ
    rw [lintegral_const_mul' _ _ (by norm_num),lintegral_add_left (show Measurable (fun t:Ipar=>σ₁ (γ.path t)) from s₁.comp γ.path.continuous.measurable)]
    change 1≤(1/2:ℝ≥0∞)*(length γ σ₁+length γ σ₂)
    refine (show (1:ℝ≥0∞)=(1/2)*(1+1) by rw [one_div,show (1+1:ℝ≥0∞)=2 by norm_num,ENNReal.inv_mul_cancel (by norm_num) (by simp)]).le.trans (mul_le_mul_right (add_le_add l₁ l₂) _)
  refine (width_le_area hAd).trans ?_
  have he:∀z,(σ₁ z+σ₂ z)^2=σ₁ z^2+σ₂ z^2:=by
    intro z
    by_cases hz:z∈P '' (U∩E₁)
    · rw [hs₂ z (fun h=>disjoint_left.mp hDis hz h)];simp
    · rw [hs₁ z hz];simp
  change (∫⁻z,((1/2:ℝ≥0∞)*(σ₁ z+σ₂ z))^2)≤_
  simp only [mul_pow,he]
  rw [lintegral_const_mul' _ _ (by norm_num),lintegral_add_left (s₁.pow_const 2),ha₁,ha₂]
  refine (mul_le_mul_right (add_le_add hArea₁ hArea₂) _).trans_eq ?_
  rw [←two_mul]
  calc
    ((1/2:ℝ≥0∞)^2)*(2*B)=(((1/2:ℝ≥0∞)^2)*2)*B:=by ring
    _=B/2:=by
      have he:((1/2:ℝ≥0∞)^2)*2=(2:ℝ≥0∞)⁻¹:=by
        rw [one_div,pow_two,mul_assoc,ENNReal.inv_mul_cancel (by norm_num) (by simp),mul_one]
      rw [he,div_eq_mul_inv,mul_comm]

end GeneralMultibrot.ActualDLCorePush

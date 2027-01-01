/-
Private general-degree Multibrot. Actual physical W4 for smooth
curve families under a genuine finite local-degree holomorphic
map, and its specialization to genuine marked annular crossings.
-/
module
public import GeneralMultibrot.ActualDLSmoothMetricPush
public import GeneralMultibrot.ActualAnnularCrossWidth
public import GeneralMultibrot.ActualWidthSubadditivity

@[expose] public section
open Set Filter Topology Function Complex MeasureTheory
open scoped ENNReal
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.HolomorphicImmersionArea (physicalArea)
open GeneralMultibrot.PhysicalHolomorphicWidth
open GeneralMultibrot.AnnularTurnLift (AnnularStripCover)
open GeneralMultibrot.ActualAnnularCrossWidth (LiftedCross actual_annular_cross_width_upper)
noncomputable section
namespace GeneralMultibrot.ActualDLSmoothPullback
set_option maxHeartbeats 1800000
abbrev Ipar:=Ioo (0:ℝ) 1

/-- Actual finite-sheet pullback W4 for smoothly parametrized
PHYSICAL curves. The target curves are the genuine analytic
images, not a count of possible lifts or an abstract width. -/
theorem actual_smooth_pullback_width {U:Set ℂ}(hU:IsOpen U)
    {F:ℂ→ℂ}(Fd:DifferentiableOn ℂ F U)(Fn:∀z∈U,deriv F z≠0)
    (D:ℕ)(hD:0<D)(hFib:∀b:ℂ,((fun z:U=>F z) ⁻¹' {b}).encard≤D)
    (Γ Δ:Set (Curve Ipar ℂ))
    (hΓ:∀γ∈Γ,∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar U),
      γ=smoothCurve g gd.continuousOn∧
      smoothCurve (F∘g) (Fd.continuousOn.comp gd.continuousOn gm)∈Δ):
    width volume Γ≤(D:ℝ≥0∞)*width volume Δ:=by
  letI:PolishSpace U:=hU.polishSpace
  let hp:Continuous (fun z:U=>F z):=continuousOn_iff_continuous_restrict.1 Fd.continuousOn
  have hl:=actual_holomorphic_local_inj hU Fd Fn
  let Gi:Set (Curve Ipar U):={β|∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar U),
    β=smoothCurveIn g gd.continuousOn gm∧smoothCurve g gd.continuousOn∈Γ∧
      smoothCurve (F∘g) (Fd.continuousOn.comp gd.continuousOn gm)∈Δ}
  have idD:DifferentiableOn ℂ (id:ℂ→ℂ) U:=differentiable_id.differentiableOn
  have idC:Continuous (fun z:U=>(id:ℂ→ℂ) z):=continuous_subtype_val
  have idN:∀z∈U,deriv (id:ℂ→ℂ) z≠0:=by simp
  have idL:=actual_holomorphic_local_inj hU idD idN
  have h1:width volume Γ≤width (physicalArea U) Gi:=by
    refine actual_holomorphic_overflow_width hU idD idC idL Γ Gi ?_
    intro γ hγ
    obtain ⟨g,gd,gm,rfl,hFg⟩:=hΓ γ hγ
    refine ⟨smoothCurveIn g gd.continuousOn gm,⟨g,gd,gm,rfl,hγ,hFg⟩,?_⟩
    rw [smooth_projection_scale hU idD idC gd gm]
    exact ⟨ContinuousMap.id _,by simp⟩
  have h2:=actual_holomorphic_projection_width hU Fd hp hl D hD hFib Gi
  refine h1.trans (h2.trans (mul_le_mul_right (actual_width_mono ?_) _))
  rintro γ ⟨β,⟨α,hα,rfl⟩,rfl⟩
  obtain ⟨g,gd,gm,rfl,hg,hFg⟩:=hα
  rw [smooth_projection_scale hU Fd hp gd gm]
  exact hFg

/-- Physical nontrivial excursions whose actual projections have
honest complete peripheral annular crossing lifts. This is the
finite-local-degree cost, with no global iterate-period factor. -/
theorem actual_smooth_annular_pullback_width {U Y:Set ℂ}(hU:IsOpen U)
    {F P:ℂ→ℂ}(Fd:DifferentiableOn ℂ F U)(Fn:∀z∈U,deriv F z≠0)
    (D:ℕ)(hD:0<D)(hFib:∀b:ℂ,((fun z:U=>F z) ⁻¹' {b}).encard≤D)
    {h:ℝ}(A:AnnularStripCover h Y P)
    (Γ:Set (Curve Ipar ℂ))
    (hΓ:∀γ∈Γ,∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar U),
      γ=smoothCurve g gd.continuousOn∧
      LiftedCross A (smoothCurve (F∘g) (Fd.continuousOn.comp gd.continuousOn gm))):
    width volume Γ≤(D:ℝ≥0∞)*(ENNReal.ofReal h)⁻¹:=by
  let Δ:Set (Curve Ipar ℂ):={γ|LiftedCross A γ}
  exact (actual_smooth_pullback_width hU Fd Fn D hD hFib Γ Δ hΓ).trans
    (mul_le_mul_right (actual_annular_cross_width_upper A Δ fun _ h=>h) _)

end GeneralMultibrot.ActualDLSmoothPullback

/-
Private general-degree Multibrot. The true physical escaping and
nontrivial annular subcurve cost used in DL waves and the prior
series crossing family. Both finite W4 and unlimited-sheet W3
are explicit actual analytic projections.
-/
module
public import GeneralMultibrot.ActualDLSmoothPullback
public import GeneralMultibrot.ActualDLCoreLiftWidth
public import GeneralMultibrot.ActualDLWaveArcAssembly

@[expose] public section
open Set Filter Topology Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.AnnularTurnLift (AnnularStripCover)
open GeneralMultibrot.ActualAnnularCrossWidth
open GeneralMultibrot.ActualDLSmoothPullback
open GeneralMultibrot.ActualDLCoreLiftWidth
open GeneralMultibrot.ActualDLWaveArcAssembly (actual_subcurve_family_mono)
noncomputable section
namespace GeneralMultibrot.ActualDLAnnularEscape
set_option maxHeartbeats 2000000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- Escaping actual wave paths may include arbitrary earlier
nontrivial excursions; the subcurve after the last old filled
contact is enough. Its analytic image has the genuine complete
annular crossing lift. -/
theorem actual_escaping_subcurve_width {U Y:Set ℂ}(hU:IsOpen U)
    {F P:ℂ→ℂ}(Fd:DifferentiableOn ℂ F U)(Fn:∀z∈U,deriv F z≠0)
    (D:ℕ)(hD:0<D)(hFib:∀b:ℂ,((fun z:U=>F z)⁻¹' {b}).encard≤D)
    {h:ℝ}(A:AnnularStripCover h Y P)(Γ:Set (Curve Ipar ℂ))
    (hΓ:∀γ∈Γ,∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar U),
      Subcurve γ (smoothCurve g gd.continuousOn)∧
      LiftedCross A (smoothCurve (F∘g) (Fd.continuousOn.comp gd.continuousOn gm))):
    width volume Γ≤(D:ℝ≥0∞)*(ENNReal.ofReal h)⁻¹:=by
  let B:Set (Curve Ipar ℂ):={β|∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar U),
    β=smoothCurve g gd.continuousOn∧
      LiftedCross A (smoothCurve (F∘g) (Fd.continuousOn.comp gd.continuousOn gm))}
  refine (actual_subcurve_family_mono (Δ:=B) ?_).trans (actual_smooth_annular_pullback_width hU Fd Fn D hD hFib A B fun _ b=>b)
  intro γ hγ
  obtain ⟨g,gd,gm,hsub,hCross⟩:=hΓ γ hγ
  exact ⟨_,⟨g,gd,gm,rfl,hCross⟩,hsub⟩

/-- Nontrivial actual paths in a multi-hole surface are estimated
through their genuine peripheral annular lifts, using W3 (not
bounding the full universal cover degree). The projected annular
curve may be only a literal subcurve of the original path. -/
theorem actual_peripheral_crossing_projection_width {U Y:Set ℂ}(hU:IsOpen U)
    {J P:ℂ→ℂ}(Jd:DifferentiableOn ℂ J U)(Jn:∀z∈U,deriv J z≠0)
    {h:ℝ}(A:AnnularStripCover h Y P)(Γ:Set (Curve Ipar ℂ))
    (hΓ:∀γ∈Γ,∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar U),
      LiftedCross A (smoothCurve g gd.continuousOn)∧
      Subcurve γ (smoothCurve (J∘g) (Jd.continuousOn.comp gd.continuousOn gm))):
    width volume Γ≤(ENNReal.ofReal h)⁻¹:=by
  let C:Set (Curve Ipar ℂ):={β|LiftedCross A β}
  let E:Set (Curve Ipar ℂ):={β|∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar U),
    smoothCurve g gd.continuousOn∈C∧β=smoothCurve (J∘g) (Jd.continuousOn.comp gd.continuousOn gm)}
  have h1:width volume Γ≤width volume E:=by
    refine actual_subcurve_family_mono (fun γ hγ=>?_ )
    obtain ⟨g,gd,gm,hCross,hsub⟩:=hΓ γ hγ
    exact ⟨_,⟨g,gd,gm,hCross,rfl⟩,hsub⟩
  exact h1.trans ((actual_smooth_lift_width_lower hU Jd Jn E C fun _ h=>h).trans
    (actual_annular_cross_width_upper A C fun _ h=>h))

/-- Finite-degree dynamical pullback of the genuine nontrivial
peripheral family in the actual reduced base surface. This is
the prior crossing cost; only the degree of this local return
is charged. -/
theorem actual_peripheral_nontrivial_return_width {U X Y:Set ℂ}
    (hU:IsOpen U)(hX:IsOpen X)
    {F J P:ℂ→ℂ}(Fd:DifferentiableOn ℂ F U)(Fn:∀z∈U,deriv F z≠0)
    (D:ℕ)(hD:0<D)(hFib:∀b:ℂ,((fun z:U=>F z)⁻¹' {b}).encard≤D)
    (Jd:DifferentiableOn ℂ J X)(Jn:∀z∈X,deriv J z≠0)
    {h:ℝ}(A:AnnularStripCover h Y P)(Γ:Set (Curve Ipar ℂ))
    (hΓ:∀γ∈Γ,∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar U),
      Subcurve γ (smoothCurve g gd.continuousOn)∧
      ∃(b:ℝ→ℂ)(bd:DifferentiableOn ℝ b Ipar)(bm:MapsTo b Ipar X),
        LiftedCross A (smoothCurve b bd.continuousOn)∧
        Subcurve (smoothCurve (F∘g) (Fd.continuousOn.comp gd.continuousOn gm))
          (smoothCurve (J∘b) (Jd.continuousOn.comp bd.continuousOn bm))):
    width volume Γ≤(D:ℝ≥0∞)*(ENNReal.ofReal h)⁻¹:=by
  let B:Set (Curve Ipar ℂ):={β|∃(b:ℝ→ℂ)(bd:DifferentiableOn ℝ b Ipar)(bm:MapsTo b Ipar X),
      LiftedCross A (smoothCurve b bd.continuousOn)∧
      Subcurve β (smoothCurve (J∘b) (Jd.continuousOn.comp bd.continuousOn bm))}
  let E:Set (Curve Ipar ℂ):={η|∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar U),
    η=smoothCurve g gd.continuousOn∧
    smoothCurve (F∘g) (Fd.continuousOn.comp gd.continuousOn gm)∈B}
  have h1:width volume Γ≤width volume E:=by
    refine actual_subcurve_family_mono (fun γ hγ=>?_ )
    obtain ⟨g,gd,gm,hsub,hB⟩:=hΓ γ hγ
    exact ⟨_,⟨g,gd,gm,rfl,hB⟩,hsub⟩
  have h2:=actual_smooth_pullback_width hU Fd Fn D hD hFib E B fun _ h=>h
  have h3:=actual_peripheral_crossing_projection_width hX Jd Jn A B fun _ h=>h
  exact h1.trans (h2.trans (mul_le_mul_right h3 _))

end GeneralMultibrot.ActualDLAnnularEscape

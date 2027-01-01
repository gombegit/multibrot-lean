/-
Private general-degree Multibrot AL5.4. A true normalized
smooth gap of a complete sewn lifted leaf, with actual forward
curve in a physical light side family, automatically supplies
the precise W3/W4 path-length-measure witness. No presumed
Subcurve or unscaled projected path inequality remains.
-/
module
public import GeneralMultibrot.CanonicalActualLightBadMass
public import GeneralMultibrot.ActualAffineSmoothSubcurve

@[expose] public section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.CanonicalActualMeasuredBadLeafWidth GeneralMultibrot.CanonicalActualLightBadMass
open GeneralMultibrot.ActualAffineSmoothSubcurve GeneralMultibrot.PhysicalHolomorphicWidth
open GeneralMultibrot.RectangularTrimming (smoothCurve smoothCurveIn smooth_projection_scale)
open GeneralMultibrot.ParametricWidth
noncomputable section
namespace GeneralMultibrot.CanonicalActualLightGapProjection
set_option maxHeartbeats 1600000
local notation "Ipar"=>Ioo (0:ℝ) 1

/-- Actual leaf bad-mass bound from the true smooth projected
affine gap, in either orientation, and an actual forward marked
physical light family. -/
theorem actual_light_bad_mass_of_smooth_gaps {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {H:Sys Y N P h}{m M:ℕ}{a:Fin m→Arc P h}
    (D:MeasuredCanonicalFamily H a)(E:Set (Fin m×ℝ))(hE:E⊆Lv D.X)
    (X:Fin M→Set ℂ)(hX:∀i,IsOpen (X i))
    (Iota G:Fin M→ℂ→ℂ)(Id:∀i,DifferentiableOn ℂ (Iota i) (X i))
    (In:∀i z,z∈X i→deriv (Iota i) z≠0)
    (Gd:∀i,DifferentiableOn ℂ (G i) (X i))(Gn:∀i z,z∈X i→deriv (G i) z≠0)
    (Ic:∀i,Continuous (fun z:X i=>Iota i z))(Gc:∀i,Continuous (fun z:X i=>G i z))
    (k:Fin M→ℕ)(hk:∀i,0<k i)(hFib:∀i y,((fun z:X i=>G i z) ⁻¹' {y}).encard≤k i)
    (Γ:Fin M→Set (Curve Ipar ℂ))(B:Fin M→ℝ≥0∞)(hB:∀i,width volume (Γ i)≤B i)
    (hGap:∀ell∈E,∃i:Fin M,∃p a:ℝ,a≠0∧MapsTo (fun t:ℝ=>p+t*a) Ipar Ipar∧
      ∃(β:ℝ→ℂ)(βd:DifferentiableOn ℝ β Ipar)(βm:MapsTo β Ipar (X i)),
      (∀t∈Ipar,Iota i (β t)=leaf D ell (p+t*a))∧
      smoothCurve (G i∘β) ((Gd i).continuousOn.comp βd.continuousOn βm)∈Γ i):
    lm D.X E≤∑i,(k i:ℝ≥0∞)*B i:=by
  let Δ(i:Fin M):Set (Curve Ipar (X i)):={β|project (Gc i) (scaleCurve (fun z:X i=>scale (G i) z) β)∈Γ i}
  apply actual_light_bad_leaf_mass D E hE X hX Iota G Id In Gd Gn Ic Gc k hk hFib Δ B
  · intro i
    refine le_trans ?_ (hB i)
    have hSub:project (Gc i) '' (scaleCurve (fun z:X i=>scale (G i) z) '' Δ i)⊆Γ i:=by
      rintro γ ⟨ν,⟨β,hβ,rfl⟩,rfl⟩;exact hβ
    change width volume _≤⨅ρ:{g:ℂ→ℝ≥0∞//admissible (Γ i) g},∫⁻z,(ρ.1 z)^2
    refine le_iInf fun ρ=>?_
    exact width_le_area (ν:=volume) (Γ:=project (Gc i) '' (scaleCurve (fun z:X i=>scale (G i) z) '' Δ i))
      ⟨ρ.2.1,fun γ hγ=>ρ.2.2 γ (hSub hγ)⟩
  · intro ell he
    obtain ⟨i,p,a,ha,tm,β,βd,βm,hEq,hF⟩:=hGap ell he
    let ν:=smoothCurveIn β βd.continuousOn βm
    have hν:ν∈Δ i:=by
      change project (Gc i) (scaleCurve (fun z:X i=>scale (G i) z) ν)∈Γ i
      rw [show ν=smoothCurveIn β βd.continuousOn βm from rfl,smooth_projection_scale (hX i) (Gd i) (Gc i) βd βm]
      exact hF
    exact ⟨i,ν,hν,actual_analytic_subpiece_overflow (hX i) (Id i) (Ic i)
      (actual_leaf_differentiable D (hE he)) βd βm ha tm hEq⟩

end GeneralMultibrot.CanonicalActualLightGapProjection

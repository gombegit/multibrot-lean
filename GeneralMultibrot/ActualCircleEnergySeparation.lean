/- Quantitative separation lemma for the actual smooth annular
cutoff. The first statement is the logarithmic length-area
step; its crossing premise is discharged by a genuine gradient
on circles intersecting both compact boundaries. -/
module
public import GeneralMultibrot.ActualAnnularEquilibriumEnergy
public import GeneralMultibrot.TauCeti.MeasureTheory.Integral.Circle.LIntegral
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal
open GeneralMultibrot
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_circle_energy_separation {g:ℂ→ℝ≥0∞}(hg:Measurable g)
    {E R δ:ℝ}(hE:0≤E)(hR:0<R)(ζ:ℂ)
    (hEnergy:(∫⁻z,g z^2)≤ENNReal.ofReal E)
    (hCross:∀ρ∈Ioo δ R,1≤TauCeti.circleLIntegral g ζ ρ):
    R*Real.exp (-(2*π*E+1))≤δ:=by
  by_contra! h
  let r:=R*Real.exp (-(2*π*E+1))
  have hL:0<2*π*E+1:=by positivity
  have hr:0<r:=mul_pos hR (Real.exp_pos _)
  have hrR:r<R:=mul_lt_of_lt_one_right hR (Real.exp_lt_one_iff.2 (by linarith))
  have hlog:Real.log (R/r)=2*π*E+1:=by
    have he:R/r=Real.exp (2*π*E+1):=by
      dsimp [r]
      rw [Real.exp_neg]
      field_simp
    rw [he,Real.log_exp]
  have hlt:ENNReal.ofReal (2*π)*(∫⁻z,g z^2)<
      (1:ℝ≥0∞)*ENNReal.ofReal (Real.log (R/r)):=by
    rw [one_mul,hlog]
    calc
      _≤ENNReal.ofReal (2*π)*ENNReal.ofReal E:=by gcongr
      _=ENNReal.ofReal (2*π*E):=(ENNReal.ofReal_mul (show 0≤2*π by positivity)).symm
      _<ENNReal.ofReal (2*π*E+1):=
        (ENNReal.ofReal_lt_ofReal_iff hL).2 (by linarith)
  obtain ⟨ρ,hρ,hρsq⟩:=TauCeti.exists_circleLIntegral_sq_lt hg ζ hr hrR hlt
  have hCrossρ:=hCross ρ ⟨h.trans hρ.1,hρ.2⟩
  have hsq:(1:ℝ≥0∞)≤TauCeti.circleLIntegral g ζ ρ^2:=by
    simpa only [one_pow] using pow_le_pow_left' hCrossρ 2
  exact (not_lt_of_ge hsq) hρsq

end GeneralMultibrot.ActualCircleEnergySeparation

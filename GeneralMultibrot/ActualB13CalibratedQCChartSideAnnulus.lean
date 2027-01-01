/- Side holomorphy below the hole radius is obtained from
strict collar equality, not from global analyticity of the QC
extension. Also the two exact sublevels are strict/open. -/
module
public import GeneralMultibrot.ActualB13CalibratedOrdinaryQCChart
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualPrimitiveRoundHost
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1800000

theorem actual_QC_chart_side_annulus {K:Set ℂ}{φ θ:ℂ→ℂ}
    (hK:IsCompact K)(E:ExteriorPair K φ θ)
    {r₀ R:ℝ}(hr₀:1<r₀)(hR:r₀≤R)
    (χ:ℂ≃ₜℂ)
    (hχ:∀z∉K,r₀≤‖θ z‖→χ z=θ z/(R:ℂ))
    (hSmall:∀z:ℂ,radius K θ z≤r₀→‖χ z‖≤r₀/R):
    DifferentiableOn ℂ χ {z:ℂ|r₀/R<‖χ z‖}∧
      ∀ρ:ℝ,r₀/R<ρ→{z:ℂ|‖χ z‖<ρ}=roundInside K θ (R*ρ):=by
  have hRp:0<R:=(one_pos.trans hr₀).trans_le hR
  have hOutside(z:ℂ)(hz:r₀/R<‖χ z‖):z∉K∧r₀<‖θ z‖:=by
    have hRad:r₀<radius K θ z:=lt_of_not_ge fun H=>hz.not_ge (hSmall z H)
    have hzK:z∉K:=fun H=>by rw[radius,if_pos H] at hRad;linarith
    exact ⟨hzK,by rwa[radius,if_neg hzK] at hRad⟩
  have hD:DifferentiableOn ℂ (fun z=>θ z/(R:ℂ)) Kᶜ:=E.theta_diff.div_const _
  have hO:IsOpen {z:ℂ|r₀/R<‖χ z‖}:=
    isOpen_lt continuous_const χ.continuous.norm
  refine ⟨(hD.mono (fun z hz=>(hOutside z hz).1)).congr
    (fun z hz=>hχ z (hOutside z hz).1 (hOutside z hz).2.le),?_⟩
  intro ρ hρ
  have hRρ:r₀<R*ρ:=by rw[mul_comm R ρ];exact (div_lt_iff₀ hRp).1 hρ
  have hRρ1:1<R*ρ:=hr₀.trans hRρ
  rw[ordinaryNorm_roundInside_eq hRρ1]
  ext z
  change ‖χ z‖<ρ↔radius K θ z<R*ρ
  by_cases hRad:radius K θ z≤r₀
  · exact ⟨fun _=>hRad.trans_lt hRρ,fun _=>(hSmall z hRad).trans_lt hρ⟩
  · have hN:r₀<radius K θ z:=lt_of_not_ge hRad
    have hzK:z∉K:=fun H=>by rw[radius,if_pos H] at hN;linarith
    rw[radius,if_neg hzK] at hN
    rw[hχ z hzK hN.le,norm_div,norm_real,Real.norm_of_nonneg hRp.le,
      radius,if_neg hzK,div_lt_iff₀ hRp,mul_comm ρ R]

end GeneralMultibrot.ActualNormalizedFilledEnd

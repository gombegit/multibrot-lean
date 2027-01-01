/- The finite-horizon QR bound on the actual corrected return extends
across its finitely many singular source points by C¹ continuity.
This permits the same physical canonical rectangles and their actual
real derivative fields on the whole open rectangle, without a global
MRMT or any assumed analytic straightening of the corrected map. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoPreparedGeometry
public import GeneralMultibrot.ActualPrimitivePseudoCoreParts
public import GeneralMultibrot.ActualPrimitiveQRRectangleComposition
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Metric
open GeneralMultibrot GeneralMultibrot.ActualPrimitivePseudoQR
open GeneralMultibrot.ActualPrimitivePseudoRegularCover GeneralMultibrot.ActualPrimitivePseudoCoreParts
open GeneralMultibrot.ActualPrimitiveQRRectangleComposition
namespace GeneralMultibrot.ActualPrimitivePseudoGlobalHorizonQR
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem actual_QR_extension_finite {G:ℂ→ℂ}{Λ:ℝ}(hG:ContDiff ℝ 1 G){Z:Set ℂ}(hZ:Z.Finite)
    (hQR:∀z∉Z,QR Λ (fderiv ℝ G z)):∀z,QR Λ (fderiv ℝ G z):=by
  let B: Set ℂ:={z|QR Λ (fderiv ℝ G z)}
  have hD:Continuous (fderiv ℝ G):=hG.continuous_fderiv (by norm_num)
  have hB:IsClosed B:=isClosed_le (hD.norm.pow 2) (continuous_const.mul (ContinuousLinearMap.continuous_det.comp hD))
  have hSub:Zᶜ⊆B:=hQR
  have hDense:Dense Zᶜ:=hZ.countable.dense_compl ℝ
  have hCl:=closure_minimal hSub hB
  rw[hDense.closure_eq] at hCl
  exact fun z=>hCl (mem_univ z)

theorem actual_pseudo_global_horizon_QR {d n:ℕ}(hd:2≤d){c:ℂ}{φ:ℂ≃ₜℂ}{Λ:ℝ}
    (hF:ContDiff ℝ 1 ((criticalIter d c∘φ)^[n]))
    (hDer:∀z,((criticalIter d c∘φ)^[n]) z∉actualPseudoValues (criticalIter d c∘φ) n→
      ∃E:ℂ≃L[ℝ]ℂ,HasFDerivAt ((criticalIter d c∘φ)^[n]) (E:ℂ→L[ℝ]ℂ) z∧QR Λ (E:ℂ→L[ℝ]ℂ)):
    ∀z,QR Λ (fderiv ℝ ((criticalIter d c∘φ)^[n]) z):=by
  let F:=criticalIter d c∘φ
  have hZ:(F^[n]⁻¹'actualPseudoValues F n).Finite:=actual_pseudo_finite_for_parts (c:=c) (φ:=φ) (by omega:0<d) n ((finite_Icc 1 n).image _)
  apply actual_QR_extension_finite hF hZ
  intro z hz
  obtain ⟨E,hE,hQ⟩:=hDer z hz
  rw[hE.fderiv]
  exact hQ

theorem actual_prepared_rectangle_QR {G:ℂ→ℂ}{Λ:ℝ}(hF:ContDiff ℝ 1 G)(hQR:∀z,QR Λ (fderiv ℝ G z))
    {U:Set ℂ}(hU:IsOpen U){q:ℂ→ℂ}(hq:DifferentiableOn ℂ q U):
    DifferentiableOn ℝ (G∘q) U∧∀z∈U,QR Λ (fderiv ℝ (G∘q) z):=by
  have hD:Differentiable ℝ G:=hF.differentiable (by norm_num)
  exact ⟨hD.differentiableOn.comp (hq.restrictScalars ℝ) (mapsTo_univ _ _),fun z hz=>
    actual_real_QR_comp_holo (hD (q z)) (hq.differentiableAt (hU.mem_nhds hz)) (hQR (q z))⟩
end GeneralMultibrot.ActualPrimitivePseudoGlobalHorizonQR

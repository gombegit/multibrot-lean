/- Reconstructed actual finite-time QR calculus. Previously verified mathematical
proof; source reconstructed and must be rechecked. Linear QR estimates adapted
from Kaarel Kurik MLC/Pseudo.lean, Apache-2.0, pinned commit 1927e00ddc59. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoQRFiniteHorizon
public import GeneralMultibrot.ActualPrimitiveWirtingerLinear
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics GeneralMultibrot.ActualPrimitiveWirtingerLinear
namespace GeneralMultibrot.ActualPrimitivePseudoQR
set_option maxHeartbeats 3600000

theorem actual_qr_wirtinger_bound {G:ℂ→ℂ}{κ:ℝ}{z:ℂ}(hκ:1≤κ)(hQR:QR κ (fderiv ℝ G z)):
    ‖dzbar G z‖≤((κ-1)/(κ+1))*‖dz G z‖:=by
  unfold QR at hQR
  rw[opNorm_fderiv_eq_wirtinger,det_fderiv_eq_wirtinger] at hQR
  let p:=‖dz G z‖
  let q:=‖dzbar G z‖
  have hp:0≤p:=norm_nonneg _
  have hq:0≤q:=norm_nonneg _
  change (p+q)^2≤κ*(p^2-q^2) at hQR
  change q≤((κ-1)/(κ+1))*p
  by_cases h:p+q=0
  · have hp0:p=0:=by linarith
    have hq0:q=0:=by linarith
    rw[hp0,hq0,mul_zero]
  · have hsum:0<p+q:=by positivity
    have hh:p+q≤κ*(p-q):=(le_of_mul_le_mul_right (show (p+q)*(p+q)≤(κ*(p-q))*(p+q) by nlinarith) hsum)
    rw[div_mul_eq_mul_div,le_div_iff₀ (by linarith)]
    nlinarith
end GeneralMultibrot.ActualPrimitivePseudoQR

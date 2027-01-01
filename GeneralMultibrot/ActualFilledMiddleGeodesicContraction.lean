/- Global metric consequence of the exact filled middle inverse map.
All lifts of the physical middle are geodesically convex by the
actual AF strip charts; differentiable strict contraction there
implies the precise Poincare distance inequality. -/
module
public import GeneralMultibrot.ActualGlobalGeodesicMiddle
public import GeneralMultibrot.ActualGeodesicInverseLipschitz
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.CanonicalIdeal
namespace GeneralMultibrot.ActualNormalizedFilledEnd

theorem actual_filled_middle_geodesic_contraction {ι:Type}{Y:Set ℂ}
    {P:ℂ→ℂ}(hP:Univ Y P){N:ι→Filter ℂ}{Q:ι→ℂ→ℂ}{h:ι→ℝ}
    (A:∀i,AF Y (N i) (Q i) (h i))
    {G:ℂ→ℂ}(hG:DifferentiableOn ℂ G (ball 0 1))(hGm:MapsTo G (ball 0 1) (ball 0 1))
    {k:ℝ}(hk:0≤k)
    (hCon:∀z∈ball (0:ℂ) 1,P z∈actualPhysicalMiddle (Y:=Y) Q h→
      ‖deriv G z‖*(1-‖z‖^2)≤k*(1-‖G z‖^2))
    {a b:ℂ}(ha:‖a‖<1)(hb:‖b‖<1)
    (hA:P a∈actualPhysicalMiddle (Y:=Y) Q h)(hB:P b∈actualPhysicalMiddle (Y:=Y) Q h):
    dd (G a) (G b)≤k*dd a b:=by
  apply actual_geodesic_disk_map_contraction hG hGm ha hb hk
  intro t ht
  apply hCon
  · apply mem_ball_zero_iff.2
    apply norm_mob_lt ha
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans_lt (by simpa using mob_neg_lt ha hb)
  · exact actual_global_geodesic_middle hP A ha hb hA hB t ht

end GeneralMultibrot.ActualNormalizedFilledEnd

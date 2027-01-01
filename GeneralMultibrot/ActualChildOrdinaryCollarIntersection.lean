/- Genuine common ordinary collar of a marked child in both
physical parent and child Jordan neighborhoods. In lieu of an
intersection-component modulus argument, transplant the two
actual equilibrium cutoffs independently to the SAME child exterior.
The full marked child area remains in both neighborhoods. -/
module
public import GeneralMultibrot.ActualGenericExteriorMetricCollar
public import GeneralMultibrot.ActualClosedOrdinaryDiskFull
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped Real ENNReal
open GeneralMultibrot
open GeneralMultibrot.ActualAnnularEquilibriumEnergy GeneralMultibrot.ActualAnalyticRingLevel
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ExteriorWinding (exterior)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2200000

theorem actual_child_ordinary_collar_in_parent {V K T:Set ℂ}
    (hV:TauCeti.IsJordanDomain V)(hK:IsCompact K)(hKV:K⊆V)
    (hTK:T⊆K)(A:RingCoordinates V K){φ θ:ℂ→ℂ}(E:ExteriorPair T φ θ)
    {B L:ℝ}(hB:0<B)(hW:A.h⁻¹≤B)(hL0:0≤L)
    (hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    let R:=1+Real.exp (-(2*π*(16*L^2*B)+1))
    T∪φ '' {z:ℂ|1<‖z‖∧‖z‖<R}⊆V:=by
  intro R
  obtain ⟨M⟩:=marked_ring_height_exists hV.isOpen hK hKV A
  let u:=smoothCut M
  have hBound:16*L^2/A.h≤16*L^2*B:=by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hW (by positivity)
  have hEnergy: (∫⁻z,ENNReal.ofReal (‖CanonicalGauss.W u z‖^2))≤ENNReal.ofReal (16*L^2*B):=
    (actual_annular_cut_energy M hL0 hL).trans (ENNReal.ofReal_le_ofReal hBound)
  have hNear:∀z∈T,u=ᶠ[𝓝 z] fun _=>1:=by
    intro z hz
    have hM:M.u z<1/2:=by rw [M.low z (hTK hz)];norm_num
    filter_upwards [M.cont.continuousAt.eventually_lt_const hM] with w hw
    exact smoothCut_one M hw.le
  have hZero:∀z∉V,u z=0:=by
    intro z hz
    exact smoothCut_zero M (by rw [M.high z hz];norm_num)
  rintro z (hz|⟨w,hw,rfl⟩)
  · exact hKV (hTK hz)
  · by_contra hq
    have H:=actual_generic_exterior_metric_separation (hTK.trans hKV)
      hV.isBounded (actual_Jordan_compl_preconnected hV) (smoothCut_contDiff M) hNear hZero E
      (by positivity :0≤16*L^2*B) hEnergy hq
    rw [E.left w hw.1] at H
    exact not_lt_of_ge H hw.2

/-- A single literal ordinary child collar inside BOTH original
Jordan neighborhoods, obtained without intersection topology or LC. -/
theorem actual_child_shared_ordinary_collar {V W K T:Set ℂ}
    (hV:TauCeti.IsJordanDomain V)(hW:TauCeti.IsJordanDomain W)
    (hK:IsCompact K)(hT:IsCompact T)(hKV:K⊆V)(hTW:T⊆W)(hTK:T⊆K)
    (A:RingCoordinates V K)(C:RingCoordinates W T){φ θ:ℂ→ℂ}(E:ExteriorPair T φ θ)
    {B L:ℝ}(hB:0<B)(hA:A.h⁻¹≤B)(hC:C.h⁻¹≤B)(hL0:0≤L)
    (hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    let R:=1+Real.exp (-(2*π*(16*L^2*B)+1))
    T∪φ '' {z:ℂ|1<‖z‖∧‖z‖<R}⊆V∩W:=by
  exact subset_inter (actual_child_ordinary_collar_in_parent hV hK hKV hTK A E hB hA hL0 hL)
    (actual_child_ordinary_collar_in_parent hW hT hTW subset_rfl C E hB hC hL0 hL)

end GeneralMultibrot.ActualNormalizedFilledEnd

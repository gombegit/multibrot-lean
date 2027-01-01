/- Actual hyperbolic area of an equilibrium sublevel in any bounded
physical Jordan ring. The universal constant is furnished by the
single fixed smooth transition; no dependence on the domain. -/
module
public import GeneralMultibrot.ActualAnnularEquilibriumEnergy
public import GeneralMultibrot.ActualJordanHyperbolicHardy

@[expose] public section
noncomputable section
open Set MeasureTheory Complex Function
open scoped Real ENNReal
namespace GeneralMultibrot.ActualJordanEquilibriumArea
open GeneralMultibrot.UnboundedCuspTheory (lam)
open GeneralMultibrot.ActualAnalyticRingLevel GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualAnnularEquilibriumEnergy
open GeneralMultibrot.ActualJordanHyperbolicHardy
open GeneralMultibrot.CanonicalGauss
set_option maxHeartbeats 2500000

/-- The genuine hyperbolic area of the complete lower half of a
canonical annular height is O(1/height), uniformly in the geometry. -/
theorem actual_jordan_equilibrium_area_with_L {L:ℝ}(hL₀:0<L)
    (hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L)
    (U K:Set ℂ)(hU:TauCeti.IsJordanDomain U)
    (C:RingCoordinates U K)(M:MarkedRingHeight C):
    (∫⁻z in {z:ℂ|M.u z≤1/2},ENNReal.ofReal (lam U z^2))
      ≤ENNReal.ofReal (64*L^2/C.h):=by
  let E:={z:ℂ|M.u z≤1/2}
  have hEU:E⊆U:=by
    intro z hz
    by_contra hn
    change M.u z≤1/2 at hz
    rw [M.high _ hn] at hz
    norm_num at hz
  have hEmeas:MeasurableSet E:=(isClosed_le M.cont continuous_const).measurableSet
  have hCut:=actual_annular_cut_energy M hL₀.le hL
  have hHardy:=actual_jordan_hyperbolic_hardy hU (smoothCut_contDiff M)
    (smoothCut_compact M hU.isBounded) (smoothCut_support_inside M)
  calc
    _=∫⁻z in E,ENNReal.ofReal (smoothCut M z^2*lam U z^2):=by
      apply setLIntegral_congr_fun hEmeas
      intro z hz
      change ENNReal.ofReal (lam U z^2)=ENNReal.ofReal (smoothCut M z^2*lam U z^2)
      rw [smoothCut_one M hz,one_pow,one_mul]
    _≤∫⁻z in U,ENNReal.ofReal (smoothCut M z^2*lam U z^2):=lintegral_mono_set hEU
    _≤4*∫⁻z in U,ENNReal.ofReal (‖W (smoothCut M) z‖^2):=hHardy
    _≤4*ENNReal.ofReal (16*L^2/C.h):=by
      exact mul_le_mul_of_nonneg_left ((lintegral_mono_set (subset_univ U)).trans (by simpa using hCut)) bot_le
    _=ENNReal.ofReal (64*L^2/C.h):=by
      rw [←show ENNReal.ofReal (4:ℝ)=4 by norm_num,←ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ))]
      congr 1
      ring

theorem actual_jordan_equilibrium_area :
    ∃C₀:ℝ,0<C₀∧∀(U K:Set ℂ)(hU:TauCeti.IsJordanDomain U)
      (C:RingCoordinates U K)(M:MarkedRingHeight C),
      (∫⁻z in {z:ℂ|M.u z≤1/2},ENNReal.ofReal (lam U z^2))
        ≤ENNReal.ofReal (C₀/C.h):=by
  obtain ⟨L,hL⟩:=Real.smoothTransition.exists_forall_norm_deriv_le
  let L₀:=max 1 L
  have hL₀:0<L₀:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  exact ⟨64*L₀^2,by positivity,fun U K hU C M=>actual_jordan_equilibrium_area_with_L
    hL₀ (fun x=>(hL x).trans (le_max_right _ _)) U K hU C M⟩

end GeneralMultibrot.ActualJordanEquilibriumArea

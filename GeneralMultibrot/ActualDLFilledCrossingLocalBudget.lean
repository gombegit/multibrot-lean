/-
A true Step3 source crossing width comparison for arbitrary local
physical proper return maps. Peripheral deck degree is recovered from
low physical fibers; no need to extend the return globally or assert
global integer fibers of a multi-hole coordinate.
-/
module
public import GeneralMultibrot.ActualDLFilledCrossingWidth
public import GeneralMultibrot.ActualDLPeripheralDegreeUpper
public import GeneralMultibrot.ActualFineReturnPeripheralDegree

@[expose] public section
open Set Filter Topology Function Complex MeasureTheory unitInterval
open scoped ENNReal
open GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualFineReturnPeripheralDegree
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1000000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- The honest local physical cover version of Step3. -/
theorem actual_local_filled_crossing_budget {Y Y' K K' X:Set ℂ}
    (A:FilledEnd Y K)(B:FilledEnd Y' K')
    (hY:IsOpen Y)(hYK:Y⊆Kᶜ)(hK:IsCompact K)
    (hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
    (hX:IsOpen X)(hYX:Y⊆X)(hKX:K⊆X)
    {f:ℂ→ℂ}(hfc:ContinuousOn f X)(hKM:MapsTo f K K')
    (hfd:DifferentiableOn ℂ f Y)(hfn:∀z∈Y,deriv f z≠0)
    (hFM:MapsTo f Y Y')(hCov:IsCoveringMap hFM.restrict)
    {D:ℕ}(hFib:∀w∈Y',({z:ℂ|z∈Y∧f z=w}:Set ℂ).Finite∧
      {z:ℂ|z∈Y∧f z=w}.ncard≤D)
    {M:ℝ}(hM:B.h⁻¹≤M)
    (Γs:Set (Curve Ipar ℂ))
    (hΓs:∀γ∈Γs,∃(p q:ℂ)(Γ:Path p q)(Γd:DifferentiableOn ℝ Γ.extend Ipar),
      p∈K∧q∉K∧q∉Y∧(∀t∈Ioo (0:I) 1,Γ t∈Y)∧γ=smoothCurve Γ.extend Γd.continuousOn):
    width volume Γs≤ENNReal.ofReal ((D:ℝ)*M):=by
  have hW:=actual_filled_different_island_crossing_width A hY hYK hK hKc hKf hKn Γs hΓs
  have hEnd:=actual_local_physical_cover_end_approach hX hYX hKX hfc hKM A.U.af
  have hH:=actual_peripheral_width_le_physical_degree A.U B.U hY hfd hfn hFM hCov hEnd hFib
  rw [←ENNReal.ofReal_inv_of_pos A.U.af.h_pos] at hW
  exact hW.trans (ENNReal.ofReal_le_ofReal (hH.trans
    (mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg D))))

end GeneralMultibrot.ActualDLRealAttachment

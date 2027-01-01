/-
True Step3 source peripheral crossing width plus actual marked
return degree-height. The source endpoints are on distinct
preimage islands, so we need not prove that a projected target
loop is nontrivial when both endpoints have the same image bush.
-/
module
public import GeneralMultibrot.ActualDLFilledCrossingWidth
public import GeneralMultibrot.ActualFilledCapDegree
public import GeneralMultibrot.ActualFilledEndReturnData
public import GeneralMultibrot.ActualPeriodicPhysicalFullTower

@[expose] public section
open Set Filter Topology Function Complex MeasureTheory
open scoped ENNReal
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualFilledCapDegree
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1300000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- Actual source crossing budget relative to its true target
peripheral width and true regular cap degree. -/
theorem actual_filled_crossing_return_budget {d t:ℕ}(hd:2≤d)(c:ℂ)
    {Y Y' K K':Set ℂ}(A:FilledEnd Y K)(B:FilledEnd Y' K')
    (hY:IsOpen Y)(hYK:Y⊆Kᶜ)(hK:IsCompact K)
    (hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
    (hK'c:IsPreconnected K')(hK'f:IsPreconnected K'ᶜ)(hK'n:K'.Nontrivial)
    {e Dmax:ℕ}(R:MarkedReturn A B ((criticalIter d c)^[t]) e)
    (hCV:Disjoint Y' (criticalValueSet d c t))
    {a:ℂ}(ha:a∈K')(haNC:a∉criticalValueSet d c t)
    (hDeg:{z:ℂ|z∈K∧((criticalIter d c)^[t]) z=a}.ncard≤Dmax)
    {M:ℝ}(hM:B.h⁻¹≤M)
    (Γs:Set (Curve Ipar ℂ))
    (hΓs:∀γ∈Γs,∃(p q:ℂ)(Γ:Path p q)(Γd:DifferentiableOn ℝ Γ.extend Ipar),
      p∈K∧q∉K∧q∉Y∧(∀t∈Ioo (0:unitInterval) 1,Γ t∈Y)∧γ=smoothCurve Γ.extend Γd.continuousOn):
    width volume Γs≤ENNReal.ofReal ((Dmax:ℝ)*M):=by
  have hW:=actual_filled_different_island_crossing_width A hY hYK hK hKc hKf hKn Γs hΓs
  have hH:=actual_filled_return_exact_height hd c A B hKc hKf hKn hK'c hK'f hK'n R hCV
  have hPhys:=actual_filled_peripheral_degree_eq_regular_cap_fiber hd c A B hCV R.maps R.diff R.proper
    R.cap R.ann R.rel R.count ha haNC
  have he:e≤Dmax:=hPhys ▸ hDeg
  have heR:0<(e:ℝ):=by
    have hn:(e:ℝ)≠0:=fun hz=>by rw [hz,zero_mul] at hH;exact B.U.af.h_pos.ne' hH.symm
    exact lt_of_le_of_ne (by positivity) hn.symm
  have hEq:A.h⁻¹=(e:ℝ)*B.h⁻¹:=by
    rw [←hH]
    field_simp [heR.ne',A.U.af.h_pos.ne']
  have hMo:0≤M:=(inv_nonneg.mpr B.U.af.h_pos.le).trans hM
  have heD:(e:ℝ)≤Dmax:=by exact_mod_cast he
  rw [←ENNReal.ofReal_inv_of_pos A.U.af.h_pos,hEq] at hW
  exact hW.trans (ENNReal.ofReal_le_ofReal (mul_le_mul heD hM
    (inv_nonneg.mpr B.U.af.h_pos.le) (by positivity)))

/-- Direct actual Step3 crossing budget from the physical return
cover on the complements. The compact filled MarkedReturn and its
degree are both reconstructed, not extra geometric inputs. -/
theorem actual_filled_crossing_budget_from_physical_cover {d t:ℕ}(hd:2≤d)(c:ℂ)
    {Y Y' K K':Set ℂ}(A:FilledEnd Y K)(B:FilledEnd Y' K')
    (hY:IsOpen Y)(hYK:Y⊆Kᶜ)(hK:IsCompact K)
    (hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
    (hK'c:IsPreconnected K')(hK'f:IsPreconnected K'ᶜ)(hK'n:K'.Nontrivial)
    (hFd:Differentiable ℂ ((criticalIter d c)^[t]))
    (hFn:∀z∈Y,deriv ((criticalIter d c)^[t]) z≠0)
    (hFM:MapsTo ((criticalIter d c)^[t]) Y Y')(hCov:IsCoveringMap hFM.restrict)
    (hFcap:MapsTo ((criticalIter d c)^[t]) K K')
    (hCV:Disjoint Y' (criticalValueSet d c t))
    {Dmax:ℕ}{a:ℂ}(ha:a∈K')(haNC:a∉criticalValueSet d c t)
    (hDeg:{z:ℂ|z∈K∧((criticalIter d c)^[t]) z=a}.ncard≤Dmax)
    {M:ℝ}(hM:B.h⁻¹≤M)
    (Γs:Set (Curve Ipar ℂ))
    (hΓs:∀γ∈Γs,∃(p q:ℂ)(Γ:Path p q)(Γd:DifferentiableOn ℝ Γ.extend Ipar),
      p∈K∧q∉K∧q∉Y∧(∀t∈Ioo (0:unitInterval) 1,Γ t∈Y)∧γ=smoothCurve Γ.extend Γd.continuousOn):
    width volume Γs≤ENNReal.ofReal ((Dmax:ℝ)*M):=by
  obtain ⟨e,he,G,GM,Gd,Gprop,Gcap,Gann,Grel,Gcount⟩:=
    actual_return_between_filled_ends A B hY hFd hFn hFM hCov hFcap
  let R:MarkedReturn A B ((criticalIter d c)^[t]) e.toNat:=
    ⟨G,GM,Gd,Gprop,Gcap,Gann,Grel,Gcount⟩
  exact actual_filled_crossing_return_budget hd c A B hY hYK hK hKc hKf hKn hK'c hK'f hK'n
    R hCV ha haNC hDeg hM Γs hΓs

end GeneralMultibrot.ActualDLRealAttachment

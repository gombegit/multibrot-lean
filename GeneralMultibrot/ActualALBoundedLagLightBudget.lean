/- Bounded-satellite relative lag is chosen ONCE. Its actual
period p lies in [2^lag,b^lag], so a potentially large finite
additive light/corner census can be paid by the width cutoff
chosen subsequently. This never replaces the relative local
d^s count in a multiplicative S4/escape metric. -/
module
public import GeneralMultibrot.ActualALAllTimeLightMass
public import GeneralMultibrot.ActualALMeasuredStarSelection
@[expose] public section
noncomputable section
open Set Function MeasureTheory ENNReal
open scoped Classical BigOperators
open GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.FoliatedRectangleFlow
namespace GeneralMultibrot.ActualALBoundedLagLightBudget
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- True relative period of a fixed bounded satellite block,
not a bound on the growing absolute renormalization period. -/
theorem actual_bounded_lag_period (b:ℕ)(q:ℕ→ℕ)
    (hq:∀i,2≤q i∧q i≤b)(L:ℕ):
    2^L≤towerPeriod 1 q L∧towerPeriod 1 q L≤b^L:=by
  induction L with
  | zero=>simp[towerPeriod]
  | succ L ih=>
    rw[towerPeriod,pow_succ,pow_succ]
    exact ⟨Nat.mul_le_mul ih.1 (hq L).1,Nat.mul_le_mul ih.2 (hq L).2⟩

theorem actual_light_constant_mono {p P b:ℕ}(hp:p≤P):
    allTimeLightConstant p b≤allTimeLightConstant P b:=by
  unfold allTimeLightConstant
  gcongr

def additiveLightBudget(d b S L:ℕ):ℝ≥0∞:=
  let P:=b^L
  let M:=S*P
  (M+1:ℕ)*(P:ℝ≥0∞)*(b:ℝ≥0∞)*(d^M:ℕ)*allTimeLightConstant P b

theorem actual_light_budget_finite (d b S L:ℕ):additiveLightBudget d b S L≠⊤:=by
  unfold additiveLightBudget allTimeLightConstant
  dsimp
  exact ENNReal.mul_ne_top (by finiteness) (by finiteness)

/-- Exact union bound for every literal time-light event of the
same original measured family. t is the relative normalized time
and may range over S*p; p itself is bounded by the fixed lag. -/
theorem actual_all_time_light_uniform {m p l:ℕ}{X:Fin m→ℝ}
    (d b S L:ℕ)(hd:0<d)(hp:p≤b^L)(hl:l≤S*p)
    (bad:Fin (l+1)→Set (Fin m×ℝ))
    (hBad:∀t:Fin (l+1),lm X (bad t)≤
      (p:ℝ≥0∞)*(b:ℝ≥0∞)*(d^t.val:ℕ)*allTimeLightConstant p b):
    lm X (⋃t,bad t)≤additiveLightBudget d b S L:=by
  let P:=b^L
  let M:=S*P
  have hM:l≤M:=hl.trans (Nat.mul_le_mul_left _ hp)
  have hD:∀t:Fin (l+1),(d^t.val:ℕ)≤d^M:=fun t=>pow_le_pow_right₀ (by omega:1≤d) (by have:=t.isLt;omega)
  have hNum:∀t:Fin (l+1),lm X (bad t)≤(P:ℝ≥0∞)*(b:ℝ≥0∞)*(d^M:ℕ)*allTimeLightConstant P b:=by
    intro t
    refine (hBad t).trans ?_
    exact mul_le_mul' (mul_le_mul' (mul_le_mul' (Nat.cast_le.mpr hp) le_rfl)
      (Nat.cast_le.mpr (hD t))) (actual_light_constant_mono hp)
  have hUnion:lm X (⋃t,bad t)≤∑t:Fin (l+1),lm X (bad t):=by
    simpa only[tsum_fintype] using measure_iUnion_le bad
  refine hUnion.trans ((Finset.sum_le_sum fun t _=>hNum t).trans ?_)
  rw[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [additiveLightBudget, mul_assoc, M, P]
  exact mul_le_mul' (Nat.cast_le.mpr (Nat.succ_le_succ hM)) le_rfl

theorem actual_all_time_light_real_budget {m p l:ℕ}{X:Fin m→ℝ}(d b S L:ℕ)(hd:0<d)
    (hp:p≤b^L)(hl:l≤S*p)(bad:Fin (l+1)→Set (Fin m×ℝ))
    (hBad:∀t:Fin (l+1),lm X (bad t)≤
      (p:ℝ≥0∞)*(b:ℝ≥0∞)*(d^t.val:ℕ)*allTimeLightConstant p b):
    (lm X).real (⋃t,bad t)≤(additiveLightBudget d b S L).toReal:=
  ENNReal.toReal_mono (actual_light_budget_finite d b S L)
    (actual_all_time_light_uniform d b S L hd hp hl bad hBad)

end GeneralMultibrot.ActualALBoundedLagLightBudget

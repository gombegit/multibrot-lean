/- Private GeneralMultibrot research development.
Actual critical visits are exact images of the real model orbit. -/
module
public import GeneralMultibrot.ActualCriticalBasinReturnChart
public import GeneralMultibrot.UnboundedPhaseVisits

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.BasinCriticalRadius
namespace GeneralMultibrot.ActualCriticalVisitReadout
set_option maxHeartbeats 600000

theorem criticalMultiplier_eq_real_deriv {d : ℕ} (hd:2≤d) {r:ℝ} (hr:0≤r) (hr':r<1) :
    deriv (UnboundedReturnModel.returnMap d r) 0=criticalMultiplier d r := by
  apply criticalMultiplier_eq hd hr hr'
  rw [UnboundedReturnModel.returnMap_deriv_zero (by omega) hr hr']
  have hpow : r^(2*d)=(r^d)^2 := by rw [mul_comm 2 d,pow_mul]
  rw [hpow]
  have h : r^d<1 := pow_lt_one₀ hr hr' (by omega)
  have h0 : 0≤r^d := pow_nonneg hr _
  have hne : 1-(r^d)^2≠0 := by nlinarith
  field_simp [hne]

theorem real_return_cast (d : ℕ) (r x : ℝ) :
    (UnboundedReturnModel.returnMap d r x:ℂ)=
      UnboundedComplexTransfer.complexReturn d (r:ℂ) (x:ℂ) := by
  unfold UnboundedReturnModel.returnMap UnboundedReturnModel.mobius
    UnboundedComplexTransfer.complexReturn UnboundedComplexTransfer.mobius
  push_cast
  rfl

theorem exact_critical_visits {d : ℕ} (hd:2≤d) {r:ℝ} (hr:0≤r) (hr':r<1)
    {F Φ : ℂ→ℂ} (hΦr:Φ (r:ℂ)=0)
    (hconj:∀ z∈ball (0:ℂ) 1,
      F (Φ z)=Φ (UnboundedComplexTransfer.complexReturn d (r:ℂ) z)) :
    ∀ j:ℕ, F^[j] 0=Φ (UnboundedReturnModel.criticalOrbit d r j:ℂ) := by
  intro j
  induction j with
  | zero => simpa [UnboundedReturnModel.criticalOrbit] using hΦr.symm
  | succ j ih =>
    have hrange := UnboundedReturnModel.criticalOrbit_range (show 0<d by omega) hr hr' j
    have hD : (UnboundedReturnModel.criticalOrbit d r j:ℂ)∈ball (0:ℂ) 1 := by
      rw [mem_ball_zero_iff,norm_real,Real.norm_of_nonneg hrange.1]
      exact hrange.2.trans_lt hr'
    rw [Function.iterate_succ_apply',ih,hconj _ hD,←real_return_cast]
    rfl

end GeneralMultibrot.ActualCriticalVisitReadout

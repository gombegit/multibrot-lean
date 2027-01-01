module

public import GeneralMultibrot.Parameters
public import GeneralMultibrot.CenterTransversality
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

noncomputable section

@[expose] public section

open Polynomial
open scoped Polynomial
open GeneralMultibrot.CenterTransversality

namespace GeneralMultibrot.PostcriticalIntegral
set_option maxHeartbeats 500000

/-- Every finite critical-value orbit forces an algebraic-integer
parameter, by the monic difference of two distinct-degree iterates. -/
theorem integral_of_critical_value_repetition {d n m : ℕ} (hd : 2≤d) {c : ℂ}
    (hnm : n<m) (he : orbitPoint d c c n=orbitPoint d c c m) : IsIntegral ℤ c := by
  let P := parameterPolynomial ℤ d (m+1)-parameterPolynomial ℤ d (n+1)
  have hmon := (monic_natDegree_parameterPolynomial ℤ hd m).1
  have hdeg : (parameterPolynomial ℤ d (n+1)).degree <
      (parameterPolynomial ℤ d (m+1)).degree := by
    apply degree_lt_degree
    rw [(monic_natDegree_parameterPolynomial ℤ hd n).2,(monic_natDegree_parameterPolynomial ℤ hd m).2]
    exact pow_right_strictMono₀ (by omega : 1<d) hnm
  refine ⟨P,hmon.sub_of_left hdeg,?_⟩
  have hcv (k : ℕ) : criticalOrbit d c (k+1)=orbitPoint d c c k := by
    change (criticalIter d c)^[k+1] 0=(criticalIter d c)^[k] c
    rw [Function.iterate_succ_apply]
    simp [criticalIter,zero_pow (show d≠0 by omega)]
  rw [eval₂_eq_eval_map]
  unfold P
  rw [Polynomial.map_sub,map_parameterPolynomial,map_parameterPolynomial,eval_sub,
    eval_parameterPolynomial,eval_parameterPolynomial,hcv,hcv,he,sub_self]

/-- For an algebraic-integer parameter, every actual periodic point is
algebraic integral, by the monic iterate polynomial over the integral
closure and transitivity of integrality. -/
theorem integral_periodic_point {d n : ℕ} (hd : 2≤d) {c z : ℂ}
    (hc : IsIntegral ℤ c) (hn : 0<n) (hfix : orbitPoint d c z n=z) :
    IsIntegral ℤ z := by
  let R := integralClosure ℤ ℂ
  let cR : R := ⟨c,hc⟩
  let P := formalOrbit d cR n - X
  have hpC := monic_degree_formalOrbit (R:=R) hd n cR
  have hdeg : (X:R[X]).degree < (formalOrbit d cR n).degree := by
    apply degree_lt_degree
    rw [natDegree_X,hpC.2]
    exact one_lt_pow₀ (by omega : 1<d) hn.ne'
  have hPintegral : IsIntegral R z := by
    refine ⟨P,hpC.1.sub_of_left hdeg,?_⟩
    rw [eval₂_eq_eval_map]
    unfold P
    rw [Polynomial.map_sub,map_formalOrbit,map_X]
    change (formalOrbit d c n-X).eval z=0
    rw [eval_sub,eval_formalOrbit,eval_X,hfix,sub_self]
  exact isIntegral_trans (R:=ℤ) (A:=R) z hPintegral

theorem integral_orbitPoint {d n : ℕ} {c z : ℂ}
    (hc : IsIntegral ℤ c) (hz : IsIntegral ℤ z) :
    IsIntegral ℤ (orbitPoint d c z n) := by
  induction n with
  | zero => exact hz
  | succ n ih =>
      rw [orbitPoint_succ]
      exact (ih.pow d).add hc

theorem integral_cycleMultiplier {d n : ℕ} {c z : ℂ}
    (hc : IsIntegral ℤ c) (hz : IsIntegral ℤ z) :
    IsIntegral ℤ (cycleMultiplier d c z n) := by
  induction n with
  | zero => rw [cycleMultiplier_zero]; exact isIntegral_one
  | succ n ih =>
      rw [cycleMultiplier_succ]
      apply IsIntegral.mul _ ih
      exact (isIntegral_natCast d).mul ((integral_orbitPoint (d:=d) (n:=n) hc hz).pow (d-1))

/-- No multiplier of a positive return at an algebraic-integral
periodic point of an algebraic-integral parameter can equal one:
it has the factor d times an algebraic integer. -/
theorem integral_periodic_multiplier_ne_one {d n : ℕ} (hd : 2≤d)
    {c z : ℂ} (hc : IsIntegral ℤ c) (hn : 0<n) (hfix : orbitPoint d c z n=z) :
    cycleMultiplier d c z n≠1 := by
  have hz := integral_periodic_point hd hc hn hfix
  obtain ⟨k,rfl⟩ : ∃ k,n=k+1 := ⟨n-1,by omega⟩
  let b := (orbitPoint d c z k)^(d-1)*cycleMultiplier d c z k
  have hb : IsIntegral ℤ b :=
    ((integral_orbitPoint (d:=d) (n:=k) hc hz).pow (d-1)).mul (integral_cycleMultiplier hc hz)
  intro he
  have he' : (d:ℂ)*b=1 := by
    rw [cycleMultiplier_succ,mul_assoc] at he
    exact he
  have hbad := integral_not_neg_reciprocal hd hb.neg
  exact hbad (by rw [mul_neg,he']; ring)

/-- A parabolic parameter has a genuinely nonrepeating critical-value
orbit. No parabolic basin, flower theorem or nonrepelling-cycle
count is needed for this obstruction. -/
theorem parabolic_critical_orbit_no_repetition {d n : ℕ} (hd : 2≤d)
    {c z : ℂ} (hn : 0<n) (hfix : orbitPoint d c z n=z)
    (hpar : cycleMultiplier d c z n=1)
    {k l : ℕ} (hkl : k<l) :
    orbitPoint d c c k≠orbitPoint d c c l := by
  intro he
  have hc := integral_of_critical_value_repetition hd hkl he
  exact integral_periodic_multiplier_ne_one hd hc hn hfix hpar

end GeneralMultibrot.PostcriticalIntegral

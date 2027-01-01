/-
Private GeneralMultibrot research development.
Exact connection of the genuine invariant Levin simple-pole
coefficients to the true dynamical return's second derivative.
General degree, arbitrary cyclic phase.
-/
module
public import GeneralMultibrot.LevinStrict
public import GeneralMultibrot.UnboundedLargeIsolationReturn

@[expose] public section
noncomputable section
open Filter Topology Set Function Metric Complex
open scoped BigOperators
namespace GeneralMultibrot.UnboundedNearNeutralCoefficients
open GeneralMultibrot.Levin

/-- Logarithmic derivative of the actual multiplier product in the
initial dynamical coordinate, not the parameter coordinate. -/
theorem multiplier_initial_derivative_logsum {d n : ℕ} (hd : 2≤d) {c z : ℂ}
    (hm : cycleMultiplier d c z n≠0) :
    HasDerivAt (fun w=>cycleMultiplier d c w n)
      (cycleMultiplier d c z n*(∑ i∈Finset.range n,
        logFactor d (orbitPoint d c z i)*cycleMultiplier d c z i)) z := by
  let g (i : ℕ) (w : ℂ) := orbitPoint d c w i
  let b (i : ℕ) := g i z
  have hb (i : ℕ) (hi : i<n) : b i≠0 := fun he=>hm ((cycleMultiplier_eq_zero_iff hd c z n).2 ⟨i,hi,he⟩)
  have hfactor (i : ℕ) (hi : i<n) : HasDerivAt (fun w=>factor d (g i w))
      (factor d (b i)*logFactor d (b i)*cycleMultiplier d c z i) z := by
    convert ((hasDerivAt_orbitPoint d c z i).pow (d-1)).const_mul (d:ℂ) using 1
    · rfl
    · unfold factor logFactor b g
      have hg0 : orbitPoint d c z i≠0 := hb i hi
      rw [show ((d-1:ℕ):ℂ)=(d:ℂ)-1 by exact_mod_cast (Nat.cast_sub (by omega : 1≤d))]
      have hpow : orbitPoint d c z i^(d-1-1)*orbitPoint d c z i=orbitPoint d c z i^(d-1) := by
        rw [← pow_succ,Nat.sub_add_cancel (show 1≤d-1 by omega)]
      rw [← hpow]
      field_simp [hg0]
  have hrec (k : ℕ) (hk : k≤n) :
      HasDerivAt (fun w=>cycleMultiplier d c w k)
        (cycleMultiplier d c z k*(∑ i∈Finset.range k,logFactor d (b i)*cycleMultiplier d c z i)) z := by
    induction k with
    | zero => simpa using (hasDerivAt_const (x:=z) (1:ℂ))
    | succ k ih =>
      have he : (fun w=>cycleMultiplier d c w (k+1))=
          (fun w=>factor d (g k w))*(fun w=>cycleMultiplier d c w k) := by
        funext w;exact cycleMultiplier_succ d c w k
      rw [he,cycleMultiplier_succ,Finset.sum_range_succ]
      convert (hfactor k (by omega)).mul (ih (by omega)) using 1
      change ((factor d (b k))*cycleMultiplier d c z k)*
        ((∑ i∈Finset.range k,logFactor d (b i)*cycleMultiplier d c z i)+logFactor d (b k)*cycleMultiplier d c z k)=_
      ring
  exact hrec n le_rfl

/-- Exact telescoping of the rational differential's recurrence
in the true initial-coordinate derivative units. -/
theorem poleCoeff_times_multiplier_telescopes {d n : ℕ} (_hd : 2≤d) {c z a : ℂ}
    (hm : cycleMultiplier d c z n≠0) :
    poleCoeff d c z a n*cycleMultiplier d c z n+
      (∑ i∈Finset.range n,logFactor d (orbitPoint d c z i)*cycleMultiplier d c z i)=a := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hprod := hm
    rw [cycleMultiplier_succ] at hprod
    have hf : factor d (orbitPoint d c z k)≠0 := (mul_ne_zero_iff.1 hprod).1
    have hk : cycleMultiplier d c z k≠0 := (mul_ne_zero_iff.1 hprod).2
    have hh := ih hk
    rw [poleCoeff_succ,cycleMultiplier_succ,Finset.sum_range_succ]
    change ((poleCoeff d c z a k-logFactor d (orbitPoint d c z k))/factor d (orbitPoint d c z k))*
      (factor d (orbitPoint d c z k)*cycleMultiplier d c z k) +
      ((∑ i∈Finset.range k,logFactor d (orbitPoint d c z i)*cycleMultiplier d c z i)+
        logFactor d (orbitPoint d c z k)*cycleMultiplier d c z k)=a
    rw [← mul_assoc,div_mul_cancel₀ _ hf]
    linear_combination hh

/-- Coefficients of a shifted actual cycle agree with the recurrence
started at that cyclic phase. -/
theorem poleCoeff_shift (d : ℕ) (c z a : ℂ) (i j : ℕ) :
    poleCoeff d c (orbitPoint d c z i) (poleCoeff d c z a i) j=poleCoeff d c z a (i+j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [poleCoeff_succ,ih,← orbitPoint_add,add_comm j i,← Nat.add_assoc,poleCoeff_succ]

/-- At every true phase of a nonzero, nonunit multiplier cycle,
the periodic Levin simple coefficient equals the actual return
second derivative divided by μ(1−μ). -/
theorem actual_poleCoeff_return_second_derivative {d p : ℕ} (hd : 2≤d) {c z a : ℂ}
    (hz : PeriodicPointOfPeriod d c z p) (hm0 : cycleMultiplier d c z p≠0)
    (_hm1 : cycleMultiplier d c z p≠1) (hper : poleCoeff d c z a p=a)
    (i : ℕ) :
    (1-cycleMultiplier d c z p)*poleCoeff d c z a i =
      deriv (fun w=>cycleMultiplier d c w p) (orbitPoint d c z i)/cycleMultiplier d c z p := by
  let b := orbitPoint d c z i
  let ai := poleCoeff d c z a i
  have hmi : cycleMultiplier d c b p=cycleMultiplier d c z p := cycleMultiplier_periodic_shift hz i
  have hmi0 : cycleMultiplier d c b p≠0 := hmi.symm ▸ hm0
  have hper' : poleCoeff d c b ai p=ai := by
    unfold b ai
    rw [poleCoeff_shift,add_comm i p,← poleCoeff_shift,hz.2,hper]
  have htel := poleCoeff_times_multiplier_telescopes hd (a:=ai) hmi0
  rw [hper',hmi] at htel
  have hder := (multiplier_initial_derivative_logsum hd hmi0).deriv
  rw [hmi] at hder
  change (1-cycleMultiplier d c z p)*ai =
    deriv (fun w=>cycleMultiplier d c w p) b/cycleMultiplier d c z p
  rw [hder,mul_div_cancel_left₀ _ hm0]
  linear_combination -htel

/-- Actual second derivative of the normalized return in any
nonzero affine unit is the true multiplier derivative in the
dynamical coordinate multiplied by that unit. -/
theorem normalized_return_second_derivative {d p : ℕ} {c z s : ℂ} (hs : s≠0) :
    deriv (deriv (fun w : ℂ=>(orbitPoint d c (z+s*w) p-z)/s)) 0 =
      s*deriv (fun w=>cycleMultiplier d c w p) z := by
  let R := fun w : ℂ=>(orbitPoint d c (z+s*w) p-z)/s
  have hDer : deriv R=(fun w : ℂ=>cycleMultiplier d c (z+s*w) p) := by
    funext w
    have hh := (((hasDerivAt_orbitPoint d c (z+s*w) p).comp w
      (((hasDerivAt_id w).const_mul s).const_add z)).sub_const z).div_const s
    have hh' : HasDerivAt R (cycleMultiplier d c (z+s*w) p*s/s) w := by simpa only [id_eq,mul_one,Function.comp_def,R] using hh
    rw [mul_div_cancel_right₀ _ hs] at hh'
    exact hh'.deriv
  change deriv (deriv R) 0=_
  rw [hDer]
  have hA : AnalyticAt ℂ (fun w=>cycleMultiplier d c w p) z :=
    (analyticAt_cycleMultiplier_joint d p (c,z)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hh := hA.differentiableAt.hasDerivAt.comp_of_eq 0 (((hasDerivAt_id 0).const_mul s).const_add z) (by simp)
  simpa only [Function.comp_def,id_eq,mul_one,mul_comm] using hh.deriv

/-- Scaled simple coefficient identity used in the actual
large-isolation and bounded-isolation extraction. -/
theorem scaled_actual_poleCoeff_return_second_derivative {d p : ℕ} (hd : 2≤d) {c z a s : ℂ}
    (hz : PeriodicPointOfPeriod d c z p) (hm0 : cycleMultiplier d c z p≠0)
    (hm1 : cycleMultiplier d c z p≠1) (hper : poleCoeff d c z a p=a) (hs : s≠0) (i : ℕ) :
    (1-cycleMultiplier d c z p)*(s*poleCoeff d c z a i)=
      deriv (deriv (fun w : ℂ=>(orbitPoint d c (orbitPoint d c z i+s*w) p-orbitPoint d c z i)/s)) 0/
        cycleMultiplier d c z p := by
  rw [normalized_return_second_derivative hs,mul_div_assoc,← actual_poleCoeff_return_second_derivative hd hz hm0 hm1 hper i]
  ring

end GeneralMultibrot.UnboundedNearNeutralCoefficients

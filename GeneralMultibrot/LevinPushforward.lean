/-
Rational quadratic-differential pushforward for the actual family z^d+c.
Degree-d formula from the logarithmic derivative and first Vieta identity of X^d−(z−c).
The analytic flux argument is separate.
-/
module

public import GeneralMultibrot.MultiplierCenterOrder
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

open Set Filter Topology Metric Function Polynomial
open scoped BigOperators

namespace GeneralMultibrot.Levin

/-- The actual preimage multiset of the noncritical power value. -/
noncomputable def powerRoots (d : ℕ) (s : ℂ) : Multiset ℂ :=
  ((X : Polynomial ℂ)^d - C s).roots

theorem powerRoots_card (d : ℕ) (s : ℂ) : (powerRoots d s).card = d := by
  rw [powerRoots, ← (IsAlgClosed.splits ((X : Polynomial ℂ)^d - C s)).natDegree_eq_card_roots,
    natDegree_X_pow_sub_C]

theorem mem_powerRoots_iff {d : ℕ} (hd : 0 < d) {s w : ℂ} :
    w ∈ powerRoots d s ↔ w^d = s := by
  unfold powerRoots
  rw [mem_roots (monic_X_pow_sub_C s hd.ne').ne_zero]
  simp [Polynomial.IsRoot,sub_eq_zero]

theorem powerRoots_nodup {d : ℕ} (hd : 0 < d) {s : ℂ} (hs : s ≠ 0) :
    (powerRoots d s).Nodup :=
  Polynomial.nodup_roots (Polynomial.separable_X_pow_sub_C s (Nat.cast_ne_zero.mpr hd.ne') hs)

/-- Exact first Vieta sum, with d arbitrary (at least two). -/
theorem powerRoots_sum_zero {d : ℕ} (hd : 2 ≤ d) (s : ℂ) : (powerRoots d s).sum = 0 := by
  let P := (X : Polynomial ℂ)^d - C s
  have hn : P.natDegree = d := natDegree_X_pow_sub_C s
  have hm : P.Monic := monic_X_pow_sub_C s (by omega)
  have hv := Polynomial.coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits P)
    (k:=d-1) (by rw [hn]; omega)
  rw [hn,show d-(d-1)=1 by omega,hm.leadingCoeff] at hv
  have hcoeff : P.coeff (d-1) = 0 := by
    simp [P,coeff_X_pow,show d-1≠d by omega,coeff_C_of_ne_zero (show d-1≠0 by omega)]
  rw [hcoeff] at hv
  have hroot : P.roots.esymm 1 = P.roots.sum := by
    simp [Multiset.esymm,Multiset.powersetCard_one]
  rw [hroot] at hv
  simp at hv
  exact hv

/-- Logarithmic derivative identity for the exact noncritical power fiber. -/
theorem powerRoots_reciprocal_sum {d : ℕ} (_hd : 0 < d) (s b : ℂ) (hb : b^d ≠ s) :
    ((powerRoots d s).map (fun w => 1/(w-b))).sum =
      (d : ℂ)*b^(d-1)/(s-b^d) := by
  let P := (X : Polynomial ℂ)^d - C s
  have hP : P.eval b ≠ 0 := by
    simp [P,sub_ne_zero.mpr hb]
  have hlog := (IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero hP
  have hneg : ((powerRoots d s).map (fun w => 1/(w-b))).sum =
      - ((powerRoots d s).map (fun w => 1/(b-w))).sum := by
    rw [← Multiset.sum_map_neg]
    congr 1
    apply Multiset.map_congr rfl
    intro w hw
    rw [← neg_sub b w, div_neg]
  rw [hneg,show powerRoots d s = P.roots from rfl, ← hlog]
  simp only [P,Polynomial.derivative_sub,Polynomial.derivative_X_pow,Polynomial.derivative_C,sub_zero,
    eval_mul,eval_pow,eval_X,eval_sub,eval_C]
  rw [show s-b^d=-(b^d-s) by ring,div_neg]

/-- Pushforward of a quadratic differential by z↦z^d+c, summing over all actual preimages. -/
noncomputable def push (d : ℕ) (c : ℂ) (Q : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((powerRoots d (z-c)).map (fun w => Q w / ((d : ℂ)*w^(d-1))^2)).sum

/-- Actual pushforward of the simple pole. The expression is valid even for b=0
as long as the target is not a critical value or the image pole. -/
theorem push_simple_pole_raw {d : ℕ} (hd : 2 ≤ d) {c z b : ℂ}
    (hs : z ≠ c) (hb : b^d ≠ z-c) :
    push d c (fun w => 1/(w-b)) z = b / ((d : ℂ)*(z-c)*((z-c)-b^d)) := by
  let s := z-c
  let M := powerRoots d s
  have hs0 : s ≠ 0 := sub_ne_zero.mpr hs
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden : s-b^d ≠ 0 := sub_ne_zero.mpr hb.symm
  have hweighted (w : ℂ) (hw : w∈M) :
      (1/(w-b))/((d : ℂ)*w^(d-1))^2 =
        (w+b+b^2/(w-b))/((d : ℂ)^2*s^2) := by
    have hwd : w^d=s := (mem_powerRoots_iff (by omega : 0 < d)).1 hw
    have hw0 : w ≠ 0 := by
      intro he
      rw [he,zero_pow (by omega : d≠0)] at hwd
      exact hs0 hwd.symm
    have hwb : w-b ≠ 0 := sub_ne_zero.mpr (fun he => hb (he ▸ hwd))
    have hwp : w^(d-1)*w=s := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1≤d),hwd]
    have hfp : (d : ℂ)*w^(d-1) = (d : ℂ)*s/w := by
      apply (eq_div_iff hw0).2
      rw [mul_assoc,hwp]
    rw [hfp]
    field_simp [hd0,hs0,hw0,hwb]
    ring
  change (M.map (fun w => (1/(w-b))/((d : ℂ)*w^(d-1))^2)).sum = _
  rw [Multiset.map_congr rfl hweighted]
  have hsumw : M.sum=0 := powerRoots_sum_zero hd s
  have hcard : M.card=d := powerRoots_card d s
  have hsumr : (M.map (fun w => 1/(w-b))).sum = (d : ℂ)*b^(d-1)/(s-b^d) :=
    powerRoots_reciprocal_sum (by omega : 0 < d) s b hb
  have hsumconst : (M.map (fun _ => b)).sum = d*b := by
    rw [Multiset.map_const',Multiset.sum_replicate,hcard,nsmul_eq_mul]
  have hb2sum : (M.map (fun w => b^2/(w-b))).sum =
      b^2*((d : ℂ)*b^(d-1)/(s-b^d)) := by
    have he : (fun w : ℂ => b^2/(w-b)) = fun w => b^2*(1/(w-b)) := by
      funext w
      ring
    rw [he,Multiset.sum_map_mul_left,hsumr]
  have hsum : (M.map (fun w => w+b+b^2/(w-b))).sum =
      (d : ℂ)*b+b^2*((d : ℂ)*b^(d-1)/(s-b^d)) := by
    have hid : (M.map (fun w => w)).sum=M.sum := by
      change (M.map id).sum=M.sum
      rw [Multiset.map_id]
    rw [Multiset.sum_map_add,Multiset.sum_map_add,hid,hsumw,hsumconst,hb2sum,zero_add]
  have he : (fun w : ℂ => (w+b+b^2/(w-b))/((d : ℂ)^2*s^2)) =
      fun w => (w+b+b^2/(w-b))*(((d : ℂ)^2*s^2)⁻¹) := by
    funext w
    rw [div_eq_mul_inv]
  rw [he,Multiset.sum_map_mul_right,hsum]
  change ((d : ℂ)*b+b^2*((d : ℂ)*b^(d-1)/(s-b^d)))*((d : ℂ)^2*s^2)⁻¹ =
    b/((d : ℂ)*s*(s-b^d))
  field_simp [hd0,hs0,hden]
  rw [mul_comm b (b^(d-1)),← pow_succ b (d-1),Nat.sub_add_cancel (by omega : 1≤d)]
  ring


/-- Differentiate an ordinary finite sum indexed with multiplicity. -/
theorem hasDerivAt_multiset_map_sum (M : Multiset ℂ) {f : ℂ → ℂ → ℂ}
    {f' : ℂ → ℂ} {b : ℂ} (h : ∀ w∈M, HasDerivAt (f w) (f' w) b) :
    HasDerivAt (fun t : ℂ => (M.map (fun w => f w t)).sum) (M.map f').sum b := by
  induction M using Multiset.induction_on with
  | empty => simpa using (hasDerivAt_const (x:=b) (0:ℂ))
  | cons w M ih =>
      have hw := h w (Multiset.mem_cons_self _ _)
      have hm := ih (fun u hu => h u (Multiset.mem_cons_of_mem hu))
      simpa only [Multiset.map_cons,Multiset.sum_cons] using hw.fun_add hm

/-- The double pole results from differentiating the exact simple-pole pushforward in b. -/
theorem push_double_pole_raw {d : ℕ} (hd : 2 ≤ d) {c z b : ℂ}
    (hs : z ≠ c) (hb : b^d ≠ z-c) :
    push d c (fun w => 1/(w-b)^2) z =
      1/((z-c)-b^d)^2 - ((d : ℂ)-1)/((d : ℂ)*(z-c)*((z-c)-b^d)) := by
  let s := z-c
  let M := powerRoots d s
  have hs0 : s ≠ 0 := sub_ne_zero.mpr hs
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden : s-b^d ≠ 0 := sub_ne_zero.mpr hb.symm
  have hpush : HasDerivAt (fun t : ℂ => push d c (fun w => 1/(w-t)) z)
      (push d c (fun w => 1/(w-b)^2) z) b := by
    apply hasDerivAt_multiset_map_sum M
    intro w hw
    have hwd : w^d=s := (mem_powerRoots_iff (by omega : 0<d)).1 hw
    have hwb : w-b ≠ 0 := sub_ne_zero.mpr (fun he => hb (he ▸ hwd))
    have hder : HasDerivAt (fun t : ℂ => 1/(w-t)) (1/(w-b)^2) b := by
      convert (hasDerivAt_const (x:=b) (1:ℂ)).div
        ((hasDerivAt_const (x:=b) w).sub (hasDerivAt_id' b)) hwb using 1
      simp [div_eq_mul_inv]
    exact hder.div_const _
  have hA : HasDerivAt (fun t : ℂ => (d:ℂ)*s*(s-t^d))
      (-(d:ℂ)*s*((d:ℂ)*b^(d-1))) b := by
    convert ((hasDerivAt_const (x:=b) s).sub ((hasDerivAt_id' b).pow d)).const_mul
      ((d:ℂ)*s) using 1
    ring
  have hder : HasDerivAt (fun t : ℂ => t/((d:ℂ)*s*(s-t^d)))
      (1/(s-b^d)^2 - ((d:ℂ)-1)/((d:ℂ)*s*(s-b^d))) b := by
    convert (hasDerivAt_id' b).div hA (mul_ne_zero (mul_ne_zero hd0 hs0) hden) using 1
    field_simp [hd0,hs0,hden]
    have he : b*b^(d-1)=b^d := by rw [mul_comm,← pow_succ b (d-1),Nat.sub_add_cancel (by omega : 1≤d)]
    linear_combination -(d:ℂ)*he
  have hpow : ContinuousAt (fun t : ℂ => t^d) b := (continuous_pow d).continuousAt
  have heq : (fun t : ℂ => push d c (fun w => 1/(w-t)) z) =ᶠ[𝓝 b]
      (fun t : ℂ => t/((d:ℂ)*s*(s-t^d))) := by
    filter_upwards [(hpow.ne_iff_eventually_ne continuousAt_const).1 hb] with t ht
    exact push_simple_pole_raw hd hs ht
  exact hpush.unique (hder.congr_of_eventuallyEq heq)

/-- The derivative factor of the actual one-step polynomial. -/
def factor (d : ℕ) (b : ℂ) : ℂ := (d : ℂ)*b^(d-1)

/-- The logarithmic derivative of the nonzero one-step derivative factor. -/
noncomputable def logFactor (d : ℕ) (b : ℂ) : ℂ := ((d : ℂ)-1)/b

/-- Resolvent partial-fraction form of the simple-pole pushforward. -/
theorem push_simple_pole {d : ℕ} (hd : 2 ≤ d) {c z b : ℂ}
    (hs : z ≠ c) (hb : b^d ≠ z-c) (hb0 : b≠0) :
    push d c (fun w => 1/(w-b)) z =
      (1/factor d b)*(1/(z-criticalIter d c b)-1/(z-c)) := by
  let s := z-c
  have hs0 : s≠0 := sub_ne_zero.mpr hs
  have hd0 : (d:ℂ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  have hden : s-b^d≠0 := sub_ne_zero.mpr hb.symm
  have he : z-criticalIter d c b=s-b^d := by simp only [criticalIter,s]; ring
  rw [push_simple_pole_raw hd hs hb,he]
  change b/((d:ℂ)*s*(s-b^d)) = (1/factor d b)*(1/(s-b^d)-1/s)
  unfold factor
  field_simp [hd0,hs0,hden,pow_ne_zero _ hb0]
  rw [mul_comm b (b^(d-1)),← pow_succ b (d-1),Nat.sub_add_cancel (by omega : 1≤d)]
  ring

/-- Resolvent partial-fraction form of the double-pole pushforward. -/
theorem push_double_pole {d : ℕ} (hd : 2 ≤ d) {c z b : ℂ}
    (hs : z ≠ c) (hb : b^d ≠ z-c) (hb0 : b≠0) :
    push d c (fun w => 1/(w-b)^2) z =
      1/(z-criticalIter d c b)^2 -
        (logFactor d b/factor d b)*(1/(z-criticalIter d c b)-1/(z-c)) := by
  let s := z-c
  have hs0 : s≠0 := sub_ne_zero.mpr hs
  have hd0 : (d:ℂ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  have hden : s-b^d≠0 := sub_ne_zero.mpr hb.symm
  have he : z-criticalIter d c b=s-b^d := by simp only [criticalIter,s]; ring
  rw [push_double_pole_raw hd hs hb,he]
  change 1/(s-b^d)^2-((d:ℂ)-1)/((d:ℂ)*s*(s-b^d)) =
    1/(s-b^d)^2-(logFactor d b/factor d b)*(1/(s-b^d)-1/s)
  unfold logFactor factor
  congr 1
  field_simp [hd0,hs0,hden,hb0,pow_ne_zero _ hb0]
  have hepow : b*b^(d-1)=b^d := by rw [mul_comm,← pow_succ b (d-1),Nat.sub_add_cancel (by omega : 1≤d)]
  linear_combination ((d:ℂ)-1)*hepow

theorem push_add (d : ℕ) (c z : ℂ) (Q R : ℂ → ℂ) :
    push d c (fun w=>Q w+R w) z = push d c Q z + push d c R z := by
  simp only [push,add_div,Multiset.sum_map_add]

theorem push_const_mul (d : ℕ) (c z a : ℂ) (Q : ℂ → ℂ) :
    push d c (fun w=>a*Q w) z = a*push d c Q z := by
  simp only [push,mul_div_assoc,Multiset.sum_map_mul_left]

theorem push_pole_pair {d : ℕ} (hd : 2 ≤ d) {c z b a : ℂ}
    (hs : z≠c) (hb : b^d≠z-c) (hb0 : b≠0) :
    push d c (fun w=>1/(w-b)^2+a*(1/(w-b))) z =
      1/(z-criticalIter d c b)^2 +
        ((a-logFactor d b)/factor d b)*(1/(z-criticalIter d c b)-1/(z-c)) := by
  rw [push_add,push_const_mul,push_double_pole hd hs hb hb0,push_simple_pole hd hs hb hb0]
  ring


/-- Pushforward commutes with a finite sum of differentials. -/
theorem push_sum_range (d n : ℕ) (c z : ℂ) (Q : ℕ→ℂ→ℂ) :
    push d c (fun w => ∑ i∈Finset.range n,Q i w) z =
      ∑ i∈Finset.range n,push d c (Q i) z := by
  induction n with
  | zero => simp [push]
  | succ n ih =>
      simp only [Finset.sum_range_succ]
      rw [push_add,ih]

/-- Exact cyclic-shift identity for finite sums whose endpoints agree. -/
theorem sum_range_shift_eq (p : ℕ) (g : ℕ→ℂ) (hg : g p=g 0) :
    (∑ i∈Finset.range p,g (i+1)) = ∑ i∈Finset.range p,g i := by
  have h := Finset.sum_range_succ' g p
  rw [Finset.sum_range_succ,hg] at h
  exact add_right_cancel h.symm

/-- Coefficients of the Levin rational cycle differential. -/
noncomputable def poleCoeff (d : ℕ) (c z A : ℂ) : ℕ→ℂ
  | 0 => A
  | i+1 => (poleCoeff d c z A i-logFactor d (orbitPoint d c z i)) /
      factor d (orbitPoint d c z i)

@[simp] theorem poleCoeff_zero (d : ℕ) (c z A : ℂ) : poleCoeff d c z A 0 = A := rfl

theorem poleCoeff_succ (d : ℕ) (c z A : ℂ) (i : ℕ) :
    poleCoeff d c z A (i+1) = (poleCoeff d c z A i-logFactor d (orbitPoint d c z i)) /
      factor d (orbitPoint d c z i) := rfl

theorem factor_ne_zero {d : ℕ} (hd : 2 ≤ d) {b : ℂ} (hb : b≠0) : factor d b≠0 :=
  mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hb)

/-- The coefficient recurrence is affine with the inverse cycle multiplier as linear part. -/
theorem poleCoeff_affine {d : ℕ} (_hd : 2 ≤ d) (c z A : ℂ) (n : ℕ)
    (hn : cycleMultiplier d c z n≠0) :
    poleCoeff d c z A n = poleCoeff d c z 0 n + A/(cycleMultiplier d c z n) := by
  induction n with
  | zero => simp
  | succ i ih =>
      rw [cycleMultiplier_succ] at hn
      have hfi : factor d (orbitPoint d c z i)≠0 := (mul_ne_zero_iff.1 hn).1
      have hmi : cycleMultiplier d c z i≠0 := (mul_ne_zero_iff.1 hn).2
      rw [poleCoeff_succ,poleCoeff_succ,ih hmi,cycleMultiplier_succ]
      change (poleCoeff d c z 0 i + A/cycleMultiplier d c z i -
        logFactor d (orbitPoint d c z i))/factor d (orbitPoint d c z i) =
        (poleCoeff d c z 0 i-logFactor d (orbitPoint d c z i))/factor d (orbitPoint d c z i) +
          A/(factor d (orbitPoint d c z i)*cycleMultiplier d c z i)
      field_simp [hfi,hmi]
      ring

/-- There is a genuinely periodic coefficient solution for every nonzero multiplier different from 1. -/
theorem exists_periodic_poleCoeff {d p : ℕ} (hd : 2 ≤ d) (c z : ℂ)
    (hm : cycleMultiplier d c z p≠0) (hm1 : cycleMultiplier d c z p≠1) :
    ∃ A : ℂ, poleCoeff d c z A p=A := by
  let μ := cycleMultiplier d c z p
  let B := poleCoeff d c z 0 p
  let A := μ*B/(μ-1)
  refine ⟨A,?_⟩
  rw [poleCoeff_affine hd c z A p hm]
  change B+A/μ=A
  dsimp [A]
  field_simp [show μ≠0 from hm,sub_ne_zero.mpr (show μ≠1 from hm1)]
  ring

/-- Actual coefficients' first moment identity. -/
theorem poleCoeff_first_moment {d p : ℕ} (hd : 2 ≤ d) {c z A : ℂ}
    (hp : PeriodicPointOfPeriod d c z p) (hm : cycleMultiplier d c z p≠0)
    (hper : poleCoeff d c z A p=A) :
    ((d:ℂ)-1)*(∑ i∈Finset.range p,orbitPoint d c z i * poleCoeff d c z A i) =
      -((d:ℂ)-1)*(p:ℂ)+(d:ℂ)*c*(∑ i∈Finset.range p,poleCoeff d c z A i) := by
  let b := orbitPoint d c z
  let a := poleCoeff d c z A
  have hb (i : ℕ) (hi : i<p) : b i≠0 := fun he => hm ((cycleMultiplier_eq_zero_iff hd c z p).2 ⟨i,hi,he⟩)
  have ha : a p=a 0 := hper.trans (poleCoeff_zero _ _ _ _).symm
  have hbs : b p=b 0 := hp.2.trans (orbitPoint_zero _ _ _).symm
  have hperProd : b p*a p=b 0*a 0 := by rw [ha,hbs]
  have hpoint (i : ℕ) (hi : i<p) :
      (d:ℂ)*(b (i+1)*a (i+1)) = b i*a i-((d:ℂ)-1)+(d:ℂ)*c*a (i+1) := by
    have hrec : a (i+1)*factor d (b i)=a i-logFactor d (b i) :=
      (div_mul_cancel₀ _ (factor_ne_zero hd (hb i hi)))
    have hrec' := congrArg (fun w : ℂ => (b i)*w) hrec
    have hbpow : b i*b i^(d-1)=b i^d := by
      rw [mul_comm,← pow_succ,Nat.sub_add_cancel (by omega : 1≤d)]
    unfold factor logFactor at hrec'
    have h1 : b i*((d:ℂ)-1)/b i=(d:ℂ)-1 := by field_simp [hb i hi]
    have hs : b (i+1)=b i^d+c := orbitPoint_succ _ _ _ _
    rw [hs]
    calc
      _ = b i*(a (i+1)*((d:ℂ)*b i^(d-1))) + (d:ℂ)*c*a (i+1) := by
        rw [← hbpow]
        ring
      _ = b i*(a i-((d:ℂ)-1)/b i)+(d:ℂ)*c*a (i+1) := by rw [hrec']
      _ = _ := by field_simp [hb i hi]
  have hsum := Finset.sum_congr rfl (fun i hi => hpoint i (Finset.mem_range.1 hi))
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at hsum
  rw [sum_range_shift_eq p (fun i => b i*a i) hperProd,sum_range_shift_eq p a ha] at hsum
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hsum
  change ((d:ℂ)-1)*(∑ i∈Finset.range p,b i*a i) =
    -((d:ℂ)-1)*(p:ℂ)+(d:ℂ)*c*(∑ i∈Finset.range p,a i)
  linear_combination hsum

/-- Derivative of a cycle multiplier along any analytic moving periodic point, expressed
as the full logarithmic derivative sum, provided the initial cycle has nonzero multiplier. -/
theorem hasDerivAt_multiplier_branch_logsum {d p : ℕ} (hd : 2 ≤ d) {c : ℂ}
    {ψ : ℂ→ℂ} (hψ : AnalyticAt ℂ ψ c) (hm : cycleMultiplier d c (ψ c) p≠0) :
    HasDerivAt (fun t => cycleMultiplier d t (ψ t) p)
      (cycleMultiplier d c (ψ c) p*(∑ i∈Finset.range p,
        logFactor d (orbitPoint d c (ψ c) i)*deriv (fun t => orbitPoint d t (ψ t) i) c)) c := by
  let g (i : ℕ) (t : ℂ) := orbitPoint d t (ψ t) i
  let u (i : ℕ) := deriv (g i) c
  let b (i : ℕ) := g i c
  have hb (i : ℕ) (hi : i<p) : b i≠0 := fun he =>
    hm ((cycleMultiplier_eq_zero_iff hd c (ψ c) p).2 ⟨i,hi,he⟩)
  have hga (i : ℕ) : AnalyticAt ℂ (g i) c :=
    AnalyticAt.comp (f:=fun t : ℂ => (t,ψ t))
      (analyticAt_orbitPoint_joint d i (c,ψ c)) (analyticAt_id.prod hψ)
  have hfactor (i : ℕ) (hi : i<p) :
      HasDerivAt (fun t => factor d (g i t))
        (factor d (b i)*logFactor d (b i)*u i) c := by
    convert ((hga i).differentiableAt.hasDerivAt.pow (d-1)).const_mul (d:ℂ) using 1
    · rfl
    · unfold factor logFactor u b
      have hg0 : g i c≠0 := hb i hi
      rw [show ((d-1:ℕ):ℂ)=(d:ℂ)-1 by exact_mod_cast (Nat.cast_sub (by omega : 1≤d))]
      have hpow : g i c^(d-1-1)*g i c=g i c^(d-1) := by
        rw [← pow_succ,Nat.sub_add_cancel (show 1≤d-1 by omega)]
      rw [← hpow]
      field_simp [hg0]
  have hrec (n : ℕ) (hn : n≤p) :
      HasDerivAt (fun t => cycleMultiplier d t (ψ t) n)
        (cycleMultiplier d c (ψ c) n*(∑ i∈Finset.range n,logFactor d (b i)*u i)) c := by
    induction n with
    | zero => simpa using (hasDerivAt_const (x:=c) (1:ℂ))
    | succ n ih =>
        have he : (fun t => cycleMultiplier d t (ψ t) (n+1)) =
            (fun t => factor d (g n t))*(fun t=>cycleMultiplier d t (ψ t) n) := by
          funext t
          exact cycleMultiplier_succ d t (ψ t) n
        rw [he,cycleMultiplier_succ,Finset.sum_range_succ]
        convert (hfactor n (by omega)).mul (ih (by omega)) using 1
        change ((factor d (b n))*cycleMultiplier d c (ψ c) n)*
          ((∑ i∈Finset.range n,logFactor d (b i)*u i)+logFactor d (b n)*u n) = _
        ring
  exact hrec p le_rfl


/-- The logarithmic derivative of the cycle multiplier is exactly the sum of the
periodic simple-pole coefficients of Levin's differential. -/
theorem poleCoeff_sum_eq_multiplier_logderiv {d p : ℕ} (hd : 2 ≤ d)
    {c A : ℂ} {ψ : ℂ→ℂ} (hψ : AnalyticAt ℂ ψ c)
    (hfix : ∀ᶠ t in 𝓝 c, orbitPoint d t (ψ t) p=ψ t)
    (hm : cycleMultiplier d c (ψ c) p≠0)
    (ha : poleCoeff d c (ψ c) A p=A) :
    (∑ i∈Finset.range p,poleCoeff d c (ψ c) A i) =
      deriv (fun t => cycleMultiplier d t (ψ t) p) c / cycleMultiplier d c (ψ c) p := by
  let g (i : ℕ) (t : ℂ) := orbitPoint d t (ψ t) i
  let u (i : ℕ) := deriv (g i) c
  let b (i : ℕ) := g i c
  let a := poleCoeff d c (ψ c) A
  have hb (i : ℕ) (hi : i<p) : b i≠0 := fun he =>
    hm ((cycleMultiplier_eq_zero_iff hd c (ψ c) p).2 ⟨i,hi,he⟩)
  have hga (i : ℕ) : AnalyticAt ℂ (g i) c :=
    AnalyticAt.comp (f:=fun t : ℂ => (t,ψ t))
      (analyticAt_orbitPoint_joint d i (c,ψ c)) (analyticAt_id.prod hψ)
  have hstep (i : ℕ) : u (i+1) = factor d (b i)*u i + 1 := by
    have hf : g (i+1) = g i ^ d + id := by
      funext t
      exact orbitPoint_succ _ _ _ _
    have hd' : HasDerivAt (g (i+1)) (factor d (b i)*u i+1) c := by
      rw [hf]
      exact ((hga i).differentiableAt.hasDerivAt.pow d).add (hasDerivAt_id c)
    exact hd'.deriv
  have hueq : g p =ᶠ[𝓝 c] g 0 := hfix.mono (fun t ht => by simpa [g] using ht)
  have hup : u p=u 0 := hueq.deriv_eq
  have hap : a p=a 0 := ha.trans (poleCoeff_zero _ _ _ _).symm
  have hprod : a p*u p=a 0*u 0 := by rw [hap,hup]
  have hpoint (i : ℕ) (hi : i<p) :
      a (i+1)=a (i+1)*u (i+1)-a i*u i+logFactor d (b i)*u i := by
    rw [hstep]
    have hrec : a (i+1)*factor d (b i)=a i-logFactor d (b i) :=
      div_mul_cancel₀ _ (factor_ne_zero hd (hb i hi))
    linear_combination -(u i)*hrec
  have hsum := Finset.sum_congr rfl (fun i hi => hpoint i (Finset.mem_range.1 hi))
  rw [sum_range_shift_eq p a hap,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    sum_range_shift_eq p (fun i => a i*u i) hprod,sub_self,zero_add] at hsum
  have hder := (hasDerivAt_multiplier_branch_logsum hd hψ hm).deriv
  rw [hder,mul_div_cancel_left₀ _ hm]
  exact hsum

/-- The actual rational differential with poles along one marked finite orbit. -/
noncomputable def cycleQ (d p : ℕ) (c z A w : ℂ) : ℂ :=
  ∑ i∈Finset.range p, (1/(w-orbitPoint d c z i)^2+
    poleCoeff d c z A i*(1/(w-orbitPoint d c z i)))

/-- Exact degree-d pushforward identity for the full cycle differential. -/
theorem push_cycleQ {d p : ℕ} (hd : 2 ≤ d) {c z A w : ℂ}
    (hp : PeriodicPointOfPeriod d c z p) (hm : cycleMultiplier d c z p≠0)
    (ha : poleCoeff d c z A p=A)
    (hwc : w≠c) (hwb : ∀ i<p,w≠orbitPoint d c z i) :
    push d c (cycleQ d p c z A) w = cycleQ d p c z A w -
      (∑ i∈Finset.range p,poleCoeff d c z A i)*(1/(w-c)) := by
  let b := orbitPoint d c z
  let a := poleCoeff d c z A
  let T (i : ℕ) (u : ℂ) := 1/(u-b i)^2+a i*(1/(u-b i))
  have hb0 (i : ℕ) (hi : i<p) : b i≠0 := fun he =>
    hm ((cycleMultiplier_eq_zero_iff hd c z p).2 ⟨i,hi,he⟩)
  have hap : a p=a 0 := ha.trans (poleCoeff_zero _ _ _ _).symm
  have hbp : b p=b 0 := hp.2.trans (orbitPoint_zero _ _ _).symm
  have hTp : T p w=T 0 w := by simp [T,hap,hbp]
  have hloc (i : ℕ) (hi : i<p) :
      push d c (T i) w = T (i+1) w-a (i+1)*(1/(w-c)) := by
    have hn : w≠b (i+1) := by
      by_cases he : i+1=p
      · rw [he,hbp]
        exact hwb 0 hp.1
      · exact hwb (i+1) (by omega)
    have hden : (b i)^d≠w-c := by
      intro he
      apply hn
      show w = orbitPoint d c z (i+1)
      rw [orbitPoint_succ,show orbitPoint d c z i^d=w-c from he,sub_add_cancel]
    have hstep : criticalIter d c (b i)=b (i+1) := (orbitPoint_succ _ _ _ _).symm
    have hrec : (a i-logFactor d (b i))/factor d (b i)=a (i+1) := rfl
    rw [show T i = (fun u=>1/(u-b i)^2+a i*(1/(u-b i))) from rfl,
      push_pole_pair hd hwc hden (hb0 i hi),hstep,hrec]
    dsimp [T]
    ring
  change push d c (fun u=>∑ i∈Finset.range p,T i u) w =
    (∑ i∈Finset.range p,T i w)-(∑ i∈Finset.range p,a i)*(1/(w-c))
  rw [push_sum_range]
  calc
    _ = ∑ i∈Finset.range p,(T (i+1) w-a (i+1)*(1/(w-c))) :=
      Finset.sum_congr rfl (fun i hi=>hloc i (Finset.mem_range.1 hi))
    _ = _ := by
      rw [Finset.sum_sub_distrib,← Finset.sum_mul,sum_range_shift_eq p (fun i=>T i w) hTp,
        sum_range_shift_eq p a hap]

/-- The fully actual Levin differential data forced by a critical point of the multiplier
map away from zero. The analytic contradiction is separated from this algebraic theorem. -/
structure InvariantCycleData (d p : ℕ) (c z : ℂ) where
  initialCoeff : ℂ
  periodicCoeff : poleCoeff d c z initialCoeff p=initialCoeff
  residueSum : (∑ i∈Finset.range p,poleCoeff d c z initialCoeff i)=0
  momentSum : (∑ i∈Finset.range p,orbitPoint d c z i*poleCoeff d c z initialCoeff i)=-(p:ℂ)
  pushInvariant : ∀ w : ℂ, w≠c → (∀ i<p,w≠orbitPoint d c z i) →
    push d c (cycleQ d p c z initialCoeff) w=cycleQ d p c z initialCoeff w

/-- If the genuine attracting multiplier derivative vanishes away from a center, the
exact finite-orbit rational invariant differential with normalized double-pole coefficients
exists. No area or quasiconformal assertions are assumed in constructing it. -/
theorem exists_invariantCycleData_of_multiplier_deriv_zero {d p : ℕ} (hd : 2 ≤ d)
    {c z : ℂ} (hz : ExactPeriodicPoint d c z p)
    (hm : ‖cycleMultiplier d c z p‖<1) (hm0 : cycleMultiplier d c z p≠0)
    (hder : deriv (attractingMultiplier d p) c=0) :
    Nonempty (InvariantCycleData d p c z) := by
  have hm1 : cycleMultiplier d c z p≠1 := by
    intro h
    rw [h,norm_one] at hm
    exact lt_irrefl _ hm
  obtain ⟨ψ,hψ0,hψ,hfix⟩ := exists_analytic_periodic_branch hz.periodic.2 hm1
  have hcL : c∈attractingPeriodLocus d p := ⟨z,hz,hm⟩
  have hma := analyticAt_branch_multiplier (d:=d) (n:=p) hψ
  have hmem : {u : ℂ | ‖u‖<1} ∈ 𝓝 (cycleMultiplier d c (ψ c) p) :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa [Set.mem_ofPred_eq,hψ0] using hm)
  have heq : (fun t => cycleMultiplier d t (ψ t) p)=ᶠ[𝓝 c] attractingMultiplier d p := by
    filter_upwards [(isOpen_attractingPeriodLocus d p).mem_nhds hcL,hfix,
      hma.continuousAt.preimage_mem_nhds hmem] with t ht htf htm
    exact (attractingMultiplier_eq_of_attracting hd ht ⟨hz.1,htf⟩ htm).symm
  have hderb := heq.deriv_eq.trans hder
  obtain ⟨A,hA⟩ := exists_periodic_poleCoeff hd c z hm0 hm1
  have hsum := poleCoeff_sum_eq_multiplier_logderiv hd hψ hfix
    (by rwa [hψ0]) (by rwa [hψ0])
  rw [hψ0,hderb,zero_div] at hsum
  have hmoment := poleCoeff_first_moment hd hz.periodic hm0 hA
  rw [hsum,mul_zero,add_zero] at hmoment
  have hd1 : (d:ℂ)-1≠0 := by
    rw [← show ((d-1:ℕ):ℂ)=(d:ℂ)-1 by exact_mod_cast (Nat.cast_sub (by omega : 1≤d))]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hmoment' : (∑ i∈Finset.range p,orbitPoint d c z i*poleCoeff d c z A i)=-(p:ℂ) := by
    apply mul_left_cancel₀ hd1
    linear_combination hmoment
  refine ⟨⟨A,hA,hsum,hmoment',?_⟩⟩
  intro w hwc hwb
  rw [push_cycleQ hd hz.periodic hm0 hA hwc hwb,hsum,zero_mul,sub_zero]

end GeneralMultibrot.Levin

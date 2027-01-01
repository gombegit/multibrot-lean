/-
Private GeneralMultibrot research development.
This module gives the concrete degree-d Blaschke/Cayley algebra needed for
the near-root return model in the unbounded satellite hand proof.
No analytic convergence or parameter-chart estimate is assumed as an axiom.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

namespace GeneralMultibrot.UnboundedReturnModel

/-! # Normalized real Blaschke return and Cayley variable. -/

def mobius (t y : ℝ) : ℝ := (t-y)/(1-t*y)

def cayley (y : ℝ) : ℝ := (1+y)/(1-y)

def sigma (t : ℝ) : ℝ := (1-t)/(1+t)

/-- Rational representation of `tanh(d * arctanh w)` on the real disk.
We use this exact polynomial quotient, not an approximation. -/
def tanhPower (d : ℕ) (w : ℝ) : ℝ :=
  ((1+w)^d - (1-w)^d) / ((1+w)^d + (1-w)^d)

/-- The actual normalized degree-d Blaschke return, restricted to real input. -/
def returnMap (d : ℕ) (t y : ℝ) : ℝ :=
  mobius (t^d) ((mobius t y)^d)

theorem sigma_pos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 < sigma t := by
  unfold sigma
  exact div_pos (by linarith) (by linarith)

theorem sigma_le_one {t : ℝ} (ht0 : 0 ≤ t) (_ht1 : t < 1) :
    sigma t ≤ 1 := by
  unfold sigma
  apply (div_le_iff₀ (by linarith : 0 < 1+t)).2
  linarith

theorem cayley_pos {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    0 < cayley y := by
  unfold cayley
  exact div_pos (by linarith) (by linarith)

theorem cayley_ge_one {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    1 ≤ cayley y := by
  unfold cayley
  apply (le_div_iff₀ (by linarith : 0 < 1-y)).2
  linarith

theorem mobius_denom_pos {t y : ℝ} (_ht0 : 0 ≤ t) (ht1 : t < 1)
    (hy0 : 0 ≤ y) (hy : y ≤ t) : 0 < 1-t*y := by
  have hty : t*y ≤ y := by
    simpa using mul_le_mul_of_nonneg_right ht1.le hy0
  linarith

theorem mobius_range {t y : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hy0 : 0 ≤ y) (hy : y ≤ t) : 0 ≤ mobius t y ∧ mobius t y ≤ t := by
  have hd := mobius_denom_pos ht0 ht1 hy0 hy
  constructor
  · exact div_nonneg (sub_nonneg.mpr hy) hd.le
  · unfold mobius
    apply (div_le_iff₀ hd).2
    have ht2 : t^2 ≤ 1 := by
      simpa using pow_le_pow_left₀ ht0 ht1.le 2
    have h2y := mul_le_mul_of_nonneg_right ht2 hy0
    nlinarith

theorem critical_power_lt_one {d : ℕ} {t : ℝ}
    (hd : 0 < d) (ht0 : 0 ≤ t) (ht1 : t < 1) : t^d < 1 := by
  simpa using pow_lt_pow_left₀ ht1 ht0 (Nat.ne_of_gt hd)

theorem returnMap_range {d : ℕ} {t y : ℝ} (hd : 0 < d)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hy0 : 0 ≤ y) (hy : y ≤ t) :
    0 ≤ returnMap d t y ∧ returnMap d t y ≤ t^d := by
  obtain ⟨h0,h1⟩ := mobius_range ht0 ht1 hy0 hy
  exact mobius_range (pow_nonneg ht0 _) (critical_power_lt_one hd ht0 ht1)
    (pow_nonneg h0 _) (pow_le_pow_left₀ h0 h1 d)

theorem sigma_cayley_le_one {t y : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (_hy0 : 0 ≤ y) (hy : y ≤ t) : sigma t * cayley y ≤ 1 := by
  unfold sigma cayley
  rw [div_mul_div_comm]
  have hy1 : y < 1 := lt_of_le_of_lt hy ht1
  have hd : 0 < (1+t)*(1-y) := mul_pos (by linarith) (by linarith)
  apply (div_le_iff₀ hd).2
  nlinarith

theorem mobius_eq_cayley {t y : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hy0 : 0 ≤ y) (hy : y ≤ t) :
    mobius t y = (1-sigma t*cayley y)/(1+sigma t*cayley y) := by
  have hy1 : y < 1 := lt_of_le_of_lt hy ht1
  have hd := mobius_denom_pos ht0 ht1 hy0 hy
  have hs := sigma_pos ht0 ht1
  have hu := cayley_pos hy0 hy1
  have hd' : 1+sigma t*cayley y ≠ 0 := by positivity
  unfold mobius sigma cayley at *
  field_simp
  nlinarith

theorem cayley_mobius {t y : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hy0 : 0 ≤ y) (hy : y ≤ t) :
    cayley (mobius t y) = 1 / (sigma t * cayley y) := by
  have hy1 : y < 1 := lt_of_le_of_lt hy ht1
  rw [mobius_eq_cayley ht0 ht1 hy0 hy]
  let w := sigma t*cayley y
  have hw : 0 < w := mul_pos (sigma_pos ht0 ht1) (cayley_pos hy0 hy1)
  have hd : 1+w ≠ 0 := by linarith
  change cayley ((1-w)/(1+w)) = 1/w
  unfold cayley
  have hplus : 1+(1-w)/(1+w)=2/(1+w) := by
    field_simp [hd]
    ring
  have hminus : 1-(1-w)/(1+w)=2*w/(1+w) := by
    field_simp [hd]
    ring
  rw [hplus, hminus]
  field_simp [hd, hw.ne']

theorem tanhPower_pos {d : ℕ} {w : ℝ} (hd : 0 < d)
    (hw0 : 0 < w) (hw : w ≤ 1) : 0 < tanhPower d w := by
  have hbase : 0 ≤ 1-w := by linarith
  have hlt : (1-w)^d < (1+w)^d :=
    pow_lt_pow_left₀ (by linarith) hbase (Nat.ne_of_gt hd)
  have hden : 0 < (1+w)^d+(1-w)^d :=
    add_pos_of_pos_of_nonneg (pow_pos (by linarith) _) (pow_nonneg hbase _)
  exact div_pos (sub_pos.mpr hlt) hden

theorem tanhPower_le_one {d : ℕ} {w : ℝ} (hw0 : 0 < w) (hw : w ≤ 1) :
    tanhPower d w ≤ 1 := by
  have hbase : 0 ≤ 1-w := by linarith
  have hden : 0 < (1+w)^d+(1-w)^d :=
    add_pos_of_pos_of_nonneg (pow_pos (by linarith) _) (pow_nonneg hbase _)
  unfold tanhPower
  apply (div_le_iff₀ hden).2
  linarith [pow_nonneg hbase d]

theorem tanhPower_as_ratio {d : ℕ} {w : ℝ} (hw0 : 0 < w) (hw : w ≤ 1) :
    tanhPower d w = (1-((1-w)/(1+w))^d)/(1+((1-w)/(1+w))^d) := by
  have ha : 0 < 1+w := by linarith
  have hb : 0 ≤ 1-w := by linarith
  have hden : 0 < (1+w)^d+(1-w)^d :=
    add_pos_of_pos_of_nonneg (pow_pos ha _) (pow_nonneg hb _)
  have hratio : 0 ≤ (1-w)/(1+w) := div_nonneg hb ha.le
  have hden' : 1+((1-w)/(1+w))^d ≠ 0 := by positivity
  unfold tanhPower
  rw [div_pow]
  field_simp

/-- The rational tanh power at the critical-scale coordinate is exactly the
scale coordinate of the degree-d critical value. -/
theorem tanhPower_sigma {d : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    tanhPower d (sigma t) = sigma (t^d) := by
  have hs := sigma_pos ht0 ht1
  have hs1 := sigma_le_one ht0 ht1
  rw [tanhPower_as_ratio hs hs1]
  have he : (1-sigma t)/(1+sigma t)=t := by
    have hden : 1+sigma t ≠ 0 := by positivity
    unfold sigma at *
    field_simp
    ring
  rw [he]
  rfl

/-- The exact Cayley conjugacy used in the near-neutral real orbit proof.
No asymptotic limit or estimate appears as an assumption. -/
theorem returnMap_cayley {d : ℕ} {t y : ℝ} (hd : 0 < d)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hy0 : 0 ≤ y) (hy : y ≤ t) :
    cayley (returnMap d t y) = tanhPower d (sigma t*cayley y) / tanhPower d (sigma t) := by
  have hy1 : y < 1 := lt_of_le_of_lt hy ht1
  have hsp := sigma_pos ht0 ht1
  have hsc : 0 < sigma t*cayley y := mul_pos hsp (cayley_pos hy0 hy1)
  have hsc1 := sigma_cayley_le_one ht0 ht1 hy0 hy
  rw [tanhPower_sigma ht0 ht1, tanhPower_as_ratio hsc hsc1, ← mobius_eq_cayley ht0 ht1 hy0 hy]
  have h0 := (mobius_range ht0 ht1 hy0 hy).1
  have h1 := (mobius_range ht0 ht1 hy0 hy).2
  have htD := critical_power_lt_one hd ht0 ht1
  have hp0 : 0 ≤ (mobius t y)^d := pow_nonneg h0 _
  have hp1 : (mobius t y)^d ≤ t^d := pow_le_pow_left₀ h0 h1 _
  unfold returnMap
  rw [cayley_mobius (pow_nonneg ht0 _) htD hp0 hp1]
  have hsD := sigma_pos (pow_nonneg ht0 _) htD
  have hpden : 0 < 1-(mobius t y)^d := by linarith
  have hpden' : 0 < 1+(mobius t y)^d := by linarith
  unfold cayley
  field_simp

/-! ## Exact squared reciprocal recurrence -/

def recipSquare (y : ℝ) : ℝ := 1/(cayley y)^2

/-- The function `S_d(v)=v/H_d(√v)^2` appearing in the quantitative orbit
calculation. The recurrence only uses strictly positive arguments. -/
def sRatio (d : ℕ) (v : ℝ) : ℝ := v/(tanhPower d (Real.sqrt v))^2

theorem recipSquare_pos {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    0 < recipSquare y := by
  unfold recipSquare
  exact div_pos zero_lt_one (pow_pos (cayley_pos hy0 hy1) _)

theorem recipSquare_lt_one {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    recipSquare y < 1 := by
  have hu : 1 < cayley y := by
    unfold cayley
    apply (lt_div_iff₀ (by linarith : 0 < 1-y)).2
    linarith
  have h2 : 1 < (cayley y)^2 := by nlinarith
  unfold recipSquare
  apply (div_lt_iff₀ (by linarith : 0 < (cayley y)^2)).2
  simpa using h2

theorem sqrt_scaled_recipSquare {t y : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hy0 : 0 ≤ y) (hy1 : y < 1) :
    Real.sqrt ((sigma t)^2/recipSquare y) = sigma t*cayley y := by
  have hs := sigma_pos ht0 ht1
  have hu := cayley_pos hy0 hy1
  have heq : (sigma t)^2/recipSquare y=(sigma t*cayley y)^2 := by
    unfold recipSquare
    field_simp
  rw [heq, Real.sqrt_sq (mul_nonneg hs.le hu.le)]

theorem sRatio_sigma_pos {d : ℕ} {t : ℝ} (hd : 0 < d)
    (ht0 : 0 ≤ t) (ht1 : t < 1) : 0 < sRatio d ((sigma t)^2) := by
  have hs := sigma_pos ht0 ht1
  have hp := tanhPower_pos hd hs (sigma_le_one ht0 ht1)
  unfold sRatio
  rw [Real.sqrt_sq hs.le]
  exact div_pos (pow_pos hs _) (pow_pos hp _)

/-- Exact recurrence `r' = r S_d(σ²/r)/S_d(σ²)` for the actual normalized
return. In particular the expression in the hand proof retains `d`
through the rational function `H_d`, rather than specializing to a quadratic. -/
theorem returnMap_recipSquare {d : ℕ} {t y : ℝ} (hd : 0 < d)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hy0 : 0 ≤ y) (hy : y ≤ t) :
    recipSquare (returnMap d t y) =
      recipSquare y * sRatio d ((sigma t)^2/recipSquare y)/sRatio d ((sigma t)^2) := by
  have hy1 : y < 1 := lt_of_le_of_lt hy ht1
  have hs := sigma_pos ht0 ht1
  have hu := cayley_pos hy0 hy1
  have hpH := tanhPower_pos hd hs (sigma_le_one ht0 ht1)
  have hwH := tanhPower_pos hd (mul_pos hs hu) (sigma_cayley_le_one ht0 ht1 hy0 hy)
  unfold sRatio
  rw [sqrt_scaled_recipSquare ht0 ht1 hy0 hy1, Real.sqrt_sq hs.le]
  unfold recipSquare
  rw [returnMap_cayley hd ht0 ht1 hy0 hy]
  field_simp

/-- Divided-difference version of the same exact recurrence, for the
nonzero real orbit before its limit at zero. -/
theorem returnMap_recipSquare_increment {d : ℕ} {t y : ℝ} (hd : 0 < d)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hy0 : 0 < y) (hy : y ≤ t) :
    recipSquare (returnMap d t y) - recipSquare y =
      (sigma t)^2 * (1-recipSquare y) *
        ((sRatio d ((sigma t)^2/recipSquare y)-sRatio d ((sigma t)^2)) /
          ((sigma t)^2/recipSquare y-(sigma t)^2)) / sRatio d ((sigma t)^2) := by
  have hy1 : y < 1 := lt_of_le_of_lt hy ht1
  have hr := recipSquare_pos hy0.le hy1
  have hr1 := recipSquare_lt_one hy0 hy1
  have hs := sigma_pos ht0 ht1
  have hS := sRatio_sigma_pos hd ht0 ht1
  have hdelta : 0 < (sigma t)^2/recipSquare y-(sigma t)^2 := by
    have hmul : (sigma t)^2 * recipSquare y < (sigma t)^2 := by
      simpa using mul_lt_mul_of_pos_left hr1 (pow_pos hs 2)
    exact sub_pos.mpr ((lt_div_iff₀ hr).2 hmul)
  rw [returnMap_recipSquare hd ht0 ht1 hy0.le hy]
  field_simp

theorem critical_recipSquare {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    recipSquare t = (sigma t)^2 := by
  have hu := cayley_pos ht0 ht1
  have hs := sigma_pos ht0 ht1
  unfold recipSquare cayley sigma at *
  field_simp

/-! ## Rational extension at the origin, including its exact positive slope

The even/odd polynomials below are defined recursively, so this part does
not assume a binomial coefficient identity. Their first derivatives and
the exact degree-dependent slope of `S_d` are calculated directly. -/

def evenOdd (d : ℕ) (v : ℝ) : ℝ × ℝ :=
  Nat.rec (1,0) (fun _ p => (p.1 + v*p.2, p.2+p.1)) d

def evenPoly (d : ℕ) (v : ℝ) : ℝ := (evenOdd d v).1

def oddPoly (d : ℕ) (v : ℝ) : ℝ := (evenOdd d v).2

theorem evenPoly_succ (d : ℕ) (v : ℝ) :
    evenPoly (d+1) v = evenPoly d v + v*oddPoly d v := rfl

theorem oddPoly_succ (d : ℕ) (v : ℝ) :
    oddPoly (d+1) v = oddPoly d v + evenPoly d v := rfl

theorem evenOdd_power_identity (d : ℕ) (w : ℝ) :
    evenPoly d (w^2) + w*oddPoly d (w^2) = (1+w)^d ∧
    evenPoly d (w^2) - w*oddPoly d (w^2) = (1-w)^d := by
  induction d with
  | zero => simp [evenPoly, oddPoly, evenOdd]
  | succ d ih =>
    obtain ⟨hp,hm⟩ := ih
    constructor
    · rw [evenPoly_succ, oddPoly_succ, pow_succ (1+w) d, ← hp]
      ring
    · rw [evenPoly_succ, oddPoly_succ, pow_succ (1-w) d, ← hm]
      ring

theorem evenOdd_at_zero (d : ℕ) :
    evenPoly d 0 = 1 ∧ oddPoly d 0 = (d : ℝ) := by
  induction d with
  | zero => simp [evenPoly, oddPoly, evenOdd]
  | succ d ih =>
    constructor
    · simp [evenPoly_succ, ih.1]
    · simp [oddPoly_succ, ih.1, ih.2, Nat.cast_succ]

theorem evenOdd_lower (d : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    1 ≤ evenPoly d v ∧ (d : ℝ) ≤ oddPoly d v := by
  induction d with
  | zero => simp [evenPoly, oddPoly, evenOdd]
  | succ d ih =>
    have ho : 0 ≤ oddPoly d v := le_trans (Nat.cast_nonneg d) ih.2
    constructor
    · rw [evenPoly_succ]
      linarith [mul_nonneg hv ho]
    · rw [oddPoly_succ, Nat.cast_succ]
      linarith [ih.1,ih.2]

theorem tanhPower_evenOdd {d : ℕ} (w : ℝ) :
    tanhPower d w = w*oddPoly d (w^2)/evenPoly d (w^2) := by
  have hE : 0 < evenPoly d (w^2) := by linarith [(evenOdd_lower d (sq_nonneg w)).1]
  obtain ⟨hp,hm⟩ := evenOdd_power_identity d w
  have hnum : (1+w)^d-(1-w)^d = 2*w*oddPoly d (w^2) := by
    rw [← hp, ← hm]
    ring
  have hden : (1+w)^d+(1-w)^d = 2*evenPoly d (w^2) := by
    rw [← hp, ← hm]
    ring
  unfold tanhPower
  rw [hnum,hden]
  field_simp

/-- This function genuinely extends `sRatio` on the positive real axis. -/
def sRatioExtension (d : ℕ) (v : ℝ) : ℝ := (evenPoly d v / oddPoly d v)^2

theorem sRatio_eq_extension {d : ℕ} {v : ℝ} (hd : 0 < d) (hv : 0 < v) :
    sRatio d v = sRatioExtension d v := by
  have hw : 0 < Real.sqrt v := Real.sqrt_pos.2 hv
  have hsq := Real.sq_sqrt hv.le
  have hE : 0 < evenPoly d v := by linarith [(evenOdd_lower d hv.le).1]
  have hO : 0 < oddPoly d v := lt_of_lt_of_le (Nat.cast_pos.2 hd) (evenOdd_lower d hv.le).2
  unfold sRatio sRatioExtension
  rw [tanhPower_evenOdd, hsq]
  field_simp
  rw [hsq]

theorem sRatioExtension_zero {d : ℕ} :
    sRatioExtension d 0 = 1/(d:ℝ)^2 := by
  unfold sRatioExtension
  rw [(evenOdd_at_zero d).1,(evenOdd_at_zero d).2, div_pow]
  simp

/-- Derivatives of the even and odd polynomials at zero, by a single
induction on the actual degree. -/
theorem evenOdd_hasDerivAt_zero (d : ℕ) :
    HasDerivAt (evenPoly d) ((d:ℝ)*((d:ℝ)-1)/2) 0 ∧
    HasDerivAt (oddPoly d) ((d:ℝ)*((d:ℝ)-1)*((d:ℝ)-2)/6) 0 := by
  induction d with
  | zero =>
    constructor
    · convert (hasDerivAt_const (0:ℝ) (1:ℝ)) using 1
      · rfl
      · norm_num
    · convert (hasDerivAt_const (0:ℝ) (0:ℝ)) using 1
      · rfl
      · norm_num
  | succ d ih =>
    have hId : HasDerivAt (fun x : ℝ => x) 1 0 := hasDerivAt_id 0
    obtain ⟨he,ho⟩ := ih
    have hprod := hId.mul ho
    have hp := he.add hprod
    have hm := ho.add he
    constructor
    · convert hp using 1
      · funext v
        exact evenPoly_succ d v
      · rw [(evenOdd_at_zero d).2,Nat.cast_succ]
        ring
    · convert hm using 1
      · funext v
        exact oddPoly_succ d v
      · rw [Nat.cast_succ]
        ring

/-- The exact first derivative at the previously removable singularity
of `S_d(v)`. This is strictly positive for all d≥2. -/
theorem sRatioExtension_hasDerivAt_zero {d : ℕ} (hd : 0 < d) :
    HasDerivAt (sRatioExtension d) (2*((d:ℝ)^2-1)/(3*(d:ℝ)^2)) 0 := by
  obtain ⟨he,ho⟩ := evenOdd_hasDerivAt_zero d
  have hdne : (d:ℝ) ≠ 0 := (Nat.cast_pos.2 hd).ne'
  have hz : oddPoly d 0 ≠ 0 := by rw [(evenOdd_at_zero d).2]; exact hdne
  have h := (he.div ho hz).pow 2
  convert h using 1
  · rfl
  · rw [Pi.div_apply,(evenOdd_at_zero d).1,(evenOdd_at_zero d).2]
    norm_num
    field_simp [hdne]
    ring

theorem sRatioExtension_deriv_zero_positive {d : ℕ} (hd : 2 ≤ d) :
    0 < deriv (sRatioExtension d) 0 := by
  rw [(sRatioExtension_hasDerivAt_zero (by omega : 0 < d)).deriv]
  have hd' : (2:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  apply div_pos
  · nlinarith
  · positivity

/-! ## Global secant estimates: an elementary induction in the degree

These estimates do not depend on a concavity theorem for the hyperbolic
tangent, or merely on the derivative at the origin. They apply to every
pair of arguments in `[0,1]`. -/

def rRatio (d : ℕ) (v : ℝ) : ℝ := evenPoly d v / oddPoly d v

theorem rRatio_succ {d : ℕ} {v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) :
    rRatio (d+1) v = (rRatio d v + v)/(1+rRatio d v) := by
  have hE : 0 < evenPoly d v := by linarith [(evenOdd_lower d hv).1]
  have hO : 0 < oddPoly d v := lt_of_lt_of_le (Nat.cast_pos.2 hd) (evenOdd_lower d hv).2
  unfold rRatio
  rw [evenPoly_succ,oddPoly_succ]
  have hsum : 0 < oddPoly d v + evenPoly d v := add_pos hO hE
  have hratio : 0 < evenPoly d v / oddPoly d v := div_pos hE hO
  have hden : 0 < 1 + evenPoly d v / oddPoly d v := by linarith
  field_simp

theorem rRatio_one (v : ℝ) : rRatio 1 v = 1 := by
  simp [rRatio,evenPoly,oddPoly,evenOdd]

theorem rRatio_bounds {d : ℕ} (hd : 0 < d) {v : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) : 1/(d:ℝ) ≤ rRatio d v ∧ rRatio d v ≤ 1 := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hzero : d = 0
    · subst d
      simp [rRatio_one]
    · have hdp : 0 < d := Nat.pos_of_ne_zero hzero
      obtain ⟨hl,hu⟩ := ih hdp
      have hD : 0 < (d:ℝ) := Nat.cast_pos.2 hdp
      have hrp : 0 < rRatio d v := lt_of_lt_of_le (by positivity) hl
      have hden : 0 < 1+rRatio d v := by linarith
      rw [rRatio_succ hdp hv0,Nat.cast_succ]
      constructor
      · apply (le_div_iff₀ hden).2
        have hdenD : 0 < (d:ℝ)+1 := by positivity
        have hprod := (div_le_iff₀ hD).1 hl
        rw [div_mul_eq_mul_div,one_mul]
        apply (div_le_iff₀ hdenD).2
        nlinarith [mul_nonneg hD.le hv0]
      · apply (div_le_iff₀ hden).2
        linarith

theorem rRatio_secant_succ {d : ℕ} (hd : 0 < d) {v w : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    rRatio (d+1) w-rRatio (d+1) v =
    (w-v)/(1+rRatio d w) +
      (rRatio d w-rRatio d v)*(1-v)/((1+rRatio d w)*(1+rRatio d v)) := by
  rw [rRatio_succ hd hv0,rRatio_succ hd hw0]
  have hrw : 0 < rRatio d w := lt_of_lt_of_le (by positivity) (rRatio_bounds hd hw0 hw1).1
  have hrv : 0 < rRatio d v := lt_of_lt_of_le (by positivity) (rRatio_bounds hd hv0 hv1).1
  have hwden : 0 < 1+rRatio d w := by linarith
  have hvden : 0 < 1+rRatio d v := by linarith
  field_simp
  ring

/-- Nonnegative and upper secant bounds for the real rational ratio.
For d≥2 the same induction yields a universal slope lower bound 1/2. -/
theorem rRatio_secant {d : ℕ} (hd : 0 < d) {v w : ℝ}
    (hv0 : 0 ≤ v) (hvw : v ≤ w) (hw1 : w ≤ 1) :
    0 ≤ rRatio d w-rRatio d v ∧
    rRatio d w-rRatio d v ≤ ((d:ℝ)-1)*(w-v) ∧
    (2 ≤ d → (w-v)/2 ≤ rRatio d w-rRatio d v) := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hzero : d = 0
    · subst d
      simp [rRatio_one]
    · have hdp : 0 < d := Nat.pos_of_ne_zero hzero
      have hv1 := le_trans hvw hw1
      have hw0 := le_trans hv0 hvw
      obtain ⟨hmono,hu,_hl⟩ := ih hdp
      obtain ⟨hlv,huv⟩ := rRatio_bounds hdp hv0 hv1
      obtain ⟨hlw,huw⟩ := rRatio_bounds hdp hw0 hw1
      have hrv : 0 < rRatio d v := lt_of_lt_of_le (by positivity) hlv
      have hrw : 0 < rRatio d w := lt_of_lt_of_le (by positivity) hlw
      have ha : 0 < 1+rRatio d w := by linarith
      have hb : 0 < 1+rRatio d v := by linarith
      have hab : 0 < (1+rRatio d w)*(1+rRatio d v) := mul_pos ha hb
      have huv' : 0 ≤ 1-v := by linarith
      have hdif : 0 ≤ w-v := sub_nonneg.mpr hvw
      have ht0 : 0 ≤ (rRatio d w-rRatio d v)*(1-v)/((1+rRatio d w)*(1+rRatio d v)) := by positivity
      have ht1 : (rRatio d w-rRatio d v)*(1-v)/((1+rRatio d w)*(1+rRatio d v)) ≤ rRatio d w-rRatio d v := by
        apply (div_le_iff₀ hab).2
        apply mul_le_mul_of_nonneg_left _ hmono
        nlinarith [mul_nonneg hrv.le hrw.le]
      have hf0 : 0 ≤ (w-v)/(1+rRatio d w) := by positivity
      have hf1 : (w-v)/(1+rRatio d w) ≤ w-v := by
        apply (div_le_iff₀ ha).2
        nlinarith [mul_nonneg hdif hrw.le]
      have hfl : (w-v)/2 ≤ (w-v)/(1+rRatio d w) := by
        exact div_le_div_of_nonneg_left hdif ha (by linarith)
      rw [rRatio_secant_succ hdp hv0 hv1 hw0 hw1,Nat.cast_succ]
      constructor
      · positivity
      constructor
      · linarith
      · intro _
        linarith

/-- Actual all-degree `S_d` secants on the entire closed interval.
The lower coefficient is independent of the point and the upper
coefficient depends only on the degree. -/
theorem sRatioExtension_secant {d : ℕ} (hd : 2 ≤ d) {v w : ℝ}
    (hv0 : 0 ≤ v) (hvw : v ≤ w) (hw1 : w ≤ 1) :
    (w-v)/(d:ℝ) ≤ sRatioExtension d w-sRatioExtension d v ∧
    sRatioExtension d w-sRatioExtension d v ≤ 2*((d:ℝ)-1)*(w-v) := by
  have hdp : 0 < d := by omega
  obtain ⟨hm,hu,hl⟩ := rRatio_secant hdp hv0 hvw hw1
  obtain ⟨hvl,hvu⟩ := rRatio_bounds hdp hv0 (le_trans hvw hw1)
  obtain ⟨hwl,hwu⟩ := rRatio_bounds hdp (le_trans hv0 hvw) hw1
  have hL : 2/(d:ℝ) ≤ rRatio d w+rRatio d v := by
    calc
      2/(d:ℝ) = 1/(d:ℝ)+1/(d:ℝ) := by ring
      _ ≤ rRatio d w+rRatio d v := add_le_add hwl hvl
  have hU : rRatio d w+rRatio d v ≤ 2 := by linarith
  have hpos : 0 ≤ rRatio d w+rRatio d v := le_trans (by positivity) hL
  have hdif : 0 ≤ (w-v)/2 := by linarith
  have heq : sRatioExtension d w-sRatioExtension d v =
      (rRatio d w-rRatio d v)*(rRatio d w+rRatio d v) := by
    unfold sRatioExtension rRatio
    ring
  rw [heq]
  constructor
  · have H := mul_le_mul (hl hd) hL (by positivity : 0 ≤ 2/(d:ℝ)) hm
    convert H using 1; ring
  · have H := mul_le_mul hu hU hpos (le_trans hm hu)
    convert H using 1; ring

/-! ## The actual continuous divided difference, including the diagonal

Deriving a continuous two-variable extension is important: a derivative
at zero alone does not control secants at two moving positive points. -/

def rSlope (d : ℕ) (u v : ℝ) : ℝ :=
  Nat.rec 0 (fun k previous =>
    if k = 0 then 0 else
    1/(1+rRatio k v) + previous*(1-u)/((1+rRatio k v)*(1+rRatio k u))) d

def sSlope (d : ℕ) (u v : ℝ) : ℝ := (rRatio d v+rRatio d u)*rSlope d u v

theorem rSlope_succ {d : ℕ} (hd : 0 < d) (u v : ℝ) :
    rSlope (d+1) u v = 1/(1+rRatio d v) +
      rSlope d u v*(1-u)/((1+rRatio d v)*(1+rRatio d u)) := by
  simp [rSlope,Nat.ne_of_gt hd]

theorem rSlope_one (u v : ℝ) : rSlope 1 u v = 0 := by simp [rSlope]

theorem rSlope_secant {d : ℕ} (hd : 0 < d) {u v : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (v-u)*rSlope d u v = rRatio d v-rRatio d u := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hzero : d = 0
    · subst d
      simp [rSlope_one,rRatio_one]
    · have hdp : 0 < d := Nat.pos_of_ne_zero hzero
      rw [rSlope_succ hdp,rRatio_secant_succ hdp hu0 hu1 hv0 hv1,← ih hdp]
      ring

theorem sSlope_secant {d : ℕ} (hd : 0 < d) {u v : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (v-u)*sSlope d u v = sRatioExtension d v-sRatioExtension d u := by
  have h := rSlope_secant hd hu0 hu1 hv0 hv1
  calc
    (v-u)*sSlope d u v = (rRatio d v+rRatio d u)*((v-u)*rSlope d u v) := by
      unfold sSlope
      ring
    _ = _ := by
      rw [h]
      unfold rRatio sRatioExtension
      ring

theorem rRatio_zero (d : ℕ) : rRatio d 0 = 1/(d:ℝ) := by
  unfold rRatio
  rw [(evenOdd_at_zero d).1,(evenOdd_at_zero d).2]

theorem rSlope_origin {d : ℕ} (hd : 0 < d) :
    rSlope d 0 0 = ((d:ℝ)^2-1)/(3*(d:ℝ)) := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hzero : d = 0
    · subst d
      norm_num [rSlope_one]
    · have hdp : 0 < d := Nat.pos_of_ne_zero hzero
      have hD : 0 < (d:ℝ) := Nat.cast_pos.2 hdp
      have hden : 0 < 1+1/(d:ℝ) := by positivity
      have hden' : 0 < (d:ℝ)+1 := by positivity
      rw [rSlope_succ hdp,rRatio_zero,ih hdp,Nat.cast_succ]
      norm_num
      field_simp [hD.ne',hden.ne',hden'.ne']
      ring

theorem sSlope_origin {d : ℕ} (hd : 0 < d) :
    sSlope d 0 0 = 2*((d:ℝ)^2-1)/(3*(d:ℝ)^2) := by
  unfold sSlope
  rw [rRatio_zero,rSlope_origin hd]
  have hD : 0 < (d:ℝ) := Nat.cast_pos.2 hd
  field_simp [hD.ne']
  ring

theorem evenOdd_continuous (d : ℕ) : Continuous (evenPoly d) ∧ Continuous (oddPoly d) := by
  induction d with
  | zero =>
    constructor
    · convert (continuous_const : Continuous (fun _ : ℝ => (1:ℝ))) using 1
      rfl
    · convert (continuous_const : Continuous (fun _ : ℝ => (0:ℝ))) using 1
      rfl
  | succ d ih =>
    constructor
    · convert ih.1.add (continuous_id.mul ih.2) using 1
      funext v; exact evenPoly_succ d v
    · convert ih.2.add ih.1 using 1
      funext v; exact oddPoly_succ d v

theorem rRatio_continuousAt_zero {d : ℕ} (hd : 0 < d) : ContinuousAt (rRatio d) 0 := by
  have hD : 0 < (d:ℝ) := Nat.cast_pos.2 hd
  have hO : oddPoly d 0 ≠ 0 := by rw [(evenOdd_at_zero d).2]; exact hD.ne'
  convert (evenOdd_continuous d).1.continuousAt.div (evenOdd_continuous d).2.continuousAt hO using 1
  rfl

theorem rSlope_continuousAt_origin {d : ℕ} (hd : 0 < d) :
    ContinuousAt (fun p : ℝ×ℝ => rSlope d p.1 p.2) (0,0) := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hzero : d = 0
    · subst d
      have heq : (fun p : ℝ×ℝ => rSlope 1 p.1 p.2) = (fun _ => (0:ℝ)) := by funext p; exact rSlope_one p.1 p.2
      rw [heq]
      exact continuous_const.continuousAt
    · have hdp : 0 < d := Nat.pos_of_ne_zero hzero
      have hR := rRatio_continuousAt_zero hdp
      have hRu : ContinuousAt (fun p : ℝ×ℝ => rRatio d p.1) (0,0) :=
        hR.comp_of_eq (continuous_fst.continuousAt : ContinuousAt (Prod.fst : ℝ×ℝ → ℝ) (0,0)) rfl
      have hRv : ContinuousAt (fun p : ℝ×ℝ => rRatio d p.2) (0,0) :=
        hR.comp_of_eq (continuous_snd.continuousAt : ContinuousAt (Prod.snd : ℝ×ℝ → ℝ) (0,0)) rfl
      have hc : ContinuousAt (fun _ : ℝ×ℝ => (1:ℝ)) (0,0) := continuous_const.continuousAt
      have hA := hc.add hRv
      have hB := hc.add hRu
      have hC := hc.sub (continuous_fst.continuousAt : ContinuousAt (Prod.fst : ℝ×ℝ → ℝ) (0,0))
      have hD : 0 < (d:ℝ) := Nat.cast_pos.2 hdp
      have hz : 0 < 1+rRatio d 0 := by rw [rRatio_zero]; positivity
      have hAz : ((fun _ : ℝ×ℝ => (1:ℝ)) + (fun p : ℝ×ℝ => rRatio d p.2)) (0,0) ≠ 0 := by
        change 1+rRatio d 0 ≠ 0
        exact hz.ne'
      have hABz : (((fun _ : ℝ×ℝ => (1:ℝ)) + (fun p : ℝ×ℝ => rRatio d p.2))*
          ((fun _ : ℝ×ℝ => (1:ℝ)) + (fun p : ℝ×ℝ => rRatio d p.1))) (0,0) ≠ 0 := by
        change (1+rRatio d 0)*(1+rRatio d 0) ≠ 0
        exact (mul_pos hz hz).ne'
      have H := (hc.div hA hAz).add (((ih hdp).mul hC).div (hA.mul hB) hABz)
      convert H using 1
      funext p
      exact rSlope_succ hdp p.1 p.2

theorem sSlope_continuousAt_origin {d : ℕ} (hd : 0 < d) :
    ContinuousAt (fun p : ℝ×ℝ => sSlope d p.1 p.2) (0,0) := by
  have hR := rRatio_continuousAt_zero hd
  have hRu : ContinuousAt (fun p : ℝ×ℝ => rRatio d p.1) (0,0) :=
    hR.comp_of_eq (continuous_fst.continuousAt : ContinuousAt (Prod.fst : ℝ×ℝ → ℝ) (0,0)) rfl
  have hRv : ContinuousAt (fun p : ℝ×ℝ => rRatio d p.2) (0,0) :=
    hR.comp_of_eq (continuous_snd.continuousAt : ContinuousAt (Prod.snd : ℝ×ℝ → ℝ) (0,0)) rfl
  convert (hRv.add hRu).mul (rSlope_continuousAt_origin hd) using 1
  rfl

/-- Uniform local limit of true two-point divided differences even as
the two arguments approach each other arbitrarily closely. -/
theorem sRatio_secant_neutral_limit {d : ℕ} (hd : 0 < d) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → v < δ →
      |(sRatioExtension d v-sRatioExtension d u)/(v-u)-2*((d:ℝ)^2-1)/(3*(d:ℝ)^2)| < ε := by
  obtain ⟨δ,hδ,H⟩ := Metric.continuousAt_iff.mp (sSlope_continuousAt_origin hd) ε hε
  refine ⟨δ,hδ,?_⟩
  intro u v hu huv hv1 hvδ
  have hv : 0 < v := lt_of_le_of_lt hu huv
  have hdist : dist (u,v) ((0,0):ℝ×ℝ) < δ := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    simp only [sub_zero,abs_of_nonneg hu,abs_of_nonneg hv.le,max_lt_iff]
    exact ⟨lt_trans huv hvδ,hvδ⟩
  have h := H hdist
  rw [Real.dist_eq,sSlope_origin hd] at h
  have heq : (sRatioExtension d v-sRatioExtension d u)/(v-u) = sSlope d u v := by
    apply (div_eq_iff (sub_ne_zero.2 huv.ne')).2
    linarith only [sSlope_secant hd hu (le_trans huv.le hv1) hv.le hv1]
  rw [heq]
  exact h

def neutralDrift (d : ℕ) (u v : ℝ) : ℝ := sSlope d u v/sRatioExtension d u

theorem neutralDrift_origin {d : ℕ} (hd : 0 < d) :
    neutralDrift d 0 0 = 2*((d:ℝ)^2-1)/3 := by
  unfold neutralDrift
  rw [sSlope_origin hd,sRatioExtension_zero]
  have hD : 0 < (d:ℝ) := Nat.cast_pos.2 hd
  field_simp [hD.ne']

theorem sRatioExtension_continuousAt_zero {d : ℕ} (hd : 0 < d) :
    ContinuousAt (sRatioExtension d) 0 := by
  convert (rRatio_continuousAt_zero hd).pow 2 using 1
  rfl

theorem neutralDrift_continuousAt_origin {d : ℕ} (hd : 0 < d) :
    ContinuousAt (fun p : ℝ×ℝ => neutralDrift d p.1 p.2) (0,0) := by
  have hS := sRatioExtension_continuousAt_zero hd
  have hSu : ContinuousAt (fun p : ℝ×ℝ => sRatioExtension d p.1) (0,0) :=
    hS.comp_of_eq (continuous_fst.continuousAt : ContinuousAt (Prod.fst : ℝ×ℝ → ℝ) (0,0)) rfl
  have hD : 0 < (d:ℝ) := Nat.cast_pos.2 hd
  have hz : (fun p : ℝ×ℝ => sRatioExtension d p.1) (0,0) ≠ 0 := by
    change sRatioExtension d 0 ≠ 0
    rw [sRatioExtension_zero]
    positivity
  convert (sSlope_continuousAt_origin hd).div hSu hz using 1
  rfl

theorem neutralDrift_uniform_limit {d : ℕ} (hd : 0 < d) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u < δ → v < δ →
      |neutralDrift d u v-2*((d:ℝ)^2-1)/3| < ε := by
  obtain ⟨δ,hδ,H⟩ := Metric.continuousAt_iff.mp (neutralDrift_continuousAt_origin hd) ε hε
  refine ⟨δ,hδ,?_⟩
  intro u v hu hv huδ hvδ
  have hdist : dist (u,v) ((0,0):ℝ×ℝ) < δ := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    simp only [sub_zero,abs_of_nonneg hu,abs_of_nonneg hv,max_lt_iff]
    exact ⟨huδ,hvδ⟩
  have h := H hdist
  rw [Real.dist_eq,neutralDrift_origin hd] at h
  exact h

/-! ## Exact fixed point multiplier and critical value -/

theorem mobius_zero (t : ℝ) : mobius t 0 = t := by
  simp [mobius]

theorem mobius_self (t : ℝ) : mobius t t = 0 := by
  simp [mobius]

theorem returnMap_zero (d : ℕ) (t : ℝ) : returnMap d t 0 = 0 := by
  simp [returnMap, mobius_zero, mobius_self]

theorem returnMap_criticalValue (d : ℕ) (t : ℝ) (hd : 0 < d) :
    returnMap d t t = t^d := by
  simp [returnMap, mobius_self, zero_pow (Nat.ne_of_gt hd), mobius_zero]

theorem mobius_hasDerivAt (t y : ℝ) (hden : 1-t*y ≠ 0) :
    HasDerivAt (mobius t) ((t^2-1)/(1-t*y)^2) y := by
  have hId : HasDerivAt (fun x : ℝ => x) 1 y := hasDerivAt_id y
  have hn : HasDerivAt (fun x : ℝ => t-x) (-1) y := by
    simpa only [Pi.sub_def, zero_sub] using (hasDerivAt_const y t).sub hId
  have hd : HasDerivAt (fun x : ℝ => 1-t*x) (-t) y := by
    simpa only [Pi.sub_def, mul_one, zero_sub] using (hasDerivAt_const y (1:ℝ)).sub (hId.const_mul t)
  have H := hn.div hd hden
  convert H using 1
  · rfl
  · ring

/-- Exact multiplier at the normalized attracting fixed point. -/
theorem returnMap_hasDerivAt_zero {d : ℕ} {t : ℝ} (hd : 0 < d)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasDerivAt (returnMap d t)
      ((d : ℝ)*t^(d-1)*(1-t^2)/(1-(t^d)^2)) 0 := by
  have htD := critical_power_lt_one hd ht0 ht1
  have hD0 : 0 ≤ t^d := pow_nonneg ht0 _
  have hD2 : (t^d)^2 < 1 := by
    simpa using pow_lt_pow_left₀ htD hD0 (by norm_num : (2:ℕ) ≠ 0)
  have hA0 : HasDerivAt (mobius t) (t^2-1) 0 := by
    simpa using mobius_hasDerivAt t 0 (by simp)
  have hInner : HasDerivAt (fun x : ℝ => (mobius t x)^d)
      ((d : ℝ)*t^(d-1)*(t^2-1)) 0 := by
    simpa only [Pi.pow_def, mobius_zero] using hA0.pow d
  have hden : 1-t^d*(mobius t 0)^d ≠ 0 := by
    rw [mobius_zero, ← pow_two]
    linarith
  have H := (mobius_hasDerivAt (t^d) ((mobius t 0)^d) hden).comp 0 hInner
  convert H using 1
  · rfl
  · rw [mobius_zero, ← pow_two]
    have hn : 1-(t^d)^2 ≠ 0 := by linarith
    field_simp [hn]
    ring

theorem returnMap_deriv_zero {d : ℕ} {t : ℝ} (hd : 0 < d)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    deriv (returnMap d t) 0 = (d : ℝ)*t^(d-1)*(1-t^2)/(1-(t^d)^2) :=
  (returnMap_hasDerivAt_zero hd ht0 ht1).deriv

/-- The physical critical point of the return model really has derivative
zero for every degree at least two; it is not just a point with a prescribed
coordinate. -/
theorem returnMap_hasDerivAt_critical {d : ℕ} {t : ℝ} (hd : 2 ≤ d)
    (ht0 : 0 ≤ t) (ht1 : t < 1) : HasDerivAt (returnMap d t) 0 t := by
  have ht2 : t^2 < 1 := by
    simpa using pow_lt_pow_left₀ ht1 ht0 (by norm_num : (2:ℕ) ≠ 0)
  have hden : 1-t*t ≠ 0 := by rw [← pow_two]; linarith
  have hA := mobius_hasDerivAt t t hden
  have hInner : HasDerivAt (fun x : ℝ => (mobius t x)^d) 0 t := by
    have h := hA.pow d
    simpa only [Pi.pow_def, mobius_self, zero_pow (show d-1 ≠ 0 by omega),
      mul_zero, zero_mul] using h
  have hden' : 1-t^d*(mobius t t)^d ≠ 0 := by
    simp [mobius_self, zero_pow (show d ≠ 0 by omega)]
  have H := (mobius_hasDerivAt (t^d) ((mobius t t)^d) hden').comp t hInner
  convert H using 1
  · rfl
  · simp

/-! ## Actual critical-orbit growth, uniform in the degree-sensitive scale -/

theorem recipSquare_le_one {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    recipSquare y ≤ 1 := by
  by_cases h : y = 0
  · subst y
    simp [recipSquare,cayley]
  · exact le_of_lt (recipSquare_lt_one (lt_of_le_of_ne hy0 (Ne.symm h)) hy1)

theorem sRatioExtension_bounds {d : ℕ} (hd : 0 < d) {v : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    1/(d:ℝ)^2 ≤ sRatioExtension d v ∧ sRatioExtension d v ≤ 1 := by
  obtain ⟨hL,hU⟩ := rRatio_bounds hd hv0 hv1
  have h0 : 0 ≤ 1/(d:ℝ) := by positivity
  have hP : 0 ≤ rRatio d v := le_trans h0 hL
  change 1/(d:ℝ)^2 ≤ (rRatio d v)^2 ∧ (rRatio d v)^2 ≤ 1
  constructor
  · simpa [div_pow] using pow_le_pow_left₀ h0 hL 2
  · simpa using pow_le_pow_left₀ hP hU 2

/-- A pointwise lower and upper increment bound for the actual return
map in the critical coordinate. It is derived from the exact recurrence
and the proven global degree-d secants, not assumed for the orbit. -/
theorem returnMap_recipSquare_step_bounds {d : ℕ} {t y : ℝ} (hd : 2 ≤ d)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hy0 : 0 ≤ y) (hy : y ≤ t) :
    (sigma t)^2*(1-recipSquare y)/(d:ℝ) ≤ recipSquare (returnMap d t y)-recipSquare y ∧
    recipSquare (returnMap d t y)-recipSquare y ≤
      2*(d:ℝ)^2*((d:ℝ)-1)*(sigma t)^2*(1-recipSquare y) := by
  have hdp : 0 < d := by omega
  have hD : 0 < (d:ℝ) := Nat.cast_pos.2 hdp
  by_cases hyz : y = 0
  · subst y
    simp [recipSquare,cayley,returnMap_zero]
  · have hyp : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hyz)
    have hy1 := lt_of_le_of_lt hy ht1
    have hr := recipSquare_pos hy0 hy1
    have hr1 := recipSquare_lt_one hyp hy1
    have hs := sigma_pos ht0 ht1
    have hv0 : 0 < (sigma t)^2 := pow_pos hs _
    have hv1 : (sigma t)^2 < (sigma t)^2/recipSquare y := by
      apply (lt_div_iff₀ hr).2
      nlinarith [mul_pos hv0 (sub_pos.2 hr1)]
    have hv2 : (sigma t)^2/recipSquare y ≤ 1 := by
      have heq : (sigma t)^2/recipSquare y=(sigma t*cayley y)^2 := by
        unfold recipSquare
        have hu := cayley_pos hy0 hy1
        field_simp
      rw [heq]
      simpa using pow_le_pow_left₀ (mul_nonneg hs.le (cayley_pos hy0 hy1).le)
        (sigma_cayley_le_one ht0 ht1 hy0 hy) 2
    have hs1 := le_trans hv1.le hv2
    let a := (sigma t)^2
    let b := (sigma t)^2/recipSquare y
    let S := sRatioExtension d
    have ha : 0 < a := hv0
    have hab : a < b := hv1
    have hb : 0 < b := lt_trans ha hab
    have hb1 : b ≤ 1 := hv2
    have hdiff : 0 < b-a := sub_pos.2 hab
    obtain ⟨hSL,hSU⟩ := sRatioExtension_bounds hdp ha.le (le_trans hab.le hb1)
    have hSpos : 0 < S a := lt_of_lt_of_le (by positivity) hSL
    obtain ⟨hsecL,hsecU⟩ := sRatioExtension_secant hd ha.le hab.le hb1
    have hsecL' : 1/(d:ℝ) ≤ (S b-S a)/(b-a) := by
      apply (le_div_iff₀ hdiff).2
      convert hsecL using 1
      ring
    have hsecU' : (S b-S a)/(b-a) ≤ 2*((d:ℝ)-1) :=
      (div_le_iff₀ hdiff).2 hsecU
    have hsecpos : 0 ≤ (S b-S a)/(b-a) := le_trans (by positivity) hsecL'
    have hfac : 0 ≤ (sigma t)^2*(1-recipSquare y) := by positivity
    rw [returnMap_recipSquare_increment hdp ht0 ht1 hyp hy,
        sRatio_eq_extension hdp hb,sRatio_eq_extension hdp ha]
    change _ ≤ (sigma t)^2*(1-recipSquare y)*((S b-S a)/(b-a))/S a ∧
      (sigma t)^2*(1-recipSquare y)*((S b-S a)/(b-a))/S a ≤ _
    constructor
    · apply (le_div_iff₀ hSpos).2
      have hfirst : (sigma t)^2*(1-recipSquare y)/(d:ℝ)*S a ≤
          (sigma t)^2*(1-recipSquare y)/(d:ℝ) := by
        nlinarith [mul_nonneg (div_nonneg hfac hD.le) (sub_nonneg.2 hSU)]
      have hsimp : (sigma t)^2*(1-recipSquare y)/(d:ℝ) =
          (sigma t)^2*(1-recipSquare y)*(1/(d:ℝ)) := by ring
      rw [hsimp] at hfirst
      rw [hsimp]
      exact le_trans (by simpa [← hsimp] using hfirst)
        (mul_le_mul_of_nonneg_left hsecL' hfac)
    · apply (div_le_iff₀ hSpos).2
      calc
        (sigma t)^2*(1-recipSquare y)*((S b-S a)/(b-a)) ≤
            (sigma t)^2*(1-recipSquare y)*(2*((d:ℝ)-1)) :=
          mul_le_mul_of_nonneg_left hsecU' hfac
        _ = (2*(d:ℝ)^2*((d:ℝ)-1)*(sigma t)^2*(1-recipSquare y))*(1/(d:ℝ)^2) := by
          field_simp
        _ ≤ (2*(d:ℝ)^2*((d:ℝ)-1)*(sigma t)^2*(1-recipSquare y))*S a := by
          apply mul_le_mul_of_nonneg_left hSL
          have hdd : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
          positivity

/-- Exact neutral-drift factor of the concrete map, with a continuous
two-point coefficient even when the two arguments coincide. -/
theorem returnMap_Q_exact {d : ℕ} {t y : ℝ} (hd : 0 < d)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hy0 : 0 ≤ y) (hy : y ≤ t) :
    1-recipSquare (returnMap d t y) = (1-recipSquare y)*
      (1-(sigma t)^2*neutralDrift d ((sigma t)^2) ((sigma t)^2/recipSquare y)) := by
  by_cases hyz : y = 0
  · subst y
    simp [recipSquare,cayley,returnMap_zero]
  · have hyp : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hyz)
    have hy1 := lt_of_le_of_lt hy ht1
    have hr := recipSquare_pos hy0 hy1
    have hr1 := recipSquare_lt_one hyp hy1
    have hs := sigma_pos ht0 ht1
    let u := (sigma t)^2
    let v := (sigma t)^2/recipSquare y
    have hu : 0 < u := pow_pos hs _
    have huv : u < v := by
      change (sigma t)^2 < (sigma t)^2/recipSquare y
      apply (lt_div_iff₀ hr).2
      nlinarith [mul_pos hu (sub_pos.2 hr1)]
    have hv : 0 < v := lt_trans hu huv
    have hv1 : v ≤ 1 := by
      have heq : v = (sigma t*cayley y)^2 := by
        unfold v recipSquare
        have hyc := cayley_pos hy0 hy1
        field_simp
      rw [heq]
      simpa using pow_le_pow_left₀ (mul_nonneg hs.le (cayley_pos hy0 hy1).le)
        (sigma_cayley_le_one ht0 ht1 hy0 hy) 2
    have hstep := returnMap_recipSquare_increment hd ht0 ht1 hyp hy
    rw [sRatio_eq_extension hd hv,sRatio_eq_extension hd hu] at hstep
    have hsec := sSlope_secant hd hu.le (le_trans huv.le hv1) hv.le hv1
    have heq : (sRatioExtension d v-sRatioExtension d u)/(v-u) = sSlope d u v := by
      apply (div_eq_iff (sub_ne_zero.2 huv.ne')).2
      linarith only [hsec]
    change recipSquare (returnMap d t y)-recipSquare y =
      u*(1-recipSquare y)*((sRatioExtension d v-sRatioExtension d u)/(v-u))/sRatioExtension d u at hstep
    rw [heq] at hstep
    change 1-recipSquare (returnMap d t y) = (1-recipSquare y)*(1-u*neutralDrift d u v)
    unfold neutralDrift
    rw [show (1-recipSquare y)*(1-u*(sSlope d u v/sRatioExtension d u)) =
      1-recipSquare y-u*(1-recipSquare y)*sSlope d u v/sRatioExtension d u by ring]
    linarith only [hstep]

def criticalOrbit (d : ℕ) (t : ℝ) : ℕ → ℝ
  | 0 => t
  | k+1 => returnMap d t (criticalOrbit d t k)

theorem criticalOrbit_range {d : ℕ} {t : ℝ} (hd : 0 < d)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (k : ℕ) :
    0 ≤ criticalOrbit d t k ∧ criticalOrbit d t k ≤ t := by
  induction k with
  | zero => simp [criticalOrbit,ht0]
  | succ k ih =>
    obtain ⟨h0,h1⟩ := returnMap_range hd ht0 ht1 ih.1 ih.2
    have hpow : t^d ≤ t := by
      simpa using pow_le_pow_of_le_one ht0 ht1.le (show 1 ≤ d by omega)
    exact ⟨h0,le_trans h1 hpow⟩

/-- Geometric majorant for `Q_j=1-r_j` of the actual critical orbit.
In particular the squared reciprocal orbit reaches macroscopic size in
O_d(σ⁻²) steps. -/
theorem criticalOrbit_Q_upper {d : ℕ} {t : ℝ} (hd : 2 ≤ d)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (k : ℕ) :
    1-recipSquare (criticalOrbit d t k) ≤
      (1-(sigma t)^2/(d:ℝ))^k*(1-(sigma t)^2) := by
  have hdp : 0 < d := by omega
  have hD : 0 < (d:ℝ) := Nat.cast_pos.2 hdp
  have hDs : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast (show 1≤d by omega)
  have hs := sigma_pos ht0 ht1
  have hs1 := sigma_le_one ht0 ht1
  have hs2 : (sigma t)^2 ≤ 1 := by simpa using pow_le_pow_left₀ hs.le hs1 2
  have hfac : 0 ≤ 1-(sigma t)^2/(d:ℝ) := by
    apply sub_nonneg.2
    apply (div_le_iff₀ hD).2
    linarith
  induction k with
  | zero =>
    simp [criticalOrbit,critical_recipSquare ht0 ht1]
  | succ k ih =>
    obtain ⟨hy0,hy1⟩ := criticalOrbit_range hdp ht0 ht1 k
    have hstep := (returnMap_recipSquare_step_bounds hd ht0 ht1 hy0 hy1).1
    calc
      1-recipSquare (criticalOrbit d t (k+1)) ≤
          (1-(sigma t)^2/(d:ℝ))*(1-recipSquare (criticalOrbit d t k)) := by
        simp only [criticalOrbit]
        have hEq : (1-(sigma t)^2/(d:ℝ))*(1-recipSquare (criticalOrbit d t k)) =
            (1-recipSquare (criticalOrbit d t k))-
              (sigma t)^2*(1-recipSquare (criticalOrbit d t k))/(d:ℝ) := by ring
        rw [hEq]
        linarith only [hstep]
      _ ≤ (1-(sigma t)^2/(d:ℝ))*((1-(sigma t)^2/(d:ℝ))^k*(1-(sigma t)^2)) :=
        mul_le_mul_of_nonneg_left ih hfac
      _ = _ := by rw [pow_succ]; ring

/-- Matching geometric minorant, in an explicit neighborhood of the
neutral scale. Together with the upper bound this controls the nonlinear
critical orbit for arbitrary iteration counts, not just finite test cases. -/
theorem criticalOrbit_Q_lower {d : ℕ} {t : ℝ} (hd : 2 ≤ d)
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hsmall : 2*(d:ℝ)^2*((d:ℝ)-1)*(sigma t)^2 ≤ 1) (k : ℕ) :
    (1-2*(d:ℝ)^2*((d:ℝ)-1)*(sigma t)^2)^k*(1-(sigma t)^2) ≤
      1-recipSquare (criticalOrbit d t k) := by
  have hdp : 0 < d := by omega
  have hfac : 0 ≤ 1-2*(d:ℝ)^2*((d:ℝ)-1)*(sigma t)^2 := sub_nonneg.2 hsmall
  induction k with
  | zero => simp [criticalOrbit,critical_recipSquare ht0 ht1]
  | succ k ih =>
    obtain ⟨hy0,hy1⟩ := criticalOrbit_range hdp ht0 ht1 k
    have hstep := (returnMap_recipSquare_step_bounds hd ht0 ht1 hy0 hy1).2
    calc
      (1-2*(d:ℝ)^2*((d:ℝ)-1)*(sigma t)^2)^(k+1)*(1-(sigma t)^2) =
          (1-2*(d:ℝ)^2*((d:ℝ)-1)*(sigma t)^2)*
            ((1-2*(d:ℝ)^2*((d:ℝ)-1)*(sigma t)^2)^k*(1-(sigma t)^2)) := by
        rw [pow_succ]
        ring
      _ ≤ (1-2*(d:ℝ)^2*((d:ℝ)-1)*(sigma t)^2)*(1-recipSquare (criticalOrbit d t k)) :=
        mul_le_mul_of_nonneg_left ih hfac
      _ ≤ 1-recipSquare (criticalOrbit d t (k+1)) := by
        simp only [criticalOrbit]
        have heq : (1-2*(d:ℝ)^2*((d:ℝ)-1)*(sigma t)^2)*(1-recipSquare (criticalOrbit d t k)) =
          1-recipSquare (criticalOrbit d t k)-
            2*(d:ℝ)^2*((d:ℝ)-1)*(sigma t)^2*(1-recipSquare (criticalOrbit d t k)) := by ring
        rw [heq]
        linarith only [hstep]

private theorem geometric_reciprocal_bound {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (k : ℕ) : (1-x)^k*(1+(k:ℝ)*x) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hK : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
    have hfac : (1-x)*(1+((k:ℝ)+1)*x) ≤ 1+(k:ℝ)*x := by
      nlinarith [mul_nonneg hK (sq_nonneg x)]
    rw [Nat.cast_succ,pow_succ,mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left hfac (pow_nonneg (sub_nonneg.2 hx1) _)) ih

/-- A lower bound approaching a positive constant on the scaled time
axis. It is useful to control the actual moving argument σ²/r_j. -/
theorem criticalOrbit_r_lower_rational {d : ℕ} {t : ℝ} (hd : 2 ≤ d)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (k : ℕ) :
    ((k:ℝ)*((sigma t)^2/(d:ℝ)))/(1+(k:ℝ)*((sigma t)^2/(d:ℝ))) ≤
      recipSquare (criticalOrbit d t k) := by
  have hdp : 0 < d := by omega
  have hD : 0 < (d:ℝ) := Nat.cast_pos.2 hdp
  have hD1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hs := sigma_pos ht0 ht1
  have hs1 := sigma_le_one ht0 ht1
  have hs2 : (sigma t)^2 ≤ 1 := by simpa using pow_le_pow_left₀ hs.le hs1 2
  let x := (sigma t)^2/(d:ℝ)
  have hx0 : 0 ≤ x := by unfold x; positivity
  have hx1 : x ≤ 1 := by unfold x; apply (div_le_iff₀ hD).2; linarith
  have hp := geometric_reciprocal_bound hx0 hx1 k
  have hden : 0 < 1+(k:ℝ)*x := by positivity
  have hp' := (le_div_iff₀ hden).2 hp
  have hQ := criticalOrbit_Q_upper hd ht0 ht1 k
  change 1-recipSquare (criticalOrbit d t k) ≤ (1-x)^k*(1-(sigma t)^2) at hQ
  have hQ' : 1-recipSquare (criticalOrbit d t k) ≤ (1-x)^k := by
    have hmul := mul_le_mul_of_nonneg_left (show 1-(sigma t)^2 ≤ 1 by nlinarith) (pow_nonneg (sub_nonneg.2 hx1) k)
    exact le_trans hQ (by simpa using hmul)
  change ((k:ℝ)*x)/(1+(k:ℝ)*x) ≤ recipSquare (criticalOrbit d t k)
  have heq : ((k:ℝ)*x)/(1+(k:ℝ)*x) = 1-1/(1+(k:ℝ)*x) := by field_simp; ring
  rw [heq]
  linarith only [hQ',hp']

def criticalQ (d : ℕ) (t : ℝ) (k : ℕ) : ℝ := 1-recipSquare (criticalOrbit d t k)

def driftRate (d : ℕ) : ℝ := 2*((d:ℝ)^2-1)/3

def driftBound (d : ℕ) : ℝ := 2*(d:ℝ)^2*((d:ℝ)-1)

theorem driftRate_nonneg {d : ℕ} (hd : 2 ≤ d) : 0 ≤ driftRate d := by
  have hD : (2:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  unfold driftRate
  nlinarith

theorem driftBound_nonneg {d : ℕ} (hd : 2 ≤ d) : 0 ≤ driftBound d := by
  have hD : (2:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hsub : 0 ≤ (d:ℝ)-1 := by linarith
  unfold driftBound
  positivity

theorem criticalQ_bounds {d : ℕ} {t : ℝ} (hd : 0 < d)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (k : ℕ) : 0 ≤ criticalQ d t k ∧ criticalQ d t k ≤ 1 := by
  obtain ⟨h0,h1⟩ := criticalOrbit_range hd ht0 ht1 k
  have hr0 := recipSquare_pos h0 (lt_of_le_of_lt h1 ht1)
  have hr1 := recipSquare_le_one h0 (lt_of_le_of_lt h1 ht1)
  unfold criticalQ
  constructor <;> linarith

theorem criticalQ_euler_error_global {d : ℕ} {t : ℝ} (hd : 2 ≤ d)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (k : ℕ) :
    |criticalQ d t (k+1)-(1-driftRate d*(sigma t)^2)*criticalQ d t k| ≤
      (driftBound d+driftRate d)*(sigma t)^2 := by
  have hdp : 0 < d := by omega
  obtain ⟨hy0,hy1⟩ := criticalOrbit_range hdp ht0 ht1 k
  obtain ⟨hl,hu⟩ := returnMap_recipSquare_step_bounds hd ht0 ht1 hy0 hy1
  have hQ := criticalQ_bounds hdp ht0 ht1 k
  have hB : 0 ≤ driftBound d := driftBound_nonneg hd
  have hc : 0 ≤ driftRate d := driftRate_nonneg hd
  have hqdiff0 : 0 ≤ criticalQ d t k-criticalQ d t (k+1) := by
    have hll : 0 ≤ (sigma t)^2*(1-recipSquare (criticalOrbit d t k))/(d:ℝ) := by
      have hQ0 := hQ.1
      unfold criticalQ at hQ0
      positivity
    unfold criticalQ
    simp only [criticalOrbit]
    linarith [le_trans hll hl]
  have hqdiff1 : criticalQ d t k-criticalQ d t (k+1) ≤ driftBound d*(sigma t)^2 := by
    have he : criticalQ d t k-criticalQ d t (k+1) ≤ driftBound d*(sigma t)^2*criticalQ d t k := by
      unfold criticalQ driftBound
      simp only [criticalOrbit]
      linarith only [hu]
    exact le_trans he (by simpa using mul_le_mul_of_nonneg_left hQ.2 (mul_nonneg hB (sq_nonneg _)))
  have h1 := mul_le_mul_of_nonneg_left hQ.2 (mul_nonneg hc (sq_nonneg (sigma t)))
  have h0 : 0 ≤ driftRate d*(sigma t)^2*criticalQ d t k := mul_nonneg (mul_nonneg hc (sq_nonneg _)) hQ.1
  rw [abs_le]
  constructor <;> nlinarith only [hqdiff0,hqdiff1,h1,h0,hc,hB,sq_nonneg (sigma t)]

theorem criticalQ_euler_error_local {d : ℕ} {t : ℝ} (hd : 2 ≤ d)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (k : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hlocal : |neutralDrift d ((sigma t)^2) ((sigma t)^2/recipSquare (criticalOrbit d t k))-
       driftRate d| < ε) :
    |criticalQ d t (k+1)-(1-driftRate d*(sigma t)^2)*criticalQ d t k| ≤
      ε*(sigma t)^2 := by
  have hdp : 0 < d := by omega
  obtain ⟨hy0,hy1⟩ := criticalOrbit_range hdp ht0 ht1 k
  have he := returnMap_Q_exact hdp ht0 ht1 hy0 hy1
  have hQ := criticalQ_bounds hdp ht0 ht1 k
  have he' : criticalQ d t (k+1) = criticalQ d t k *
      (1-(sigma t)^2*neutralDrift d ((sigma t)^2) ((sigma t)^2/recipSquare (criticalOrbit d t k))) := he
  rw [he']
  have heq : criticalQ d t k*(1-(sigma t)^2*neutralDrift d ((sigma t)^2) ((sigma t)^2/recipSquare (criticalOrbit d t k)))-
      (1-driftRate d*(sigma t)^2)*criticalQ d t k =
      (sigma t)^2*criticalQ d t k*(driftRate d-neutralDrift d ((sigma t)^2) ((sigma t)^2/recipSquare (criticalOrbit d t k))) := by ring
  rw [heq,abs_mul,abs_of_nonneg (mul_nonneg (sq_nonneg (sigma t)) hQ.1),abs_sub_comm]
  calc
    _ ≤ (sigma t)^2*criticalQ d t k*ε := mul_le_mul_of_nonneg_left hlocal.le (mul_nonneg (sq_nonneg _) hQ.1)
    _ ≤ ε*(sigma t)^2 := by nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (sigma t)) hε.le) (sub_nonneg.2 hQ.2)]

private theorem criticalQ_euler_error_split {d : ℕ} {t ε : ℝ} (hd : 2 ≤ d)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hε : 0 < ε) (m : ℕ)
    (hsmall : driftRate d*(sigma t)^2 ≤ 1)
    (hlate : ∀ j : ℕ, m ≤ j →
      |neutralDrift d ((sigma t)^2) ((sigma t)^2/recipSquare (criticalOrbit d t j))-driftRate d| < ε)
    (k : ℕ) :
    |criticalQ d t k-(1-driftRate d*(sigma t)^2)^k*criticalQ d t 0| ≤
      (driftBound d+driftRate d)*(sigma t)^2*(min k m : ℕ)+ε*(sigma t)^2*(k:ℝ) := by
  let b := (sigma t)^2
  let c := driftRate d
  let C := driftBound d+c
  let A := 1-c*b
  have hb : 0 ≤ b := sq_nonneg _
  have hc : 0 ≤ c := driftRate_nonneg hd
  have hC : 0 ≤ C := add_nonneg (driftBound_nonneg hd) hc
  have hA0 : 0 ≤ A := sub_nonneg.2 hsmall
  have hA1 : A ≤ 1 := by unfold A; linarith [mul_nonneg hc hb]
  change |criticalQ d t k-A^k*criticalQ d t 0| ≤ C*b*(min k m : ℕ)+ε*b*(k:ℝ)
  induction k with
  | zero => simp
  | succ k ih =>
    have htel : |criticalQ d t (k+1)-A^(k+1)*criticalQ d t 0| ≤
        |criticalQ d t (k+1)-A*criticalQ d t k|+|criticalQ d t k-A^k*criticalQ d t 0| := by
      have h := abs_sub_le (criticalQ d t (k+1)) (A*criticalQ d t k) (A^(k+1)*criticalQ d t 0)
      have heq : A*criticalQ d t k-A^(k+1)*criticalQ d t 0 = A*(criticalQ d t k-A^k*criticalQ d t 0) := by rw [pow_succ]; ring
      rw [heq,abs_mul,abs_of_nonneg hA0] at h
      have hm : A*|criticalQ d t k-A^k*criticalQ d t 0| ≤ |criticalQ d t k-A^k*criticalQ d t 0| := by
        simpa using mul_le_mul_of_nonneg_right hA1 (abs_nonneg (criticalQ d t k-A^k*criticalQ d t 0))
      exact le_trans h (add_le_add (le_refl _) hm)
    by_cases hk : k < m
    · have hstep := criticalQ_euler_error_global hd ht0 ht1 k
      change |criticalQ d t (k+1)-A*criticalQ d t k| ≤ C*b at hstep
      rw [Nat.min_eq_left hk.le] at ih
      rw [Nat.min_eq_left (Nat.succ_le_of_lt hk),Nat.cast_succ]
      nlinarith only [htel,hstep,ih,mul_nonneg hε.le hb]
    · have hmk : m ≤ k := by omega
      have hstep := criticalQ_euler_error_local hd ht0 ht1 k hε (hlate k hmk)
      change |criticalQ d t (k+1)-A*criticalQ d t k| ≤ ε*b at hstep
      rw [Nat.min_eq_right hmk] at ih
      rw [Nat.min_eq_right (show m ≤ k+1 by omega),Nat.cast_succ]
      nlinarith only [htel,hstep,ih]

/-- The actual orbit and the geometric Euler model have uniformly small
error on every bounded interval of scaled time `k σ²`. -/
theorem criticalQ_geometric_neutral_limit {d : ℕ} (hd : 2 ≤ d) (K ε : ℝ)
    (hK : 0 < K) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t < 1 → (sigma t)^2 < δ → ∀ k : ℕ,
      (k:ℝ)*(sigma t)^2 ≤ K →
      |criticalQ d t k-(1-driftRate d*(sigma t)^2)^k*criticalQ d t 0| < ε := by
  have hdp : 0 < d := by omega
  have hD : 0 < (d:ℝ) := Nat.cast_pos.2 hdp
  let c := driftRate d
  let C := driftBound d+c
  have hc : 0 ≤ c := driftRate_nonneg hd
  have hC : 0 ≤ C := add_nonneg (driftBound_nonneg hd) hc
  let η := ε/(4*(C+1))
  have hη : 0 < η := by unfold η; positivity
  let ε' := ε/(4*(K+1))
  have hε' : 0 < ε' := by unfold ε'; positivity
  obtain ⟨δ0,hδ0,H⟩ := neutralDrift_uniform_limit hdp ε' hε'
  let ρ := η/((d:ℝ)+η)
  have hρ : 0 < ρ := by unfold ρ; positivity
  let δ := min η (min (1/(c+1)) (min δ0 (δ0*ρ)))
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,?_⟩
  intro t ht0 ht1 hsmall k hk
  let b := (sigma t)^2
  have hb : 0 < b := pow_pos (sigma_pos ht0 ht1) _
  change b < δ at hsmall
  change (k:ℝ)*b ≤ K at hk
  have hbη : b < η := lt_of_lt_of_le hsmall (min_le_left _ _)
  have hb' : b < min (1/(c+1)) (min δ0 (δ0*ρ)) := lt_of_lt_of_le hsmall (min_le_right _ _)
  have hbc : b < 1/(c+1) := lt_of_lt_of_le hb' (min_le_left _ _)
  have hb'' : b < min δ0 (δ0*ρ) := lt_of_lt_of_le hb' (min_le_right _ _)
  have hbδ0 : b < δ0 := lt_of_lt_of_le hb'' (min_le_left _ _)
  have hbρ : b < δ0*ρ := lt_of_lt_of_le hb'' (min_le_right _ _)
  have hc1 : 0 < c+1 := by linarith
  have hcb : c*b ≤ 1 := by
    have h := (lt_div_iff₀ hc1).1 hbc
    nlinarith
  let m : ℕ := ⌈η/b⌉₊
  have hm1 : η/b ≤ (m:ℝ) := Nat.le_ceil _
  have hm2 : (m:ℝ) < η/b+1 := Nat.ceil_lt_add_one (div_nonneg hη.le hb.le)
  have hm3 : η ≤ (m:ℝ)*b := (div_le_iff₀ hb).1 hm1
  have hm4 : (m:ℝ)*b < η+b := by
    have h := mul_lt_mul_of_pos_right hm2 hb
    have heq : (η/b+1)*b=η+b := by field_simp
    rw [heq] at h
    exact h
  have hlate : ∀ j : ℕ, m ≤ j →
      |neutralDrift d b (b/recipSquare (criticalOrbit d t j))-c| < ε' := by
    intro j hj
    have hj' : η ≤ (j:ℝ)*b := le_trans hm3 (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hb.le)
    have hr := criticalOrbit_r_lower_rational hd ht0 ht1 j
    change (j:ℝ)*(b/(d:ℝ))/(1+(j:ℝ)*(b/(d:ℝ))) ≤ _ at hr
    have hden : 0 < 1+(j:ℝ)*(b/(d:ℝ)) := by positivity
    have hden' : 0 < (d:ℝ)+η := by positivity
    have hρr : ρ ≤ recipSquare (criticalOrbit d t j) := by
      apply le_trans _ hr
      unfold ρ
      apply (le_div_iff₀ hden).2
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hden').2
      have hJ : (j:ℝ)*(b/(d:ℝ))*(d:ℝ) = (j:ℝ)*b := by field_simp
      linarith only [hj',hJ]
    have hrp : 0 < recipSquare (criticalOrbit d t j) := lt_of_lt_of_le hρ hρr
    have hv : b/recipSquare (criticalOrbit d t j) < δ0 := by
      apply (div_lt_iff₀ hrp).2
      exact lt_of_lt_of_le hbρ (mul_le_mul_of_nonneg_left hρr hδ0.le)
    exact H b (b/recipSquare (criticalOrbit d t j)) hb.le (div_nonneg hb.le hrp.le) hbδ0 hv
  have he := criticalQ_euler_error_split hd ht0 ht1 hε' m hcb hlate k
  change _ ≤ C*b*(min k m : ℕ)+ε'*b*(k:ℝ) at he
  have hmin : ((min k m : ℕ):ℝ) ≤ (m:ℝ) := by exact_mod_cast Nat.min_le_right k m
  have hfirst : C*b*(min k m : ℕ) ≤ C*b*(m:ℝ) := mul_le_mul_of_nonneg_left hmin (mul_nonneg hC hb.le)
  have hfirst' : C*b*(m:ℝ) ≤ C*(2*η) := by
    nlinarith [mul_nonneg hC (show 0 ≤ 2*η-(m:ℝ)*b by linarith)]
  have hη' : C*(2*η) < ε/2 := by
    unfold η
    have hdenη : 0 < 4*(C+1) := by positivity
    have heq : C*(2*(ε/(4*(C+1)))) = (2*C*ε)/(4*(C+1)) := by ring
    rw [heq]
    apply (div_lt_iff₀ hdenη).2
    nlinarith
  have hsecond : ε'*b*(k:ℝ) ≤ ε'*K := by nlinarith [mul_nonneg hε'.le (sub_nonneg.2 hk)]
  have hε'' : ε'*K < ε/4 := by
    unfold ε'
    have hdenε : 0 < 4*(K+1) := by positivity
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hdenε).2
    nlinarith
  linarith only [he,hfirst,hfirst',hη',hsecond,hε'',hε]

private theorem scalar_exponential_step {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.exp (-x)-(1-x) ∧ Real.exp (-x)-(1-x) ≤ x^2 := by
  have hlow := Real.add_one_le_exp (-x)
  have hhigh := Real.add_one_le_exp x
  have hden : 0 < 1+x := by positivity
  have he : Real.exp (-x) ≤ 1/(1+x) := by
    rw [Real.exp_neg,← one_div]
    exact div_le_div_of_nonneg_left zero_le_one hden (by linarith)
  have heq : 1/(1+x)-(1-x)=x^2/(1+x) := by field_simp; ring
  have hfrac : x^2/(1+x) ≤ x^2 := by
    apply (div_le_iff₀ hden).2
    nlinarith [mul_nonneg (sq_nonneg x) hx]
  constructor <;> linarith

private theorem geometric_exponential_error {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    |(1-x)^k-Real.exp (-(k:ℝ)*x)| ≤ (k:ℝ)*x^2 := by
  let a := 1-x
  let b := Real.exp (-x)
  have ha0 : 0 ≤ a := sub_nonneg.2 hx1
  have ha1 : a ≤ 1 := by unfold a; linarith
  have hb0 : 0 ≤ b := (Real.exp_pos _).le
  have hb1 : b ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hstep := scalar_exponential_step hx0
  change 0 ≤ b-a ∧ b-a ≤ x^2 at hstep
  have hab : a ≤ b := sub_nonneg.1 hstep.1
  have hpow : ∀ j : ℕ, b^j-a^j ≤ (j:ℝ)*x^2 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hmono : a^j ≤ b^j := pow_le_pow_left₀ ha0 hab j
      have haP : a^j ≤ 1 := by simpa using pow_le_pow_left₀ ha0 ha1 j
      have hdiff : 0 ≤ b^j-a^j := sub_nonneg.2 hmono
      calc
        b^(j+1)-a^(j+1) = b*(b^j-a^j)+a^j*(b-a) := by rw [pow_succ,pow_succ]; ring
        _ ≤ (b^j-a^j)+(b-a) := by
          have hA := mul_le_mul_of_nonneg_right hb1 hdiff
          have hB := mul_le_mul_of_nonneg_right haP hstep.1
          simpa using add_le_add hA hB
        _ ≤ ((j+1:ℕ):ℝ)*x^2 := by rw [Nat.cast_succ]; nlinarith only [ih,hstep.2]
  have hExp : Real.exp (-(k:ℝ)*x)=b^k := by
    have he : -(k:ℝ)*x=(k:ℝ)*(-x) := by ring
    rw [he,Real.exp_nat_mul]
  rw [hExp]
  change |a^k-b^k| ≤ (k:ℝ)*x^2
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.2 (pow_le_pow_left₀ ha0 hab k))]
  exact hpow k

/-- Full scaled-time neutral limit of the concrete real critical orbit.
For each fixed d≥2 and bounded scaled-time interval, the convergence
to exp(-2(d²-1) k σ²/3) is uniform in the actual iteration count k. -/
theorem criticalQ_exponential_neutral_limit {d : ℕ} (hd : 2 ≤ d) (K ε : ℝ)
    (hK : 0 < K) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t < 1 → (sigma t)^2 < δ → ∀ k : ℕ,
      (k:ℝ)*(sigma t)^2 ≤ K →
      |criticalQ d t k-Real.exp (-driftRate d*(k:ℝ)*(sigma t)^2)| < ε := by
  let c := driftRate d
  have hc : 0 ≤ c := driftRate_nonneg hd
  obtain ⟨δ0,hδ0,H⟩ := criticalQ_geometric_neutral_limit hd K (ε/2) hK (by positivity)
  let δ := min δ0 (min (1/(c+1)) (ε/(2*(1+K*c^2))))
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,?_⟩
  intro t ht0 ht1 hsmall k hk
  let b := (sigma t)^2
  have hb : 0 < b := pow_pos (sigma_pos ht0 ht1) _
  have hδ0' : b < δ0 := lt_of_lt_of_le hsmall (min_le_left _ _)
  have hδ' : b < min (1/(c+1)) (ε/(2*(1+K*c^2))) := lt_of_lt_of_le hsmall (min_le_right _ _)
  have hbc : b < 1/(c+1) := lt_of_lt_of_le hδ' (min_le_left _ _)
  have hbε : b < ε/(2*(1+K*c^2)) := lt_of_lt_of_le hδ' (min_le_right _ _)
  have hc1 : 0 < c+1 := by linarith
  have hcb : c*b ≤ 1 := by
    have h := (lt_div_iff₀ hc1).1 hbc
    nlinarith
  have hE := H t ht0 ht1 hδ0' k hk
  let a := 1-c*b
  have ha0 : 0 ≤ a := sub_nonneg.2 hcb
  have ha1 : a ≤ 1 := by unfold a; linarith [mul_nonneg hc hb.le]
  have hpow := geometric_exponential_error (mul_nonneg hc hb.le) hcb k
  have hpow' : |a^k-Real.exp (-c*(k:ℝ)*b)| ≤ (k:ℝ)*(c*b)^2 := by
    unfold a
    have heq : -c*(k:ℝ)*b=-(k:ℝ)*(c*b) := by ring
    rw [heq]
    exact hpow
  have hQ0 : criticalQ d t 0 = 1-b := by unfold criticalQ criticalOrbit; rw [critical_recipSquare ht0 ht1]
  have hb0' : 0 ≤ a^k := pow_nonneg ha0 k
  have haP : a^k ≤ 1 := by simpa using pow_le_pow_left₀ ha0 ha1 k
  have hdiff0 : |a^k*criticalQ d t 0-a^k| ≤ b := by
    rw [hQ0,show a^k*(1-b)-a^k = -(a^k*b) by ring,abs_neg,abs_of_nonneg (mul_nonneg hb0' hb.le)]
    simpa using mul_le_mul_of_nonneg_right haP hb.le
  have hK' : (k:ℝ)*(c*b)^2 ≤ K*c^2*b := by
    change (k:ℝ)*b ≤ K at hk
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg c) hb.le) (sub_nonneg.2 hk)]
  have hA : |criticalQ d t k-a^k*criticalQ d t 0| < ε/2 := hE
  have htel := abs_sub_le (criticalQ d t k) (a^k*criticalQ d t 0) (Real.exp (-c*(k:ℝ)*b))
  have htel' := abs_sub_le (a^k*criticalQ d t 0) (a^k) (Real.exp (-c*(k:ℝ)*b))
  have hden : 0 < 2*(1+K*c^2) := by positivity
  have hsmall' := (lt_div_iff₀ hden).1 hbε
  change |criticalQ d t k-Real.exp (-c*(k:ℝ)*b)| < ε
  nlinarith only [hA,htel,htel',hdiff0,hpow',hK',hsmall']

/-! ## The physical multiplier deficiency in the same small parameter -/

def neutralLambda (d : ℕ) (b : ℝ) : ℝ :=
  1-2*(d:ℝ)*(1-b)^(d-1)/oddPoly (2*d) b

/-- Exact rational relation between the physical multiplier of `B_t`
and the squared critical scale σ². -/
theorem returnMap_multiplier_sigma {d : ℕ} {t : ℝ} (hd : 0 < d)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    1-deriv (returnMap d t) 0 = neutralLambda d ((sigma t)^2) := by
  let s := sigma t
  have hs : 0 < s := sigma_pos ht0 ht1
  have hsp : 0 < 1+s := by linarith
  have ht : t=(1-s)/(1+s) := by
    unfold s sigma at *
    field_simp
    ring
  have h1 : 1-t^2=4*s/(1+s)^2 := by rw [ht]; field_simp; ring
  have hO : 0 < oddPoly (2*d) (s^2) := by
    exact lt_of_lt_of_le (Nat.cast_pos.2 (by omega : 0 < 2*d)) (evenOdd_lower (2*d) (sq_nonneg s)).2
  have h2 : 1-t^(2*d)=2*s*oddPoly (2*d) (s^2)/(1+s)^(2*d) := by
    rw [ht,div_pow]
    obtain ⟨hp,hm⟩ := evenOdd_power_identity (2*d) s
    field_simp
    linarith only [hp,hm]
  have h3 : t^(d-1)*(1+s)^(2*d) = (1-s^2)^(d-1)*(1+s)^2 := by
    rw [ht,div_pow,show 2*d=(d-1)+(d-1)+2 by omega,pow_add,pow_add]
    have he : 1-s^2=(1-s)*(1+s) := by ring
    rw [he,mul_pow]
    field_simp [hsp.ne']
  have hpow : (t^d)^2=t^(2*d) := by rw [← pow_mul]; congr 1; omega
  unfold neutralLambda
  rw [returnMap_deriv_zero hd ht0 ht1,hpow,h1,h2]
  change 1-(d:ℝ)*t^(d-1)*(4*s/(1+s)^2)/(2*s*oddPoly (2*d) (s^2)/(1+s)^(2*d)) =
    1-2*(d:ℝ)*(1-s^2)^(d-1)/oddPoly (2*d) (s^2)
  have heq : (d:ℝ)*t^(d-1)*(4*s/(1+s)^2)/(2*s*oddPoly (2*d) (s^2)/(1+s)^(2*d)) =
      2*(d:ℝ)*(t^(d-1)*(1+s)^(2*d))/((1+s)^2*oddPoly (2*d) (s^2)) := by
    field_simp [hsp.ne',hs.ne',hO.ne']
    ring
  rw [heq,h3]
  field_simp [hsp.ne',hO.ne']

theorem neutralLambda_zero {d : ℕ} (hd : 0 < d) : neutralLambda d 0 = 0 := by
  have hD : (d:ℝ) ≠ 0 := (Nat.cast_pos.2 hd).ne'
  unfold neutralLambda
  rw [(evenOdd_at_zero (2*d)).2]
  norm_num
  field_simp [hD]
  norm_num

/-- The physical deficiency has derivative precisely the drift rate
already obtained independently from the actual two-point secants. -/
theorem neutralLambda_hasDerivAt_zero {d : ℕ} (hd : 0 < d) :
    HasDerivAt (neutralLambda d) (driftRate d) 0 := by
  have hD : 0 < (d:ℝ) := Nat.cast_pos.2 hd
  have hI : HasDerivAt (fun x : ℝ => x) 1 0 := hasDerivAt_id 0
  have hbase : HasDerivAt (fun x : ℝ => 1-x) (-1) 0 := by
    simpa only [Pi.sub_def,zero_sub] using (hasDerivAt_const (0:ℝ) (1:ℝ)).sub hI
  have hn := (hbase.pow (d-1)).const_mul (2*(d:ℝ))
  have ho := (evenOdd_hasDerivAt_zero (2*d)).2
  have hOz : oddPoly (2*d) 0 ≠ 0 := by
    rw [(evenOdd_at_zero (2*d)).2]
    positivity
  have H := (hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hn.div ho hOz)
  convert H using 1
  · rfl
  · unfold driftRate
    rw [(evenOdd_at_zero (2*d)).2]
    simp only [Pi.pow_apply,sub_zero,one_pow,Nat.cast_sub (show 1≤d by omega),Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,zero_sub]
    field_simp [hD.ne']
    ring

theorem neutralLambda_slope_limit {d : ℕ} (hd : 0 < d) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b : ℝ, 0 < b → b < δ → |neutralLambda d b/b-driftRate d| < ε := by
  have h := (neutralLambda_hasDerivAt_zero hd).tendsto_slope_zero_right
  obtain ⟨δ,hδ,H⟩ := Metric.tendsto_nhdsWithin_nhds.mp h ε hε
  refine ⟨δ,hδ,?_⟩
  intro b hb hbδ
  have he := H (show b ∈ Set.Ioi (0:ℝ) from hb) (by rw [Real.dist_eq,sub_zero,abs_of_pos hb]; exact hbδ)
  rw [Real.dist_eq] at he
  simp only [zero_add,neutralLambda_zero hd,sub_zero,smul_eq_mul] at he
  rw [show neutralLambda d b/b=b⁻¹*neutralLambda d b by rw [div_eq_mul_inv,mul_comm]]
  exact he

private theorem exp_neg_lipschitz_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x)-Real.exp (-y)| ≤ |x-y| := by
  suffices H : ∀ u v : ℝ, 0 ≤ u → u ≤ v →
      Real.exp (-u)-Real.exp (-v) ≤ v-u by
    by_cases hxy : x ≤ y
    · have he := Real.exp_le_exp.mpr (show -y ≤ -x by linarith)
      rw [abs_of_nonneg (sub_nonneg.2 he),abs_of_nonpos (sub_nonpos.2 hxy)]
      linarith [H x y hx hxy]
    · have hyx : y ≤ x := le_of_not_ge hxy
      have he := Real.exp_le_exp.mpr (show -x ≤ -y by linarith)
      rw [abs_of_nonpos (sub_nonpos.2 he),abs_of_nonneg (sub_nonneg.2 hyx)]
      linarith [H y x hy hyx]
  intro u v hu huv
  have he : Real.exp (-v)=Real.exp (-u)*Real.exp (-(v-u)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hp : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
  have hp1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h := Real.add_one_le_exp (-(v-u))
  have h1 : 1-Real.exp (-(v-u)) ≤ v-u := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hp
  have h3 := mul_le_mul_of_nonneg_right hp1 (sub_nonneg.2 huv)
  rw [he]
  nlinarith only [h2,h3]

/-- Uniform scaled-time convergence using the actual multiplier
deficiency of the actual degree-d normalized return map. -/
theorem criticalQ_physical_neutral_limit {d : ℕ} (hd : 2 ≤ d) (K ε : ℝ)
    (hK : 0 < K) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t < 1 → (sigma t)^2 < δ → ∀ k : ℕ,
      (k:ℝ)*(1-deriv (returnMap d t) 0) ≤ K →
      |criticalQ d t k-Real.exp (-(k:ℝ)*(1-deriv (returnMap d t) 0))| < ε := by
  have hdp : 0 < d := by omega
  let c := driftRate d
  have hc : 0 < c := by
    have hD : (2:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
    unfold c driftRate
    nlinarith
  let K' := 2*K/c
  have hK' : 0 < K' := by unfold K'; positivity
  let η := min (c/2) (ε/(2*(K'+1)))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ0,hδ0,H0⟩ := neutralLambda_slope_limit hdp η hη
  obtain ⟨δ1,hδ1,H1⟩ := criticalQ_exponential_neutral_limit hd K' (ε/2) hK' (by positivity)
  refine ⟨min δ0 δ1,by positivity,?_⟩
  intro t ht0 ht1 hsmall k hk
  let b := (sigma t)^2
  let lam := 1-deriv (returnMap d t) 0
  have hb : 0 < b := pow_pos (sigma_pos ht0 ht1) _
  have hlam : lam=neutralLambda d b := returnMap_multiplier_sigma hdp ht0 ht1
  have hcoeff : |lam/b-c| < η := by
    rw [hlam]
    exact H0 b hb (lt_of_lt_of_le hsmall (min_le_left _ _))
  have hηc : η ≤ c/2 := min_le_left _ _
  have hηε : η ≤ ε/(2*(K'+1)) := min_le_right _ _
  have hcoeff' := abs_lt.mp hcoeff
  have hlamlo : c/2*b ≤ lam := by
    have hh : c/2 ≤ lam/b := by linarith [hcoeff'.1]
    exact (le_div_iff₀ hb).1 hh
  have hlampos : 0 ≤ lam := le_trans (by positivity) hlamlo
  have hk0 : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
  change (k:ℝ)*lam ≤ K at hk
  have hk' : (k:ℝ)*b ≤ K' := by
    have hh := mul_le_mul_of_nonneg_left hlamlo hk0
    unfold K'
    apply (le_div_iff₀ hc).2
    nlinarith only [hh,hk]
  have hE := H1 t ht0 ht1 (lt_of_lt_of_le hsmall (min_le_right _ _)) k hk'
  have heq : lam-c*b=b*(lam/b-c) := by field_simp
  have habs : |(k:ℝ)*lam-c*(k:ℝ)*b| ≤ K'*η := by
    rw [show (k:ℝ)*lam-c*(k:ℝ)*b = (k:ℝ)*(lam-c*b) by ring,heq,abs_mul,abs_mul,abs_of_nonneg hk0,abs_of_pos hb]
    have h := mul_le_mul_of_nonneg_left hcoeff.le (mul_nonneg hk0 hb.le)
    rw [mul_assoc] at h
    exact le_trans h (mul_le_mul_of_nonneg_right hk' hη.le)
  have hE' := exp_neg_lipschitz_nonneg (mul_nonneg hk0 hlampos) (mul_nonneg hc.le (mul_nonneg hk0 hb.le))
  have heq1 : -((k:ℝ)*lam)=-(k:ℝ)*lam := by ring
  have heq2 : -(c*((k:ℝ)*b))=-c*(k:ℝ)*b := by ring
  rw [heq1,heq2] at hE'
  have hE'' : |Real.exp (-c*(k:ℝ)*b)-Real.exp (-(k:ℝ)*lam)| ≤ K'*η := by
    rw [abs_sub_comm]
    exact le_trans hE' (by convert habs using 2; ring)
  have hbudget : K'*η < ε/2 := by
    have he := mul_le_mul_of_nonneg_left hηε hK'.le
    have hden : 0 < 2*(K'+1) := by positivity
    have hh : K'*(ε/(2*(K'+1))) < ε/2 := by
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ hden).2
      nlinarith
    exact lt_of_le_of_lt he hh
  change |criticalQ d t k-Real.exp (-c*(k:ℝ)*b)| < ε/2 at hE
  change |criticalQ d t k-Real.exp (-(k:ℝ)*lam)| < ε
  exact lt_of_le_of_lt (abs_sub_le _ (Real.exp (-c*(k:ℝ)*b)) _) (by linarith only [hE,hE'',hbudget])

/-- The exact real-orbit test at one neutral time: taking the actual
multiplier deficiency and its reciprocal integer part gives Q→e⁻¹. -/
theorem criticalQ_one_neutral_time {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t < 1 → (sigma t)^2 < δ →
      0 < 1-deriv (returnMap d t) 0 ∧
      |criticalQ d t ⌊1/(1-deriv (returnMap d t) 0)⌋₊-Real.exp (-1)| < ε := by
  have hdp : 0 < d := by omega
  let c := driftRate d
  have hc : 0 < c := by
    have hD : (2:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
    unfold c driftRate
    nlinarith
  obtain ⟨δ0,hδ0,H0⟩ := neutralLambda_slope_limit hdp (c/2) (by positivity)
  obtain ⟨δ1,hδ1,H1⟩ := criticalQ_physical_neutral_limit hd 1 (ε/2) one_pos (by positivity)
  let δ := min δ0 (min δ1 (ε/(4*c)))
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,?_⟩
  intro t ht0 ht1 hsmall
  let b := (sigma t)^2
  let lam := 1-deriv (returnMap d t) 0
  have hb : 0 < b := pow_pos (sigma_pos ht0 ht1) _
  have hlam : lam=neutralLambda d b := returnMap_multiplier_sigma hdp ht0 ht1
  have hδ0' : b < δ0 := lt_of_lt_of_le hsmall (min_le_left _ _)
  have hδ' : b < min δ1 (ε/(4*c)) := lt_of_lt_of_le hsmall (min_le_right _ _)
  have hδ1' : b < δ1 := lt_of_lt_of_le hδ' (min_le_left _ _)
  have hδ2' : b < ε/(4*c) := lt_of_lt_of_le hδ' (min_le_right _ _)
  have hcoef := abs_lt.mp (H0 b hb hδ0')
  rw [← hlam] at hcoef
  have hlow : c/2*b < lam := by apply (lt_div_iff₀ hb).1; linarith [hcoef.1]
  have hhigh : lam < 2*c*b := by apply (div_lt_iff₀ hb).1; linarith [hcoef.2]
  have hlam0 : 0 < lam := lt_trans (by positivity) hlow
  have hlamε : lam < ε/2 := by
    have he := (lt_div_iff₀ (show 0<4*c by positivity)).1 hδ2'
    nlinarith only [hhigh,he]
  let k : ℕ := ⌊1/lam⌋₊
  have hk1 : (k:ℝ) ≤ 1/lam := Nat.floor_le (by positivity)
  have hk2 : 1/lam < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hk1' : (k:ℝ)*lam ≤ 1 := (le_div_iff₀ hlam0).1 hk1
  have hk2' : 1 < ((k:ℝ)+1)*lam := (div_lt_iff₀ hlam0).1 hk2
  have hk0 : 0 ≤ (k:ℝ)*lam := mul_nonneg (Nat.cast_nonneg k) hlam0.le
  have hgap : |(k:ℝ)*lam-1| < ε/2 := by
    rw [abs_of_nonpos (sub_nonpos.2 hk1')]
    nlinarith only [hk2',hlamε]
  have hE := H1 t ht0 ht1 hδ1' k hk1'
  change |criticalQ d t k-Real.exp (-(k:ℝ)*lam)| < ε/2 at hE
  have hE' := exp_neg_lipschitz_nonneg hk0 (show (0:ℝ) ≤ 1 by norm_num)
  have he : -((k:ℝ)*lam)=-(k:ℝ)*lam := by ring
  rw [he] at hE'
  refine ⟨hlam0,?_⟩
  change |criticalQ d t k-Real.exp (-1)| < ε
  exact lt_of_le_of_lt (abs_sub_le _ (Real.exp (-(k:ℝ)*lam)) _) (by linarith only [hE,hE',hgap])

end GeneralMultibrot.UnboundedReturnModel

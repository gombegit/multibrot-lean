/- Degree-d adaptation of Kaarel Kurik, Apache-2.0. Pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296; ParamRays.lean model, explicit actual Böttcher chart. -/
module
public import GeneralMultibrot.VisitsGreenPassage
public import GeneralMultibrot.ActualRootRayBot
public import GeneralMultibrot.ActualLogRayLocalAnalytic

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ParamRays
open GeneralMultibrot.UnboundedNearRoot (Cyc f X₀)
open GeneralMultibrot.UnboundedNearRoot.Cyc (Vert Rays Entry HasGreen sJ)
open GeneralMultibrot.ElementarySchottkyConsequences (Schottky)
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.Visits (rad br uu)
open GeneralMultibrot.Passage (cover ell X hq PassageHyp)
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualLogRayDepth GeneralMultibrot.ActualLogRayAnalytic
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Deg : CuspDegree]

namespace Bot
variable {c : ℂ} {B : ℂ → ℂ} {G : ℂ → ℝ} (T : Bot c B G)
include T

lemma G_nonneg (z : ℂ) : 0 ≤ G z := (T.lim z).nonneg

lemma G_iter (z : ℂ) (N : ℕ) : G ((criticalIter Deg.d c)^[N] z) = (Deg.d:ℝ)^N * G z := (T.lim _).unique ((T.lim z).iterate N)

lemma dom_mul {ζ : ℂ} (h : G 0 < ζ.re) (N : ℕ) : G 0 < ((Deg.d : ℂ)^N * ζ).re := by
  have h1 : ((Deg.d : ℂ)^N * ζ).re = (Deg.d:ℝ)^N*ζ.re := by
    rw [show ((Deg.d : ℂ)^N) = (((Deg.d : ℝ)^N : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
  have h2 := T.G_nonneg 0
  have h3 : (1 : ℝ) ≤ (Deg.d:ℝ)^N := one_le_pow₀ (by exact_mod_cast (show 1≤Deg.d by have:=Deg.hd;omega))
  rw [h1]; nlinarith

lemma iter {ζ : ℂ} (h : G 0 < ζ.re) (N : ℕ) : (criticalIter Deg.d c)^[N] (B ζ) = B ((Deg.d : ℂ)^N * ζ) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Function.iterate_succ_apply', ih, T.sq _ (T.dom_mul h N)]; congr 1; ring

lemma per_nat {ζ : ℂ} (h : G 0 < ζ.re) (m : ℕ) : B (ζ + m * (2 * π * I)) = B ζ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← ih, ← T.per (ζ + m * (2 * π * I)) (by simpa using h)]; congr 1; push_cast; ring

lemma per_int {ζ : ℂ} (h : G 0 < ζ.re) (m : ℤ) : B (ζ + m * (2 * π * I)) = B ζ := by
  obtain ⟨m, rfl | rfl⟩ := m.eq_nat_or_neg
  · simpa using T.per_nat h m
  · have := T.per_nat (ζ := ζ + ((-(m : ℤ) : ℤ) : ℂ) * (2 * π * I)) (by simpa using h) m
    rw [← this]; congr 1; push_cast; ring

/-- points of the same depth at angles that differ by an integer are equal -/
lemma congr {x x' d d' : ℝ} (hd : d = d') (hG : G 0 < (Deg.d:ℝ)^(-d)) (h : ∃ m : ℤ, x = x' + m) : B (dp x d) = B (dp x' d') := by
  subst hd
  obtain ⟨m, rfl⟩ := h
  rw [dp_add_int, T.per_int (by rwa [dp_re])]

/-- a point of positive potential is not a point of a bounded orbit -/
lemma ne_of_bdd {ζ z : ℂ} (h : G 0 < ζ.re) (hz : Bornology.IsBounded (range fun m : ℕ => (criticalIter Deg.d c)^[m] z)) : B ζ ≠ z := fun h' => by
  have h1 := T.green _ h
  rw [h', (T.lim z).eq_zero hz] at h1
  linarith [T.G_nonneg 0]

end Bot


/-- Actual canonical logarithmic ray chart is defined, not assumed.
All remaining fields are geometric/hyperbolic ray marking inputs. -/
structure Full (C Λ : ℝ) where
  Y : Visits.Sat C Λ
  A : Vert Y.toCyc
  R : Rays Y.toCyc A
  U : ℝ
  one_le : 1≤U
  θ : ℤ → ℝ
  pt_eq : ∀ j t v,‖v‖<rad Λ→v.re<0→
    R.pt j t (exp v)=logRay Deg.d Deg.hd (Y.ψ (exp v)) (dp (θ j) t)

namespace Full
variable {C Λ : ℝ}

def B (X : Full C Λ) (v ζ : ℂ) : ℂ :=
  logRay Deg.d Deg.hd (X.Y.ψ (exp v)) ζ

def G (X : Full C Λ) (v z : ℂ) : ℝ :=
  greenPotential Deg.d (X.Y.ψ (exp v)) z

theorem bot (X : Full C Λ) (v : ℂ) (_hv : ‖v‖<rad Λ) :
    Bot (X.Y.ψ (exp v)) (X.B v) (X.G v) :=
  actual_bot _

/-- Only holomorphy in the changing parameter is needed by the actual
fixed-depth ray limit. It follows from the moving inverse theorem. -/
theorem B_analyticAt (X : Full C Λ) {v ζ : ℂ} (hv : ‖v‖<rad Λ)
    (hG : X.G v 0<ζ.re) : AnalyticAt ℂ (fun w=>X.B w ζ) v := by
  have hmem : exp v∈ball (1:ℂ) (Real.exp Λ) := Visits.exp_mem hv
  have hψ : AnalyticAt ℂ X.Y.ψ (exp v) :=
    X.Y.ψ_diff.analyticAt (isOpen_ball.mem_nhds hmem)
  have hc : AnalyticAt ℂ (fun w : ℂ=>X.Y.ψ (exp w)) v :=
    hψ.comp (analyticAt_id.cexp)
  change AnalyticAt ℂ (fun w=>logRay Deg.d Deg.hd (X.Y.ψ (exp w)) ζ) v
  exact GeneralMultibrot.ActualLogRayLocalAnalytic.logRay_analyticAt_moving Deg.hd hc hG

end Full
namespace Full
variable {C Λ : ℝ}

/-- the data of Sections 17.1 to 17.4 -/
def sat (X : Full C Λ) : GeneralMultibrot.UnboundedNearRoot.Cyc.Sat C Λ := ⟨X.Y.toCyc, X.A, X.R, X.U, X.one_le⟩

/-- the period of `H` -/
abbrev n (X : Full C Λ) : ℕ := X.Y.n
/-- the last denominator of `H` -/
abbrev k (X : Full C Λ) : ℕ := X.Y.k

/-- the data of Section 16.5 in the phase `0` -/
noncomputable def cp (Z : Visits.Sat C Λ) : Passage.Comp := Visits.comp ⟨Z, 0, Z.n_pos⟩

/-- the number of the ray `w⁺` (`b = true`), with the edge `(w_{-h}, w_0)`, and of `w⁻` (`b = false`), with the edge `(w_0, w_h)`;
the edge of the ray `j` is `(w_{e+j}, w_{e+j+h})`, by Proposition 17.9 -/
noncomputable def ix (X : Full C Λ) (b : Bool) : ℤ := if b then -X.sat.edge - X.Y.h else -X.sat.edge

/-- the point `w^±(s)` of depth `ns`, at `c = ψ_H(e^v)` -/
noncomputable def w (X : Full C Λ) (b : Bool) (v : ℂ) (s : ℝ) : ℂ := X.B v (dp (X.θ (X.ix b)) (X.n * s))

/-- the visit `u_j` -/
noncomputable def u (X : Full C Λ) (j : ℕ) (v : ℂ) : ℂ := (cp X.Y).u j v
/-- the unit `e_j` -/
noncomputable def e (X : Full C Λ) (j : ℕ) (v : ℂ) : ℂ := (cp X.Y).e j v

/-- the left side of (17.2) -/
noncomputable def lhs (X : Full C Λ) (b : Bool) (J : ℕ) (s : ℝ) (v : ℂ) : ℂ := (X.w b v s - X.u J v) / X.e J v

end Full

/-- `∓1/2` -/
noncomputable def sg (b : Bool) : ℂ := if b then -(1 / 2) else 1 / 2

/-- The right side of (17.2): `∓1/2 - (1/(2πi)) log((e^{-σa} - 1)/(1 - e^a))`, with the logarithm that is real at `a = 0`
(`exp_rhs`, `rhs_log_zero`). -/
noncomputable def rhs (b : Bool) (σ : ℝ) (a : ℂ) : ℂ := sg b - 1 / (2 * π * I) * (Real.log σ + ell (-σ * a) - ell a)

/-- the domain of (17.2) -/
def Dm : Set (ℝ × ℂ) := {t | 0 < t.1 ∧ ‖t.2‖ * max 1 t.1 < 2 * π}

lemma Dm_iff {σ : ℝ} {a : ℂ} : (σ, a) ∈ Dm ↔ 0 < σ ∧ ‖a‖ < 2 * π ∧ σ * ‖a‖ < 2 * π := by
  rw [Dm, mem_ofPred_eq]
  refine and_congr_right fun h => ?_
  rw [mul_max_of_nonneg _ _ (norm_nonneg _), max_lt_iff, mul_one, mul_comm σ]

lemma isOpen_Dm : IsOpen Dm := by
  have : Dm = {t : ℝ × ℂ | 0 < t.1} ∩ {t | ‖t.2‖ * max 1 t.1 < 2 * π} := rfl
  rw [this]
  exact (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt (by fun_prop) continuous_const)

lemma ell_cont {α : Type*} [TopologicalSpace α] {g : α → ℂ} {x : α} (hg : ContinuousAt g x) (h : ‖g x‖ < 2 * π) :
    ContinuousAt (fun y => ell (g y)) x :=
  (Passage.ell_diff.differentiableAt (isOpen_ball.mem_nhds (by simpa using h))).continuousAt.comp hg

lemma norm_neg_mul {σ : ℝ} (hσ : 0 < σ) (a : ℂ) : ‖-(σ : ℂ) * a‖ = σ * ‖a‖ := by
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hσ.le]

lemma rhs_cont (b : Bool) : ContinuousOn (fun t : ℝ × ℂ => rhs b t.1 t.2) Dm := by
  rintro ⟨σ, a⟩ h
  obtain ⟨h1, h2, h3⟩ := Dm_iff.1 h
  refine ContinuousAt.continuousWithinAt ?_
  unfold rhs
  refine continuousAt_const.sub (continuousAt_const.mul (ContinuousAt.sub (ContinuousAt.add ?_ ?_) ?_))
  · exact continuous_ofReal.continuousAt.comp (continuousAt_fst.log h1.ne')
  · exact ell_cont (by fun_prop) (by simpa only [norm_neg_mul h1] using h3)
  · exact ell_cont (by fun_prop) h2

lemma rhs_diff (b : Bool) {σ : ℝ} {a : ℂ} (h : (σ, a) ∈ Dm) : DifferentiableAt ℂ (rhs b σ) a := by
  obtain ⟨h1, h2, h3⟩ := Dm_iff.1 h
  have e1 : DifferentiableAt ℂ ell a := Passage.ell_diff.differentiableAt (isOpen_ball.mem_nhds (by simpa using h2))
  have e2 : DifferentiableAt ℂ ell (-σ * a) :=
    Passage.ell_diff.differentiableAt (isOpen_ball.mem_nhds (by simpa only [mem_ball_zero_iff, norm_neg_mul h1] using h3))
  have e3 : DifferentiableAt ℂ (fun a => ell (-σ * a)) a :=
    DifferentiableAt.comp (g := ell) (f := fun a : ℂ => -(σ : ℂ) * a) a e2 (by fun_prop)
  unfold rhs
  exact (((e3.const_add _).sub e1).const_mul _).const_sub _

/-- `ell a = a + ell (-a)` -/
lemma ell_neg {a : ℂ} (ha : ‖a‖ < 2 * π) : ell a = a + ell (-a) := by
  have hb : ∀ a ∈ ball (0 : ℂ) (2 * π), ‖a‖ < 2 * π ∧ ‖-a‖ < 2 * π := fun a ha => by
    rw [norm_neg]; exact ⟨by simpa using ha, by simpa using ha⟩
  have h := Passage.const_of_exp (U := ball (0 : ℂ) (2 * π)) (f := fun a => ell a - (a + ell (-a)))
    (convex_ball _ _).isPreconnected (fun a ha => ContinuousAt.continuousWithinAt
      ((ell_cont continuousAt_id (hb a ha).1).sub (continuousAt_id.add (ell_cont (by fun_prop) (hb a ha).2))))
    (fun a ha => ?_) (s := a) (t := 0) (by simpa using ha) (mem_ball_self (by positivity))
  · simp only [neg_zero, Passage.ell_zero, add_zero, sub_self] at h
    exact sub_eq_zero.1 h
  · obtain ⟨h1, h2⟩ := hb a ha
    rw [exp_sub, exp_add, Passage.exp_ell h1, Passage.exp_ell h2]
    have h3 := Passage.hq_mul a
    have h4 := Passage.hq_mul (-a)
    have h5 := Passage.hq_ne h2
    have h6 : exp a * exp (-a) = 1 := by rw [← exp_add]; simp
    rw [div_eq_one_iff_eq (mul_ne_zero (exp_ne_zero _) h5)]
    rcases eq_or_ne a 0 with rfl | h0
    · simp
    · refine mul_left_cancel₀ h0 ?_
      linear_combination h3 + exp a * h4 + h6

/-- for `t > 0`: `log t + ell t = t + log (1 - e^{-t})`, the real logarithm of `e^t - 1` -/
lemma ell_pos {t : ℝ} (ht : 0 < t) (ht' : t < 2 * π) : (Real.log t : ℂ) + ell t = t + (Real.log (1 - Real.exp (-t)) : ℝ) := by
  have h1 := Passage.X_real (t := Real.log t) (Real.log_lt_log ht ht')
  unfold X at h1
  have h2 := mul_left_cancel₀ (neg_ne_zero.2 (one_div_ne_zero Passage.tpi_ne)) h1
  rw [exp_add, exp_pi_mul_I, ← ofReal_exp, Real.exp_log ht] at h2
  rw [ell_neg (by rwa [norm_real, Real.norm_of_nonneg ht.le])]
  rw [show (t : ℂ) * -1 = -t by ring] at h2
  linear_combination h2

/-- the limit of the directed coordinates of `w^±(s)` at `w_0`, on the covering -/
noncomputable def Pw (b : Bool) (σ : ℝ) (ξ : ℂ) : ℂ := sg b - 1 / (2 * π * I) * (Real.log σ + ell (-σ * exp ξ) + (ξ - π * I))

lemma Pw_sub_X (b : Bool) (σ : ℝ) (ξ : ℂ) : Pw b σ ξ - X ξ = rhs b σ (exp ξ) := by
  unfold Pw X rhs; ring

/-- the middles at the level `t`, in the chart at `w_0` -/
lemma X₀_mid {t : ℝ} (ht : 0 < t) (ht' : t < 2 * π) :
    X₀ (π + t * I) = 1 / 2 - 1 / (2 * π * I) * (Real.log t + ell t) := by
  have h1 : 1 + exp (I * (π + t * I)) = ((1 - Real.exp (-t) : ℝ) : ℂ) := by
    rw [show I * (π + t * I) = π * I + (-t : ℝ) by push_cast; linear_combination (t : ℂ) * I_sq, exp_add, exp_pi_mul_I, ← ofReal_exp]
    push_cast; ring
  have h2 : 0 ≤ 1 - Real.exp (-t) := by
    have : Real.exp (-t) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    linarith
  rw [ell_pos ht ht', X₀, h1, ← ofReal_log h2]
  have h3 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h4 := I_ne_zero
  field_simp
  linear_combination ((t : ℂ) + (Real.log (1 - Real.exp (-t)) : ℝ)) * I_sq

lemma Pw_line (b : Bool) {σ x : ℝ} (hσ : 0 < σ) (h : σ * Real.exp x < 2 * π) :
    Pw b σ (x + π * I) = X₀ (π + ((σ * Real.exp x : ℝ) : ℂ) * I) + (sg b - 1 / 2) := by
  have h0 : 0 < σ * Real.exp x := by positivity
  rw [X₀_mid h0 h, Real.log_mul hσ.ne' (Real.exp_pos x).ne', Real.log_exp, Pw, exp_add, exp_pi_mul_I]
  push_cast
  rw [show -(σ : ℂ) * (exp x * -1) = σ * exp x by ring]
  ring

end GeneralMultibrot.ParamRays

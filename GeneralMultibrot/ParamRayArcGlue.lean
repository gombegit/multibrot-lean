/- Degree-d adaptation of Kaarel Kurik, mandelbrot-mlc (Apache-2.0),
pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296; ParamRays.lean
exact physical angle dynamics and overlapping depth intervals. -/
module
public import GeneralMultibrot.ParamRayEquations
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
namespace GeneralMultibrot.ParamRays
variable [Deg : CuspDegree]
open GeneralMultibrot.UnboundedNearRoot (Cyc X₀ f)
open GeneralMultibrot.ElementarySchottkyConsequences (Schottky)
open GeneralMultibrot.UnboundedNearRoot.Cyc (Vert Rays Entry HasGreen sJ)
open GeneralMultibrot.Visits (rad br uu ann)
open GeneralMultibrot.Passage (cover ell hq PassageHyp)
set_option maxHeartbeats 2400000
set_option linter.concreteInstances false

lemma dp_im (ϑ d : ℝ) : (dp ϑ d).im = 2 * π * ϑ := by
  simp [dp,Complex.mul_im,Complex.mul_re]

lemma dp_shift {x x' d d' : ℝ} {m : ℤ} (h : dp x' d' = dp x d + m * (2 * π * I)) : x' = x + m := by
  rw [← dp_add_int] at h
  have h1 := congrArg im h
  rw [dp_im, dp_im] at h1
  exact mul_left_cancel₀ (by positivity) h1

namespace Full
variable {C Λ : ℝ}

/-- the angles of the portrait rays follow the dynamics -/
lemma angle_dyn (X : Full C Λ) (j i : ℤ) (N : ℕ) (hN : X.R.pt (j + N) = X.R.pt i) : ∃ m : ℤ, (Deg.d : ℝ) ^ N * X.θ j = X.θ i + m := by
  have hr := Visits.rad_pos (Λ := Λ)
  set v : ℂ := ((-(rad Λ / 2) : ℝ) : ℂ) with hv
  have hvn : ‖v‖ < rad Λ := by rw [hv, norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]; linarith
  have hvr : v.re < 0 := by rw [hv, ofReal_re]; linarith
  have T := X.bot v hvn
  have hv0 : v ≠ 0 := fun h => by rw [h, zero_re] at hvr; exact lt_irrefl _ hvr
  have e0 : exp (Complex.log v) = v := exp_log hv0
  have hvn' : ‖exp (Complex.log v)‖ < rad Λ := by rwa [e0]
  have hs := Visits.br_lt hvn'
  have e1 : 1 + exp (br (Complex.log v)) = exp v := by
    rw [Visits.one_add_exp_br ((hvn'.trans_le (min_le_left _ _)).trans Visits.one_lt_two_pi), e0]
  have hn1 : ‖1 + exp (br (Complex.log v))‖ < 1 := by rw [e1, norm_exp, Real.exp_lt_one_iff]; exact hvr
  have hdyn : ∀ (N : ℕ) (i : ℤ) (d : ℝ), (f (X.Y.ψ (exp v)))^[N] (X.R.pt i d (exp v)) = X.R.pt (i + N) (d - N) (exp v) := fun N => by
    induction N with
    | zero => intro i d; simp
    | succ N ih =>
      intro i d
      have := X.R.dyn i d (br (Complex.log v)) hs hn1
      rw [Visits.c_br _ hvn', e1, e0] at this
      rw [Function.iterate_succ_apply, this, ih]
      congr 1
      · push_cast; ring
      · push_cast; ring
  obtain ⟨d, hd⟩ : ∃ d : ℝ, X.G v 0 < (Deg.d : ℝ) ^ (-d) := by
    have h1 : 0 < X.G v 0 + 1 := by linarith [T.G_nonneg 0]
    exact ⟨-Real.logb (Deg.d:ℝ) (X.G v 0 + 1), by rw [neg_neg, Real.rpow_logb (by exact_mod_cast (show 0<Deg.d by have:=Deg.hd;omega)) (by exact_mod_cast (show Deg.d≠1 by have:=Deg.hd;omega)) h1]; linarith⟩
  have h1 := hdyn N j d
  rw [hN, X.pt_eq _ _ _ hvn hvr, X.pt_eq _ _ _ hvn hvr] at h1
  change (criticalIter Deg.d (X.Y.ψ (exp v)))^[N] (X.B v (dp (X.θ j) d)) = X.B v (dp (X.θ i) (d-N)) at h1
  rw [T.iter (by rwa [dp_re])] at h1
  have h2 := T.dom_mul (ζ := dp (X.θ j) d) (by rwa [dp_re]) N
  rw [dp_mul] at h1 h2
  obtain ⟨m, hm⟩ := T.inj _ _ h2 (by rw [dp_re] at h2 ⊢; exact h2) h1
  exact ⟨-m, by push_cast; linarith [dp_shift hm]⟩

/-- the portrait rays are fixed by `f^n` -/
lemma angle_per (X : Full C Λ) (j : ℤ) : ∃ m : ℤ, (Deg.d : ℝ) ^ X.n * X.θ j = X.θ j + m := X.angle_dyn j j X.n (X.R.per j)

/-- `f` doubles the angles -/
lemma angle_succ (X : Full C Λ) (j : ℤ) : ∃ m : ℤ, X.θ (j + 1) = (Deg.d : ℝ) * X.θ j + m := by
  obtain ⟨m, hm⟩ := X.angle_dyn j (j + 1) 1 (by simp)
  exact ⟨-m, by push_cast; linarith⟩

/-- `F(w^±(s)) = w^±(s - 1)` -/
lemma w_step (X : Full C Λ) (b : Bool) {v : ℂ} {s : ℝ} (hv : ‖v‖ < rad Λ) (h : X.G v 0 < (Deg.d : ℝ) ^ (-(X.n * s))) :
    (f (X.Y.ψ (exp v)))^[X.n] (X.w b v s) = X.w b v (s - 1) := by
  have T := X.bot v hv
  have h2 := T.dom_mul (ζ := dp (X.θ (X.ix b)) (X.n * s)) (by rwa [dp_re]) X.n
  rw [dp_mul, dp_re] at h2
  rw [w, T.iter (by rwa [dp_re]), dp_mul]
  exact T.congr (by ring) h2 (X.angle_per _)

/-- `u_{J+1} = F(u_J)` -/
lemma u_step (X : Full C Λ) (J : ℕ) (v : ℂ) : X.u (J + 1) v = (f (X.Y.ψ (exp v)))^[X.n] (X.u J v) := by
  rw [u_eq, u_eq, ← Function.iterate_add_apply]; congr 2; ring

/-- the overlap at `d = 2J + 2` -/
lemma overlap {X : Full C Λ} {J : ℕ} (Q : X.Eqn J) {b : Bool} {a : ℂ} (h : X.IsZ b J (J + 2) a) (ha : ‖a - pm b‖ < 1 / 8) :
    X.IsZ b (J + 1) (J + 1) ((J + 1 : ℕ) * (a / J)) := by
  have hJ0 := Q.J_pos
  have hJ8 : (8 : ℝ) ≤ J := by exact_mod_cast Q.pos
  have hJc : (J : ℂ) ≠ 0 := by exact_mod_cast hJ0.ne'
  have hJc1 : ((J + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast J.succ_ne_zero
  have hpi := Real.pi_lt_d2
  obtain ⟨g1, g2, -⟩ := Q.dom (J + 2) ⟨by linarith, le_rfl⟩ b a (by rw [mem_closedBall_iff_norm]; exact h.1.le)
  refine ⟨?_, ?_⟩
  · have e : ((J + 1 : ℕ) : ℂ) * (a / J) - pm b = (a - pm b) + (a - pm b) / J + pm b / J := by push_cast; field_simp; ring
    rw [e]
    refine (norm_add₃_le).trans_lt ?_
    rw [norm_div, norm_div, norm_pm, norm_natCast]
    have h1 : ‖a - pm b‖ / J ≤ 1 / 8 := by rw [div_le_iff₀ hJ0]; linarith
    have h2 : π / J ≤ 1 / 2 := by rw [div_le_iff₀ hJ0]; linarith
    linarith
  · rw [mul_div_cancel_left₀ _ hJc1, u_step, h.2, X.w_step b g1 g2]; congr 1; ring

/-- what Proposition 17.11 gives, for one component, from the index `J₀` on -/
def Good (X : Full C Λ) (J₀ : ℕ) : Prop :=
  ∀ J, J₀ ≤ J → X.Eqn J ∧ ∀ s ∈ Icc (J : ℝ) (J + 2), ∀ b, ∀ a, X.IsZ b J s a → ‖a - pm b‖ < 1 / 8

namespace Good
variable {X : Full C Λ} {J₀ : ℕ} (Q : X.Good J₀)
include Q

omit Q in
lemma floor_le {d : ℝ} (hd : 2 * (J₀ : ℝ) ≤ d) : J₀ ≤ ⌊d / 2⌋₊ := Nat.le_floor (by linarith)

/-- on the closed interval `[2J, 2J+2]` the parameter solves the equation of index `J` -/
lemma isZ {J : ℕ} (hJ : J₀ ≤ J) {d : ℝ} (hd : d ∈ Icc (2 * (J : ℝ)) (2 * J + 2)) (b : Bool) : X.IsZ b J (d - J) (J * X.vp b d) := by
  have hJ0 := (Q J hJ).1.J_pos
  rcases hd.2.lt_or_eq with h | h
  · have h1 := floor_eq hd.1 h
    have h2 := vp_spec (X := X) (b := b) (d := d) (by linarith [hd.1]) (by rw [h1]; exact (Q J hJ).1)
    rwa [h1] at h2
  · have hJc : (J : ℂ) ≠ 0 := by exact_mod_cast hJ0.ne'
    have hJc1 : ((J + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast J.succ_ne_zero
    have hs : ((J : ℝ) + 2) ∈ Icc (J : ℝ) (J + 2) := ⟨by linarith, le_rfl⟩
    obtain ⟨a, ha⟩ := (Q J hJ).1.ex _ hs b
    have h1 := overlap (Q J hJ).1 ha ((Q J hJ).2 _ hs b a ha)
    have h3 : ⌊d / 2⌋₊ = J + 1 := floor_eq (by push_cast; linarith) (by push_cast; linarith)
    have h2 := vp_spec (X := X) (b := b) (d := d) (by linarith [hd.1]) (by rw [h3]; exact (Q _ (hJ.trans J.le_succ)).1)
    rw [h3] at h2
    have h4 : d - ((J + 1 : ℕ) : ℝ) = J + 1 := by push_cast; linarith
    rw [h4] at h2
    have h5 := (Q _ (hJ.trans J.le_succ)).1.uniq (s := J + 1) ⟨by push_cast; linarith, by push_cast; linarith⟩ h2 h1
    have h6 := mul_left_cancel₀ hJc1 h5
    rw [h6, mul_div_cancel₀ _ hJc, show d - J = (J : ℝ) + 2 by linarith]
    exact ha

lemma cont_piece {J : ℕ} (hJ : J₀ ≤ J) (b : Bool) : ContinuousOn (X.vp b) (Icc (2 * (J : ℝ)) (2 * J + 2)) := by
  intro d' hd'
  have hJ0 := (Q J hJ).1.J_pos
  have hJc : (J : ℂ) ≠ 0 := by exact_mod_cast hJ0.ne'
  have hpi := Real.pi_pos
  have hsd : ∀ d ∈ Icc (2 * (J : ℝ)) (2 * J + 2), d - J ∈ Icc (J : ℝ) (J + 2) := fun d hd =>
    ⟨by linarith [hd.1], by linarith [hd.2]⟩
  have hz := Q.isZ hJ hd' b
  have hm : ∀ d ∈ Icc (2 * (J : ℝ)) (2 * J + 2), (J : ℂ) * X.vp b d ∈ closedBall (pm b) 1 := fun d hd => by
    rw [mem_closedBall_iff_norm]; exact (Q.isZ hJ hd b).1.le
  obtain ⟨g1, g2, g3, -⟩ := (Q J hJ).1.dom _ (hsd d' hd') b _ (hm d' hd')
  have e1 : ∀ d, (J : ℂ) * X.vp b d / J = X.vp b d := fun d => mul_div_cancel_left₀ _ hJc
  rw [e1] at g1 g2 g3
  -- the left side at the fixed parameter is continuous in `d`
  have hc : ContinuousAt (fun d : ℝ => X.lhs b J (d - J) (X.vp b d')) d' := by
    unfold lhs w
    refine ContinuousAt.div_const (ContinuousAt.sub ?_ continuousAt_const) _
    have h1 := (X.bot _ g1).diff.differentiableAt (x := dp (X.θ (X.ix b)) (X.n * (d' - J)))
      ((isOpen_lt continuous_const continuous_re).mem_nhds (by simpa [dp_re] using g2))
    exact ContinuousAt.comp (f := fun d : ℝ => dp (X.θ (X.ix b)) (X.n * (d - J))) h1.continuousAt
      ((dp_cont _).comp (by fun_prop)).continuousAt
  have h0 : X.lhs b J (d' - J) (X.vp b d') = 0 := (lhs_zero g3).2 (by simpa only [e1] using hz.2)
  have h1 : Tendsto (fun d : ℝ => 4 * π / J * ‖X.lhs b J (d - J) (X.vp b d')‖) (𝓝[Icc (2 * (J : ℝ)) (2 * J + 2)] d') (𝓝 0) := by
    have := (hc.tendsto.norm.const_mul (4 * π / J)).mono_left (nhdsWithin_le_nhds (s := Icc (2 * (J : ℝ)) (2 * J + 2)))
    simpa only [h0, norm_zero, mul_zero] using this
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [self_mem_nhdsWithin] with d hd
  have h2 := (Q J hJ).1.low _ (hsd d hd) b _ (hm d hd) _ (hm d' hd')
  have h3 := (Q J hJ).1.dom _ (hsd d hd) b _ (hm d hd)
  rw [(lhs_zero h3.2.2.1).2 (by simpa only [e1] using (Q.isZ hJ hd b).2), zero_sub, norm_neg, e1, ← mul_sub, norm_mul, norm_natCast] at h2
  rw [div_mul_eq_mul_div, le_div_iff₀ hJ0]
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)] at h2
  linarith

lemma cont (b : Bool) : ContinuousOn (X.vp b) (Ici (2 * (J₀ : ℝ))) := by
  have h : ∀ N : ℕ, ContinuousOn (X.vp b) (Icc (2 * (J₀ : ℝ)) (2 * (J₀ + N : ℕ) + 2)) := fun N => by
    induction N with
    | zero => exact Q.cont_piece le_rfl b
    | succ N ih =>
      have h1 := ih.union_of_isClosed (Q.cont_piece (J := J₀ + N + 1) (by omega) b) isClosed_Icc isClosed_Icc
      have e : (2 * ((J₀ + N + 1 : ℕ) : ℝ)) = 2 * (J₀ + N : ℕ) + 2 := by push_cast; ring
      rw [e, Icc_union_Icc_eq_Icc (by push_cast; linarith [N.cast_nonneg (α := ℝ)]) (by linarith)] at h1
      convert h1 using 2
      push_cast; ring
  intro d hd
  obtain ⟨N, hN⟩ := exists_nat_gt d
  refine (h N d ⟨hd, by push_cast; linarith [J₀.cast_nonneg (α := ℝ), N.cast_nonneg (α := ℝ)]⟩).mono_of_mem_nhdsWithin ?_
  rw [← Ici_inter_Iic]
  refine inter_mem_nhdsWithin _ (Iic_mem_nhds ?_)
  push_cast; linarith [J₀.cast_nonneg (α := ℝ), N.cast_nonneg (α := ℝ)]

/-- all facts at one depth -/
lemma facts {d : ℝ} (hd : 2 * (J₀ : ℝ) ≤ d) (b : Bool) : ‖X.vp b d‖ < rad Λ ∧
    X.G (X.vp b d) 0 < (Deg.d : ℝ) ^ (-(X.n * (d - ⌊d / 2⌋₊))) ∧
    X.u ⌊d / 2⌋₊ (X.vp b d) = X.w b (X.vp b d) (d - ⌊d / 2⌋₊) ∧ X.G (X.vp b d) 0 = (Deg.d : ℝ) ^ (-(X.n * d)) ∧
    ‖⌊d / 2⌋₊ * X.vp b d - pm b‖ < 1 / 8 := by
  have hJ := floor_le hd
  have hJ0 := (Q _ hJ).1.J_pos
  have hd0 : 0 ≤ d := le_trans (by positivity) hd
  have hJc : (⌊d / 2⌋₊ : ℂ) ≠ 0 := by exact_mod_cast hJ0.ne'
  have hz := vp_spec (X := X) (b := b) hd0 (Q _ hJ).1
  obtain ⟨g1, g2, -⟩ := (Q _ hJ).1.dom _ (floor_half hd0) b _ (by rw [mem_closedBall_iff_norm]; exact hz.1.le)
  have h2 := hz.2
  rw [mul_div_cancel_left₀ _ hJc] at g1 g2 h2
  refine ⟨g1, g2, h2, ?_, (Q _ hJ).2 _ (floor_half hd0) b _ hz⟩
  rw [depth g1 g2 h2]; congr 3; ring

lemma vp_le {d : ℝ} (hd : 2 * (J₀ : ℝ) ≤ d) (b : Bool) : ‖X.vp b d‖ ≤ (π + 1 / 8) / ⌊d / 2⌋₊ := by
  have hJ0 := (Q _ (floor_le hd)).1.J_pos
  have h1 := (Q.facts hd b).2.2.2.2
  have := norm_le_norm_add_norm_sub' ((⌊d / 2⌋₊ : ℂ) * X.vp b d) (pm b)
  rw [norm_pm, norm_mul, norm_natCast] at this
  rw [le_div_iff₀ hJ0]; linarith

lemma vp_zero (b : Bool) : Tendsto (X.vp b) atTop (𝓝 0) := by
  have h1 : Tendsto (fun d : ℝ => (⌊d / 2⌋₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const two_pos))
  refine squeeze_zero_norm' ?_ (h1.const_div_atTop (π + 1 / 8))
  filter_upwards [eventually_ge_atTop (2 * (J₀ : ℝ))] with d hd using Q.vp_le hd b

end Good

end Full
end GeneralMultibrot.ParamRays

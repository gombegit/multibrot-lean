/- Degree-d adaptation from Kaarel Kurik, mandelbrot-mlc (Apache-2.0),
pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296. True exterior
parameter chart and exact actual parameter ray depth/angle arcs. -/
module
public import GeneralMultibrot.ParamRayArcGlue
public import GeneralMultibrot.ActualParamRayExterior
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
namespace GeneralMultibrot.ParamRays
variable [Deg : CuspDegree]
open GeneralMultibrot.UnboundedNearRoot (Cyc X₀ f)
open GeneralMultibrot.ElementarySchottkyConsequences (Schottky)
open GeneralMultibrot.UnboundedNearRoot.Cyc (Vert Rays Entry HasGreen sJ)
open GeneralMultibrot.Visits (rad br uu ann)
open GeneralMultibrot.Passage (cover ell hq PassageHyp)
open GeneralMultibrot.ActualParamRayExterior
set_option maxHeartbeats 3000000
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

def rayG (Φ : ℂ→ℂ) (x G : ℝ) : ℂ := Φ (exp (G+2*π*I*x))
def rayPt (Φ : ℂ→ℂ) (n:ℕ) (x h:ℝ) : ℂ :=
  rayG Φ x ((Deg.d:ℝ)^(1-n*h))

/-- Actual exterior parameter coordinate and genuine characteristic pair.
The characteristic ray landing and exhaustiveness are the only
remaining combinatorial inputs, not exterior/critical-value postulates. -/
structure Par {C Λ : ℝ} (X : Full C Λ) (Φ : ℂ→ℂ) (ϑ₀ ϑ₁ : ℝ) : Prop where
  ext : ExtMap Deg.hd Φ
  inj : InjOn X.Y.ψ (ball 1 (Real.exp Λ))
  lt : ϑ₀<ϑ₁
  width_lt : ϑ₁<ϑ₀+1
  per₀ : ∃ A : ℤ, ((Deg.d:ℝ)^X.n-1)*ϑ₀=A
  per₁ : ∃ A : ℤ, ((Deg.d:ℝ)^X.n-1)*ϑ₁=A
  land₀ : Tendsto (rayG Φ ϑ₀) (𝓝[>] 0) (𝓝 (X.Y.ψ 1))
  land₁ : Tendsto (rayG Φ ϑ₁) (𝓝[>] 0) (𝓝 (X.Y.ψ 1))
  only : ∀ x : ℝ,(∃ l n : ℕ,0<n∧∃ m : ℤ,(Deg.d:ℝ)^(l+n)*x=(Deg.d:ℝ)^l*x+m) →
    Tendsto (rayG Φ x) (𝓝[>] 0) (𝓝 (X.Y.ψ 1))→∃ m : ℤ,x=ϑ₀+m∨x=ϑ₁+m

theorem Par.crit {C Λ : ℝ} {X : Full C Λ} {Φ : ℂ→ℂ} {ϑ₀ ϑ₁ : ℝ}
    (P : Par X Φ ϑ₀ ϑ₁) (v L : ℂ) (_hv : ‖v‖<rad Λ) (hL : 0<L.re)
    (hc : X.Y.ψ (exp v)=Φ (exp L)) : X.B v L=X.Y.ψ (exp v) := by
  unfold Full.B
  rw [hc]
  exact P.ext.actual_critical_value hL


lemma exp_dp (x G : ℝ) : exp (G + 2 * π * I * x) = exp G * exp (2 * π * I * x) := exp_add _ _

lemma exp_two_pi_int (x : ℝ) (m : ℤ) : exp (2 * π * I * ((x + m : ℝ) : ℂ)) = exp (2 * π * I * x) := by
  rw [show 2 * π * I * ((x + m : ℝ) : ℂ) = 2 * π * I * x + m * (2 * π * I) by push_cast; ring, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

lemma rayG_int (Φ : ℂ → ℂ) (x G : ℝ) (m : ℤ) : rayG Φ (x + m) G = rayG Φ x G := by
  rw [rayG, rayG, exp_dp, exp_dp, exp_two_pi_int]

lemma rayPt_int (Φ : ℂ → ℂ) (n : ℕ) (x d : ℝ) (m : ℤ) : rayPt Φ n (x + m) d = rayPt Φ n x d := rayG_int _ _ _ _

lemma rayPt_eq (Φ : ℂ → ℂ) (n : ℕ) (x d : ℝ) : rayPt Φ n x d = Φ (exp (dp x (n * d - 1))) := by
  rw [rayPt, rayG, dp, show -((n : ℝ) * d - 1) = 1 - n * d by ring]

/-- the inverse of `Φ` is continuous on the complement of `M` -/
lemma inv_cont {Φ : ℂ → ℂ} (hΦ : ExtMap Deg.hd Φ) {w : ℂ} (hw : 1 < ‖w‖) :
    ContinuousAt (Function.invFunOn Φ {w | 1 < ‖w‖}) (Φ w) := by
  have hS : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have h1 := (hΦ.diff.analyticAt (hS.mem_nhds hw)).hasStrictDerivAt
  have h2 := h1.map_nhds_eq (GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn hS hΦ.diff hΦ.inj hw)
  have h3 : Function.invFunOn Φ {w | 1 < ‖w‖} (Φ w) = w := hΦ.inj.leftInvOn_invFunOn hw
  rw [ContinuousAt, h3, ← h2, tendsto_map'_iff]
  refine tendsto_id.congr' ?_
  filter_upwards [hS.mem_nhds hw] with w' hw' using (hΦ.inj.leftInvOn_invFunOn hw').symm

namespace Full
variable {C Λ : ℝ}

/-- from index `j` on, the angle of a parameter satisfies one equation -/
lemma angle_up {X : Full C Λ} {i : ℤ} {t : ℝ} {j : ℕ} (hj : 1 ≤ j) (h : ∃ m : ℤ, X.θ i = (Deg.d : ℝ) ^ (j * X.n - 1) * t + m) {N : ℕ} (hN : j ≤ N) :
    ∃ m : ℤ, X.θ i = (Deg.d : ℝ) ^ (N * X.n - 1) * t + m := by
  induction N, hN using Nat.le_induction with
  | base => exact h
  | succ N hN ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨m', hm'⟩ := X.angle_per i
    have hn := X.Y.n_pos
    have h1 : 1 ≤ N * X.n := Nat.mul_pos (by omega) hn
    have e : (N + 1) * X.n - 1 = X.n + (N * X.n - 1) := by rw [Nat.add_mul, one_mul]; omega
    refine ⟨(Deg.d : ℤ) ^ X.n * m - m', ?_⟩
    rw [e, pow_add]; push_cast
    linear_combination (Deg.d : ℝ) ^ X.n * hm - hm'

namespace Good
variable {X : Full C Λ} {J₀ : ℕ} (Q : X.Good J₀) {Φ : ℂ → ℂ} {ϑ₀ ϑ₁ : ℝ} (P : Par X Φ ϑ₀ ϑ₁)
include Q P

/-- the parameter `c^±(d)` in the Böttcher coordinate: depth `nd`, and an equation for the angle -/
lemma angle_at {d : ℝ} (hd : 2 * (J₀ : ℝ) ≤ d) (b : Bool) : ∃ t : ℝ, X.cpt b d = rayPt Φ X.n t d ∧
    ∀ N, ⌊d / 2⌋₊ ≤ N → ∃ m : ℤ, X.θ (X.ix b) = (Deg.d : ℝ) ^ (N * X.n - 1) * t + m := by
  have hDeg : (0:ℝ)<Deg.d := by exact_mod_cast (show 0<Deg.d by have:=Deg.hd;omega)
  obtain ⟨g1, g2, g3, g4, -⟩ := Q.facts hd b
  have T := X.bot _ g1
  have hG : 0 < X.G (X.vp b d) 0 := by rw [g4]; positivity
  have hM : X.cpt b d ∈ (multibrotSet Deg.d)ᶜ := fun h=>hG.ne' (greenPotential_zero_of_mem Deg.hd h)
  rw [← P.ext.image] at hM
  obtain ⟨w, hw, hwc⟩ := hM
  have hw : 1 < ‖w‖ := hw
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
  have hd1 : (1:ℝ)<Deg.d := by exact_mod_cast (show 1<Deg.d by have:=Deg.hd;omega)
  have h1 : Real.log ‖w‖ / (Deg.d:ℝ) = X.G (X.vp b d) 0 := by
    have h2 := P.ext.green w hw
    rw [hwc] at h2
    exact h2.symm
  have h3 : Real.log ‖w‖ = (Deg.d : ℝ) ^ (-(X.n * d - 1)) := by
    rw [show -(X.n * d - 1) = -(X.n * d) + 1 by ring, Real.rpow_add_one (by exact_mod_cast (show Deg.d≠0 by have:=Deg.hd;omega)), ← g4, ← h1]
    field_simp [show (Deg.d:ℝ)≠0 by exact_mod_cast (show Deg.d≠0 by have:=Deg.hd;omega)] <;> ring
  set t := Complex.arg w / (2 * π) with ht
  have hL : Complex.log w = dp t (X.n * d - 1) := by
    rw [Complex.log, h3, dp, ht]
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast; field_simp
  have hwe : w = exp (dp t (X.n * d - 1)) := by rw [← hL, exp_log hw0]
  refine ⟨t, by rw [rayPt_eq, ← hwe, hwc], fun N hN => ?_⟩
  have hj8 := (Q _ (floor_le hd)).1.pos
  refine angle_up (by omega) ?_ hN
  set j := ⌊d / 2⌋₊
  have hn := X.Y.n_pos
  have hjn : 1 ≤ j * X.n := Nat.mul_pos (by omega) hn
  have hLre : 0 < (dp t (X.n * d - 1)).re := by rw [dp_re]; positivity
  have hcrit := P.crit _ (dp t (X.n * d - 1)) g1 hLre (by rw [← hwe, hwc]; rfl)
  have hdom : X.G (X.vp b d) 0 < (dp t (X.n * d - 1)).re := by
    rw [dp_re, ← h3, ← h1]
    exact div_lt_self (Real.log_pos hw) hd1
  have h5 : X.u j (X.vp b d) = X.B (X.vp b d) (dp ((Deg.d : ℝ) ^ (j * X.n - 1) * t) (X.n * (d - j))) := by
    have e1 : (f (X.Y.ψ (exp (X.vp b d))))^[1] 0 = X.Y.ψ (exp (X.vp b d)) := by simp [f,criticalIter,zero_pow (show Deg.d≠0 by have:=Deg.hd;omega)]
    rw [u_eq, show j * X.n = (j * X.n - 1) + 1 by omega, Function.iterate_add_apply, e1]
    nth_rw 2 [← hcrit]
    rw [T.iter hdom, dp_mul, Nat.add_sub_cancel]
    congr 2
    push_cast [Nat.cast_sub hjn]; ring
  rw [g3, Full.w] at h5
  obtain ⟨m, hm⟩ := T.inj _ _ (by rwa [dp_re]) (by rwa [dp_re]) h5
  exact ⟨-m, by push_cast; linarith [dp_shift hm]⟩

/-- **the arc lies on one ray** -/
lemma one_ray (b : Bool) : ∃ t : ℝ, (∀ d : ℝ, 2 * (J₀ : ℝ) ≤ d → X.cpt b d = rayPt Φ X.n t d) ∧
    ∃ N, 1 ≤ N ∧ ∃ m : ℤ, X.θ (X.ix b) = (Deg.d : ℝ) ^ (N * X.n - 1) * t + m := by
  have hDeg : (0:ℝ)<Deg.d := by exact_mod_cast (show 0<Deg.d by have:=Deg.hd;omega)
  choose! t h1 h2 using fun (d : ℝ) (hd : 2 * (J₀ : ℝ) ≤ d) => Q.angle_at P hd b
  -- the direction is continuous
  set Ψ := Function.invFunOn Φ {w | 1 < ‖w‖} with hΨ
  have hΨe : ∀ d : ℝ, 2 * (J₀ : ℝ) ≤ d → Ψ (X.cpt b d) = exp (dp (t d) (X.n * d - 1)) := fun d hd => by
    rw [h1 d hd, rayPt_eq]
    exact P.ext.inj.leftInvOn_invFunOn (by
      rw [mem_ofPred_eq, norm_exp, dp_re, Real.one_lt_exp_iff]; positivity)
  have hE : ∀ d : ℝ, 2 * (J₀ : ℝ) ≤ d → Ψ (X.cpt b d) / ‖Ψ (X.cpt b d)‖ = exp (2 * π * I * t d) := fun d hd => by
    rw [hΨe d hd, norm_exp, dp_re, dp, exp_add, ← ofReal_exp, mul_div_cancel_left₀]
    exact_mod_cast (Real.exp_pos _).ne'
  have hcc : ContinuousOn (X.cpt b) (Ici (2 * (J₀ : ℝ))) := fun d hd => by
    have h3 := (X.Y.ψ_diff.differentiableAt (isOpen_ball.mem_nhds (Visits.exp_mem (Q.facts hd b).1))).continuousAt
    exact ContinuousAt.comp_continuousWithinAt (g := X.Y.ψ) (f := fun d => exp (X.vp b d)) h3
      (continuous_exp.continuousAt.comp_continuousWithinAt (Q.cont b d hd))
  have hEc : ContinuousOn (fun d : ℝ => exp (2 * π * I * t d)) (Ici (2 * (J₀ : ℝ))) := by
    refine ContinuousOn.congr (f := fun d => Ψ (X.cpt b d) / ‖Ψ (X.cpt b d)‖) (fun d hd => ?_) fun d hd => (hE d hd).symm
    have h4 : ContinuousWithinAt (fun d => Ψ (X.cpt b d)) (Ici (2 * (J₀ : ℝ))) d := by
      refine ContinuousAt.comp_continuousWithinAt (g := Ψ) ?_ (hcc d hd)
      rw [h1 d hd, rayPt_eq]
      exact inv_cont P.ext (by rw [norm_exp, dp_re, Real.one_lt_exp_iff]; positivity)
    refine h4.div (continuous_ofReal.continuousAt.comp_continuousWithinAt h4.norm) ?_
    rw [hΨe d hd]; exact_mod_cast (norm_pos_iff.2 (exp_ne_zero _)).ne'
  -- it is constant
  have hconst : ∀ d : ℝ, 2 * (J₀ : ℝ) ≤ d → exp (2 * π * I * t d) = exp (2 * π * I * t (2 * J₀)) := fun d hd => by
    have hN8 := (Q _ (floor_le hd)).1.pos
    set N := ⌊d / 2⌋₊ with hN
    have hDeg : 0<Deg.d := by have:=Deg.hd;omega
    have hfin : {z : ℂ | z ^ (Deg.d ^ (N * X.n - 1)) = exp (2 * π * I * X.θ (X.ix b))}.Finite := by
      refine (Polynomial.nthRoots (Deg.d ^ (N * X.n - 1)) (exp (2 * π * I * X.θ (X.ix b)))).toFinset.finite_toSet.subset fun z hz => ?_
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots (by positivity)]; exact hz
    refine (isPreconnected_Icc (a := 2 * (J₀ : ℝ)) (b := d)).constant_of_mapsTo
      (T := {z : ℂ | z ^ (Deg.d ^ (N * X.n - 1)) = exp (2 * π * I * X.θ (X.ix b))}) hfin.isDiscrete (hEc.mono Icc_subset_Ici_self) (fun d' hd' => ?_) ⟨hd, le_rfl⟩ ⟨le_rfl, hd⟩
    obtain ⟨m, hm⟩ := h2 d' hd'.1 N (Nat.floor_le_floor (by linarith [hd'.2]))
    show _ ^ _ = _
    rw [hm, exp_two_pi_int, ← exp_nat_mul]
    congr 1; push_cast; ring
  refine ⟨t (2 * J₀), fun d hd => ?_, ?_⟩
  · rw [h1 d hd, rayPt, rayPt, rayG, rayG, exp_dp, exp_dp, hconst d hd]
  · have h3 := (Q _ (floor_le (le_refl (2 * (J₀ : ℝ))))).1.pos
    exact ⟨_, by omega, h2 _ le_rfl _ le_rfl⟩

omit P in
lemma lands {b : Bool} {t : ℝ} (ht : ∀ d : ℝ, 2 * (J₀ : ℝ) ≤ d → X.cpt b d = rayPt Φ X.n t d) :
    Tendsto (rayG Φ t) (𝓝[>] 0) (𝓝 (X.Y.ψ 1)) := by
  have hn : (0 : ℝ) < X.n := by exact_mod_cast X.Y.n_pos
  have h1 : Tendsto (X.cpt b) atTop (𝓝 (X.Y.ψ 1)) := by
    have h2 : ContinuousAt X.Y.ψ (exp 0) :=
      (X.Y.ψ_diff.differentiableAt (isOpen_ball.mem_nhds (Visits.exp_mem (by rw [norm_zero]; exact Visits.rad_pos)))).continuousAt
    have h3 := h2.tendsto.comp ((continuous_exp.tendsto 0).comp (Q.vp_zero b))
    rwa [exp_zero] at h3
  have h2 : Tendsto (fun G : ℝ => (1 - Real.logb (Deg.d:ℝ) G) / X.n) (𝓝[>] 0) atTop := by
    refine Tendsto.atTop_div_const hn ?_
    exact tendsto_atTop_add_const_left _ _ (tendsto_neg_atBot_atTop.comp (Real.tendsto_logb_nhdsGT_zero (by exact_mod_cast (show 1<Deg.d by have:=Deg.hd;omega))))
  refine (h1.comp h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin, h2.eventually_ge_atTop (2 * (J₀ : ℝ))] with G hG h3
  have hG : 0 < G := hG
  simp only [Function.comp_apply]
  rw [ht _ h3, rayPt, mul_div_cancel₀ _ hn.ne', sub_sub_cancel, Real.rpow_logb (by exact_mod_cast (show 0<Deg.d by have:=Deg.hd;omega)) (by exact_mod_cast (show Deg.d≠1 by have:=Deg.hd;omega)) hG]

lemma cpt_ne {d : ℝ} (hd : 2 * (J₀ : ℝ) ≤ d) : X.cpt true d ≠ X.cpt false d := fun h => by
  obtain ⟨g1, -, -, -, g5⟩ := Q.facts hd true
  obtain ⟨k1, -, -, -, k5⟩ := Q.facts hd false
  have hpi := Real.pi_gt_three
  have h1 := P.inj (Visits.exp_mem g1) (Visits.exp_mem k1) h
  have r1 : rad Λ ≤ 1 := min_le_left _ _
  have i1 := abs_le.1 (abs_im_le_norm (X.vp true d))
  have i2 := abs_le.1 (abs_im_le_norm (X.vp false d))
  have h2 := exp_inj_of_neg_pi_lt_of_le_pi (by linarith) (by linarith) (by linarith) (by linarith) h1
  rw [h2] at g5
  have h3 : pm true - pm false = ((2 * π : ℝ) : ℂ) * I := by simp only [pm, ite_true, Bool.false_eq_true, ite_false]; push_cast; ring
  have h4 := norm_sub_le_norm_sub_add_norm_sub (pm true) (⌊d / 2⌋₊ * X.vp false d) (pm false)
  rw [h3, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by positivity), norm_sub_rev (pm true)] at h4
  linarith

/-- **Proposition 17.11(c)**, for one component. -/
theorem arcs : ∃ ang : Bool → ℝ, (ang true = ϑ₀ ∧ ang false = ϑ₁ ∨ ang true = ϑ₁ ∧ ang false = ϑ₀) ∧
    ∀ b, (∀ d : ℝ, 2 * (J₀ : ℝ) ≤ d → X.cpt b d = rayPt Φ X.n (ang b) d) ∧
      ∃ m : ℤ, X.θ (X.ix b) = (Deg.d : ℝ) ^ (X.n - 1) * ang b + m := by
  have key : ∀ b, ∃ x, (x = ϑ₀ ∨ x = ϑ₁) ∧ (∀ d : ℝ, 2 * (J₀ : ℝ) ≤ d → X.cpt b d = rayPt Φ X.n x d) ∧
      ∃ m : ℤ, X.θ (X.ix b) = (Deg.d : ℝ) ^ (X.n - 1) * x + m := fun b => by
    obtain ⟨t, h1, N, hN, m, hm⟩ := Q.one_ray P b
    have h3 : ∃ x, (x = ϑ₀ ∨ x = ϑ₁) ∧ (∃ m : ℤ, t = x + m) ∧ ∃ A : ℤ, ((Deg.d : ℝ) ^ X.n - 1) * x = A := by
      obtain ⟨m', hm'⟩ := X.angle_per (X.ix b)
      have ht : (Deg.d : ℝ) ^ (N * X.n - 1 + X.n) * t = (Deg.d : ℝ) ^ (N * X.n - 1) * t + (m' - (Deg.d : ℤ) ^ X.n * m + m : ℤ) := by
        rw [pow_add]; push_cast; rw [hm] at hm'; linear_combination hm'
      obtain ⟨m, h | h⟩ := P.only t ⟨N * X.n - 1, X.n, X.Y.n_pos, _, ht⟩ (Q.lands h1)
      exacts [⟨ϑ₀, Or.inl rfl, ⟨m, h⟩, P.per₀⟩, ⟨ϑ₁, Or.inr rfl, ⟨m, h⟩, P.per₁⟩]
    obtain ⟨x, hx, ⟨m', rfl⟩, A, hA⟩ := h3
    refine ⟨x, hx, fun d hd => by rw [h1 d hd, rayPt_int], ?_⟩
    have hp : ∀ k : ℕ, ∃ m : ℤ, (Deg.d : ℝ) ^ (k * X.n) * x = x + m := fun k => by
      induction k with
      | zero => exact ⟨0, by simp⟩
      | succ k ih =>
        obtain ⟨l, hl⟩ := ih
        refine ⟨A + (Deg.d : ℤ) ^ X.n * l, ?_⟩
        rw [Nat.add_mul, one_mul, pow_add]; push_cast; linear_combination (Deg.d : ℝ) ^ X.n * hl + hA
    obtain ⟨l, hl⟩ := hp (N - 1)
    have hn : 1 ≤ X.n := X.Y.n_pos
    have e : N * X.n - 1 = (X.n - 1) + (N - 1) * X.n := by
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hN
      rw [Nat.add_sub_cancel_left, Nat.add_mul, one_mul]; omega
    refine ⟨(Deg.d : ℤ) ^ (N * X.n - 1) * m' + (Deg.d : ℤ) ^ (X.n - 1) * l + m, ?_⟩
    rw [hm, mul_add, e, pow_add]; push_cast
    linear_combination (Deg.d : ℝ) ^ (X.n - 1) * hl
  choose x hx h1 h2 using key
  refine ⟨x, ?_, fun b => ⟨h1 b, h2 b⟩⟩
  have hne : x true ≠ x false := fun h => Q.cpt_ne P (le_refl (2 * (J₀ : ℝ))) (by rw [h1 _ _ le_rfl, h1 _ _ le_rfl, h])
  rcases hx true with h | h <;> rcases hx false with h' | h'
  · exact absurd (h.trans h'.symm) hne
  · exact Or.inl ⟨h, h'⟩
  · exact Or.inr ⟨h, h'⟩
  · exact absurd (h.trans h'.symm) hne

end Good

lemma exists_good (hReal : Visits.RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) {𝓒 : Set (GeneralMultibrot.UnboundedNearRoot.Cyc.Sat C Λ)} (hE : Entry 𝓒) :
    ∃ (k₀ : ℕ) (K₀ : ℝ), 1 ≤ K₀ ∧ ∀ X : Full C Λ, X.sat ∈ 𝓒 → k₀ ≤ X.k → ∃ J₀ : ℕ, X.Good J₀ ∧ 1 ≤ J₀ ∧ 2 * (J₀ : ℝ) ≤ K₀ * X.U := by
  obtain ⟨k₀, K₀, hK₀, H⟩ := exists_eqn hReal hC hS hE (δ := 1 / 8) (by norm_num)
  refine ⟨k₀, 2 * K₀ + 2, by linarith, fun X hX hk => ⟨⌈K₀ * X.U⌉₊, fun J hJ => H X hX hk J (Nat.ceil_le.1 hJ), ?_, ?_⟩⟩
  · have := X.one_le
    exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  · have h1 := X.one_le
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ K₀ * X.U)).le
    nlinarith

/-- **Proposition 17.11(c)**: for `d ≥ K₀U` the two arcs `c^±(d)` are continuous and lie on the two parameter rays that land at the root,
`c^±(d)` is the point of depth `nd`, and the angle of `w^±` is `2^{n-1}` times the angle of the ray of `c^±`. -/
theorem prop_17_11_c (hReal : Visits.RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) {𝓒 : Set (GeneralMultibrot.UnboundedNearRoot.Cyc.Sat C Λ)} (hE : Entry 𝓒) :
    ∃ (k₀ : ℕ) (K₀ : ℝ), 1 ≤ K₀ ∧ ∀ X : Full C Λ, X.sat ∈ 𝓒 → k₀ ≤ X.k → ∀ (Φ : ℂ → ℂ) (ϑ₀ ϑ₁ : ℝ), Par X Φ ϑ₀ ϑ₁ →
      (∀ b, ContinuousOn (X.vp b) (Ici (K₀ * X.U))) ∧
      ∃ ang : Bool → ℝ, (ang true = ϑ₀ ∧ ang false = ϑ₁ ∨ ang true = ϑ₁ ∧ ang false = ϑ₀) ∧
        ∀ b, (∀ d : ℝ, K₀ * X.U ≤ d → X.cpt b d = rayPt Φ X.n (ang b) d) ∧ ∃ m : ℤ, X.θ (X.ix b) = (Deg.d : ℝ) ^ (X.n - 1) * ang b + m := by
  obtain ⟨k₀, K₀, hK₀, H⟩ := exists_good hReal hC hS hE
  refine ⟨k₀, K₀, hK₀, fun X hX hk Φ ϑ₀ ϑ₁ P => ?_⟩
  obtain ⟨J₀, Q, -, hJ₀⟩ := H X hX hk
  refine ⟨fun b => (Q.cont b).mono (Ici_subset_Ici.2 hJ₀), ?_⟩
  obtain ⟨ang, h1, h2⟩ := Q.arcs P
  exact ⟨ang, h1, fun b => ⟨fun d hd => (h2 b).1 d (hJ₀.trans hd), (h2 b).2⟩⟩

end Full
end GeneralMultibrot.ParamRays

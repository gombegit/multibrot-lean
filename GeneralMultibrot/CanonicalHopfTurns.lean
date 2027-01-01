/-
Private general-degree Multibrot. Source: Kurik mandelbrot-mlc
1927e00ddc59c199d6968d699b3ab8f20c5e8296, MLC/CoreAA.lean Hopf turning
number argument, Apache-2.0. Actual derivative winding is the sum of
two physical collar windings; logarithmic monodromy is determined.
-/
module
public import GeneralMultibrot.CanonicalCoreAreaBound
public import GeneralMultibrot.CanonicalWinding
public import GeneralMultibrot.BoundedLocalBranches
@[expose] public section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real
namespace GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.CanonicalWinding
open GeneralMultibrot.BoundedLocalBranches (holomorphic_log)
variable {R : ℂ → ℂ} {h δ : ℝ}

lemma one_mem {z : ℂ} (hz : z ∈ S h) : z + 1 ∈ S h := by simpa using GeneralMultibrot.CanonicalIdeal.add_mem hz 1

lemma deriv_per (hd : DifferentiableOn ℂ R (S h)) (hp : ∀ z ∈ S h, R (z + 1) = R z) {z : ℂ} (hz : z ∈ S h) : deriv R (z + 1) = deriv R z := by
  have h1 := ((hd.differentiableAt ((isOpen_S h).mem_nhds (one_mem hz))).hasDerivAt.comp_add_const z 1)
  have h2 : (fun x => R (x + 1)) =ᶠ[𝓝 z] R := by filter_upwards [(isOpen_S h).mem_nhds hz] with x hx using hp x hx
  exact (h1.congr_of_eventuallyEq h2.symm).deriv.symm

/-- a logarithm of `P'` exists, and its increment is a winding number -/
lemma turn_of_wind (hh : 0 < h) (hd : DifferentiableOn ℂ R (S h)) (hp : ∀ z ∈ S h, R (z + 1) = R z) (hne : ∀ z ∈ S h, deriv R z ≠ 0) {y : ℝ} (hy : 0 < y) (hyh : y < h) :
    Turn R h (wind (fun t : ℝ => deriv R (t + y * I)) 0) := by
  have hn : (S h).Nonempty := ⟨_, line_mem (h := h) (half_pos hh) (by linarith) 0⟩
  have : ContractibleSpace (S h) := (convex_S h).contractibleSpace hn
  have hsc : IsSimplyConnected (S h) := (inferInstance : SimplyConnectedSpace (S h))
  obtain ⟨l, l1, l2⟩ := holomorphic_log (isOpen_S h) hsc (hd.deriv (isOpen_S h)) hne
  refine ⟨l, l1, l2, ?_⟩
  have h1 := wind_eq (J := fun t : ℝ => deriv R (t + y * I)) (q := 0) (L := fun t : ℝ => l (t + y * I)) (l1.continuousOn.comp (by fun_prop) fun t _ => line_mem hy hyh t)
    fun t _ => by rw [l2 _ (line_mem hy hyh t), sub_zero]
  have h2 : ∀ z ∈ S h, l (z + 1) - l z = l (((0 : ℝ) : ℂ) + y * I + 1) - l (((0 : ℝ) : ℂ) + y * I) := fun z hz => by
    have := log_unique (S := S h) (convex_S h).isPreconnected (L₁ := fun z => l (z + 1)) (L₂ := l) (l1.continuousOn.comp (by fun_prop) fun z hz => one_mem hz)
      l1.continuousOn (fun z hz => by rw [l2 _ (one_mem hz), l2 z hz, deriv_per hd hp hz]) (line_mem hy hyh 0) hz
    linear_combination this
  intro z hz
  rw [← h1]
  have h3 : ((1 : ℝ) : ℂ) + y * I = ((0 : ℝ) : ℂ) + y * I + 1 := by push_cast; ring
  rw [h3, ← h2 z hz]; ring

noncomputable def cl (x : ℝ) : ℝ := max 0 (min 1 x)
lemma cl_c : Continuous cl := by unfold cl; fun_prop
lemma cl_mem (x : ℝ) : 0 ≤ cl x ∧ cl x ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
lemma cl_id {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : cl x = x := by rw [cl, min_eq_right hx.2, max_eq_right hx.1]

/-- the difference quotient of `R` over the vertical distance `σ s`, as an integral -/
noncomputable def dq (R : ℂ → ℂ) (y s σ τ : ℝ) : ℂ := ∫ u in (0 : ℝ)..1, deriv R ((τ : ℂ) + ((y + cl σ * s * cl u : ℝ) : ℂ) * I)

lemma dq_mem {y s : ℝ} (hy : 0 < y) (hs : 0 < s) (hys : y + s < h) (σ τ u : ℝ) : (τ : ℂ) + ((y + cl σ * s * cl u : ℝ) : ℂ) * I ∈ S h := by
  have a := cl_mem σ; have b := cl_mem u
  have c : cl σ * s * cl u ≤ s := by
    have : cl σ * s ≤ s := mul_le_of_le_one_left hs.le a.2
    exact (mul_le_of_le_one_right (mul_nonneg a.1 hs.le) b.2).trans this
  have d : 0 ≤ cl σ * s * cl u := mul_nonneg (mul_nonneg a.1 hs.le) b.1
  exact line_mem (by linarith) (by linarith) _

lemma dq_cont (hd : DifferentiableOn ℂ R (S h)) {y s : ℝ} (hy : 0 < y) (hs : 0 < s) (hys : y + s < h) :
    Continuous fun p : (ℝ × ℝ) × ℝ => deriv R ((p.1.2 : ℂ) + ((y + cl p.1.1 * s * cl p.2 : ℝ) : ℂ) * I) := by
  refine (hd.deriv (isOpen_S h)).continuousOn.comp_continuous ?_ fun p => dq_mem hy hs hys _ _ _
  have := cl_c; fun_prop

lemma hd_vert (a : ℂ) (y r u : ℝ) : HasDerivAt (fun u : ℝ => a + ((y + r * u : ℝ) : ℂ) * I) (r * I) u := by
  have h1 : HasDerivAt (fun u : ℝ => y + r * u) r u := by simpa using ((hasDerivAt_id' u).const_mul r).const_add y
  exact (h1.ofReal_comp.mul_const I).const_add a

lemma seg_int (hd : DifferentiableOn ℂ R (S h)) {a : ℂ} {y r : ℝ} (hm : ∀ u : ℝ, a + ((y + r * cl u : ℝ) : ℂ) * I ∈ S h) (hr : r ≠ 0)
    (hF : Continuous fun u : ℝ => deriv R (a + ((y + r * cl u : ℝ) : ℂ) * I)) :
    (∫ u in (0 : ℝ)..1, deriv R (a + ((y + r * cl u : ℝ) : ℂ) * I)) = (R (a + ((y + r : ℝ) : ℂ) * I) - R (a + y * I)) / (r * I) := by
  have hwc : (r : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hr) I_ne_zero
  have hder : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ => R (a + ((y + r * u : ℝ) : ℂ) * I)) (deriv R (a + ((y + r * cl u : ℝ) : ℂ) * I) * (r * I)) u := fun u hu => by
    rw [uIcc_of_le zero_le_one] at hu
    have hmu := hm u
    rw [cl_id hu] at hmu ⊢
    exact HasDerivAt.comp (h₂ := R) (h := fun u : ℝ => a + ((y + r * u : ℝ) : ℂ) * I) u (hd.differentiableAt ((isOpen_S h).mem_nhds hmu)).hasDerivAt (hd_vert a y r u)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hder ((hF.mul continuous_const).intervalIntegrable _ _)
  rw [intervalIntegral.integral_mul_const] at e
  rw [eq_div_iff hwc, e, mul_one, mul_zero, add_zero]

lemma dq_cont₁ (hd : DifferentiableOn ℂ R (S h)) {y s : ℝ} (hy : 0 < y) (hs : 0 < s) (hys : y + s < h) (σ τ : ℝ) :
    Continuous fun u : ℝ => deriv R ((τ : ℂ) + ((y + cl σ * s * cl u : ℝ) : ℂ) * I) := by
  refine (hd.deriv (isOpen_S h)).continuousOn.comp_continuous ?_ fun u => dq_mem hy hs hys σ τ u
  have := cl_c; fun_prop

lemma dq_eq (hd : DifferentiableOn ℂ R (S h)) {y s σ τ : ℝ} (hy : 0 < y) (hs : 0 < s) (hys : y + s < h) (hσ : 0 < cl σ) :
    dq R y s σ τ = (R (τ + ((y + cl σ * s : ℝ) : ℂ) * I) - R (τ + y * I)) / ((cl σ * s : ℝ) * I) := by
  have h0 : cl σ * s ≠ 0 := (mul_pos hσ hs).ne'
  have h1 := dq_mem (h := h) hy hs hys σ τ
  have h2 := dq_cont₁ hd hy hs hys σ τ
  exact seg_int (a := (τ : ℂ)) (y := y) (r := cl σ * s) hd h1 h0 h2

lemma dq_zero {y s σ τ : ℝ} (hσ : cl σ = 0) : dq R y s σ τ = deriv R (τ + y * I) := by
  rw [dq, hσ]; simp only [zero_mul, add_zero]
  rw [intervalIntegral.integral_const]; simp

lemma dq_per (hd : DifferentiableOn ℂ R (S h)) (hp : ∀ z ∈ S h, R (z + 1) = R z) {y s σ τ : ℝ} (hy : 0 < y) (hs : 0 < s) (hys : y + s < h) : dq R y s σ (τ + 1) = dq R y s σ τ := by
  rw [dq, dq]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [← deriv_per hd hp (dq_mem hy hs hys σ τ u)]; congr 1; push_cast; ring

lemma heights_ne (hi : ∀ z ∈ S δ, ∀ w ∈ S δ, R z = R w → ∃ n : ℤ, w = z + n) {a b y y' : ℝ} (k1 : 0 < y) (k2 : y < y') (k3 : y' < δ) : R (a + y' * I) - R (b + y * I) ≠ 0 := fun h0 => by
  obtain ⟨n, hn⟩ := hi _ (line_mem (k1.trans k2) k3 a) _ (line_mem k1 (k2.trans k3) b) (sub_eq_zero.1 h0)
  have := congrArg Complex.im hn
  simp at this; linarith

/-- the first homotopy -/
lemma htpy_dq (hd : DifferentiableOn ℂ R (S h)) (hp : ∀ z ∈ S h, R (z + 1) = R z) (hne : ∀ z ∈ S h, deriv R z ≠ 0) (hδ : δ ≤ h)
    (hi : ∀ z ∈ S δ, ∀ w ∈ S δ, R z = R w → ∃ n : ℤ, w = z + n) {y s : ℝ} (hy : 0 < y) (hs : 0 < s) (hys : y + s < δ) :
    FreeHtpy {0}ᶜ (fun t : ℝ => deriv R (t + y * I)) (fun t : ℝ => (R (t + ((y + s : ℝ) : ℂ) * I) - R (t + y * I)) / (s * I)) := by
  have hys' : y + s < h := by linarith
  have c0 : cl 0 = 0 := cl_id (left_mem_Icc.2 zero_le_one)
  have c1 : cl 1 = 1 := cl_id (right_mem_Icc.2 zero_le_one)
  have hc : Continuous fun p : ℝ × ℝ => dq R y s p.1 p.2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun (p : ℝ × ℝ) u => deriv R ((p.2 : ℂ) + ((y + cl p.1 * s * cl u : ℝ) : ℂ) * I)) (dq_cont hd hy hs hys') 0 1
  refine ⟨fun w => dq R y s w.re w.im, (hc.comp (by fun_prop : Continuous fun w : ℂ => (w.re, w.im))).continuousOn, fun w _ => ?_, fun t _ => ?_, fun t _ => ?_, fun t _ => ?_⟩
  · rw [mem_compl_singleton_iff]; beta_reduce
    rcases (cl_mem w.re).1.eq_or_lt with h0 | h0
    · rw [dq_zero h0.symm]; exact hne _ (line_mem hy (by linarith) _)
    · rw [dq_eq hd hy hs hys' h0]
      have b := mul_pos h0 hs
      have c : cl w.re * s ≤ s := mul_le_of_le_one_left hs.le (cl_mem w.re).2
      exact div_ne_zero (heights_ne hi hy (by linarith) (by linarith)) (mul_ne_zero (by exact_mod_cast b.ne') I_ne_zero)
  · have e1 : (t * I : ℂ).re = 0 := by simp
    have e2 : (t * I : ℂ).im = t := by simp
    beta_reduce; rw [e1, e2, dq_zero c0]
  · have e1 : (1 + t * I : ℂ).re = 1 := by simp
    have e2 : (1 + t * I : ℂ).im = t := by simp
    beta_reduce; rw [e1, e2, dq_eq hd hy hs hys' (by rw [c1]; exact one_pos), c1, one_mul]
  · have e1 : (t + I : ℂ).re = (t : ℂ).re := by simp
    have e2 : (t + I : ℂ).im = (t : ℂ).im + 1 := by simp
    beta_reduce; rw [e1, e2, dq_per hd hp hy hs hys']

/-- **Hopf's argument.** The turning number is a sum of two winding numbers. -/
lemma two_point (hd : DifferentiableOn ℂ R (S h)) (hp : ∀ z ∈ S h, R (z + 1) = R z) (hne : ∀ z ∈ S h, deriv R z ≠ 0) (hδ : δ ≤ h)
    (hi : ∀ z ∈ S δ, ∀ w ∈ S δ, R z = R w → ∃ n : ℤ, w = z + n) {y₁ y₂ : ℝ} (h1 : 0 < y₁) (h12 : y₁ < y₂) (h2 : y₂ < δ) :
    wind (fun t : ℝ => deriv R (t + y₁ * I)) 0 = wind (fun t : ℝ => R (t + y₂ * I)) (R (y₁ * I)) + wind (fun t : ℝ => R (t + y₁ * I)) (R (y₂ * I)) := by
  set s := y₂ - y₁ with hs
  have hs0 : 0 < s := sub_pos.2 h12
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have key := htpy_dq hd hp hne hδ hi h1 hs0 (by linarith)
  rw [show y₁ + s = y₂ by rw [hs]; ring] at key
  have e1 := key.wind_eq (x := 0) (by simp)
  -- the logarithm on the square
  obtain ⟨L, L1, L2⟩ := exists_log_square (H := fun w => R (w.im + y₂ * I) - R (w.re + y₁ * I))
    (((hd.continuousOn.comp_continuous (f := fun w : ℂ => (w.im : ℂ) + y₂ * I) (by fun_prop) fun w => line_mem (by linarith) (by linarith) _).sub
      (hd.continuousOn.comp_continuous (f := fun w : ℂ => (w.re : ℂ) + y₁ * I) (by fun_prop) fun w => line_mem h1 (by linarith) _)).continuousOn)
    fun w _ => heights_ne hi h1 h12 h2
  have hIs : (s : ℂ) * I ≠ 0 := mul_ne_zero hsc I_ne_zero
  have m1 : ∀ t ∈ Icc (0 : ℝ) 1, (t + t * I : ℂ) ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 := fun t ht => sq_mem ht ht
  have m2 : ∀ t ∈ Icc (0 : ℝ) 1, (1 + t * I : ℂ) ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 := fun t ht => by simpa using sq_mem (right_mem_Icc.2 zero_le_one) ht
  have m3 : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 := fun t ht => by simpa using sq_mem ht (left_mem_Icc.2 zero_le_one)
  have e2 := wind_eq (J := fun t : ℝ => (R (t + y₂ * I) - R (t + y₁ * I)) / (s * I)) (q := 0) (L := fun t : ℝ => L (t + t * I) - log (s * I))
    ((L1.comp (by fun_prop) m1).sub continuousOn_const) fun t ht => by
      rw [exp_sub, exp_log hIs, L2 _ (m1 t ht), sub_zero]; simp
  have e3 := wind_eq (J := fun t : ℝ => R (t + y₂ * I)) (q := R (y₁ * I)) (L := fun t : ℝ => L (1 + t * I)) (L1.comp (by fun_prop) m2) fun t ht => by
      rw [L2 _ (m2 t ht)]
      have : R (1 + y₁ * I) = R (y₁ * I) := by rw [add_comm]; exact hp _ (by simpa using line_mem h1 (by linarith) 0)
      simp [this]
  have e4 := wind_eq (J := fun t : ℝ => R (t + y₁ * I)) (q := R (y₂ * I)) (L := fun t : ℝ => L t + π * I) ((L1.comp (by fun_prop) m3).add continuousOn_const) fun t ht => by
      rw [exp_add, L2 _ (m3 t ht), exp_pi_mul_I]; simp
  rw [e1]
  refine mul_left_cancel₀ two_pi_I_ne_zero ?_
  rw [mul_add, ← e2, ← e3, ← e4]
  simp only [ofReal_one, ofReal_zero, one_mul, zero_mul, add_zero]; ring

end GeneralMultibrot.CanonicalCoreArea

/- Degree-neutral source adapted from Kaarel Kurik, Apache-2.0.
   Pinned source 1927e00ddc59c199d6968d699b3ab8f20c5e8296,
   MovingA and MoriB. Actual motion supplies both coarse directions. -/
module
public import GeneralMultibrot.ActualMotionDiskCoarse
@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function
open scoped Real ComplexConjugate
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualMotionDiskBoundary
open GeneralMultibrot.UnboundedDiskMetric.Pick
set_option maxHeartbeats 1800000
def dD (u v : ℂ) : ℝ := Real.log ((1 + ‖φ v u‖) / (1 - ‖φ v u‖))
lemma dD_eq (u v : ℂ): dD u v=dd u v:=by
  rw [dD,pd_eq_φ,←dd,dd_comm]
lemma dD_comm (u v:ℂ):dD u v=dD v u:=by rw [dD_eq,dD_eq,dd_comm]
lemma dD_zero (u:ℂ):dD u 0=Real.log (E u):=by
  rw [dD_eq,dd_comm,ActualMotionQuasisymmetry.dd_zero_formula,E]
lemma dD_tri {u v w:ℂ}(hu:‖u‖<1)(hv:‖v‖<1)(hw:‖w‖<1):
    dD u w≤dD u v+dD v w:=by simpa only [dD_eq] using dd_tri hu hv hw
lemma φ_bound {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) {T : ℝ} (hT : 0 ≤ T)
    (h : ‖u - v‖ ^ 2 ≤ T * ((1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2))) : 1 / (2 * (1 + T)) ≤ 1 - ‖φ v u‖ := by
  have hP := mul_pos (pos hu) (pos hv)
  have h1 := φ_sq hv hu
  rw [sq_one_sub] at h1
  have h2 : 1 / (1 + T) ≤ 1 - ‖φ v u‖ ^ 2 := by
    rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h3 := φ_lt hv hu
  have h4 := norm_nonneg (φ v u)
  have h5 : 1 - ‖φ v u‖ ^ 2 ≤ 2 * (1 - ‖φ v u‖) := by nlinarith
  rw [show 1 / (2 * (1 + T)) = 1 / (1 + T) / 2 by field_simp]
  linarith

lemma sq_of_dD {u v : ℂ} {M : ℝ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) (h : dD u v ≤ M) :
    ‖u - v‖ ^ 2 ≤ Real.exp M * ((1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2)) := by
  have h1 := φ_lt hv hu
  have h0 := norm_nonneg (φ v u)
  have h2 : (1 + ‖φ v u‖) / (1 - ‖φ v u‖) ≤ Real.exp M := by
    rwa [← Real.log_le_iff_le_exp (div_pos (by linarith) (by linarith))]
  have h3 := φ_sq hv hu
  have hd := norm_pos_iff.2 (den_ne hv hu)
  have h4 : ‖u - v‖ ^ 2 = ‖φ v u‖ ^ 2 * ‖1 - conj v * u‖ ^ 2 := by
    rw [φ, norm_div, div_pow, div_mul_cancel₀ _ (by positivity)]
  rw [eq_div_iff (by positivity)] at h3
  rw [← h3, h4, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [div_le_iff₀ (by linarith)] at h2
  nlinarith [Real.exp_pos M]

lemma dD_of_sq {u v : ℂ} {T : ℝ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) (hT : 0 ≤ T)
    (h : ‖u - v‖ ^ 2 ≤ T * ((1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2))) : dD u v ≤ Real.log (4 * (1 + T)) := by
  have h1 := φ_bound hu hv hT h
  have h2 := φ_lt hv hu
  have h0 := norm_nonneg (φ v u)
  refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
  rw [div_le_iff₀ (by linarith)]
  rw [div_le_iff₀ (by positivity)] at h1
  nlinarith

/-- a coarse quasi-isometry of the hyperbolic disk that moves the center by a bounded distance -/
structure QI (C : ℝ) (g : ℂ → ℂ) : Prop where
  one_le : 1 ≤ C
  maps : ∀ x : ℂ, ‖x‖ < 1 → ‖g x‖ < 1
  up : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → dD (g x) (g y) ≤ C * (1 + dD x y)
  low : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → dD x y ≤ C * (1 + dD (g x) (g y))
  base : ∃ p : ℂ, ‖p‖ ≤ 1 / 3 ∧ ‖g p‖ ≤ 1 / 3

variable {C : ℝ} {g : ℂ → ℂ}

lemma dD_third {p : ℂ} (hp : ‖p‖ ≤ 1 / 3) : dD p 0 ≤ 1 := by
  have h0 := norm_nonneg p
  rw [dD_zero, E, Real.log_le_iff_le_exp (div_pos (by linarith) (by linarith)), div_le_iff₀ (by linarith)]
  nlinarith [Real.add_one_le_exp (1 : ℝ)]

lemma QI.depth (G : QI C g) {x : ℂ} (hx : ‖x‖ < 1) : 1 - ‖g x‖ ≤ Real.exp 4 * (1 - ‖x‖) ^ (1 / C) := by
  obtain ⟨p, hp, hp'⟩ := G.base
  have hC := G.one_le
  have h00 : ‖(0 : ℂ)‖ < 1 := by simp
  have hp1 : ‖p‖ < 1 := by linarith
  have hgx := G.maps x hx
  have hgp := G.maps p hp1
  have h1 := dD_tri hx hp1 h00
  have h2 := dD_third hp
  have h3 := G.low x p hx hp1
  have h4 := dD_tri hgx h00 hgp
  have h5 := dD_third hp'
  rw [dD_comm] at h5
  have hX : 0 < 1 - ‖x‖ := by linarith
  have hY : 0 < 1 - ‖g x‖ := by linarith
  have h6 : -Real.log (1 - ‖x‖) ≤ dD x 0 := by
    rw [dD_zero, E, ← Real.log_inv]
    refine Real.log_le_log (by positivity) ?_
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by linarith [norm_nonneg x]) hX.le
  have h7 : dD (g x) 0 ≤ 1 - Real.log (1 - ‖g x‖) := by
    rw [dD_zero, E, Real.log_div (by positivity) hY.ne']
    have : Real.log (1 + ‖g x‖) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + ‖g x‖)
      linarith
    linarith
  have h8 : -Real.log (1 - ‖x‖) ≤ C * (4 - Real.log (1 - ‖g x‖)) := by
    have h9 : C * (1 + dD (g x) (g p)) ≤ C * (3 - Real.log (1 - ‖g x‖)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  have h9 : Real.log (1 - ‖g x‖) ≤ 4 + Real.log (1 - ‖x‖) * (1 / C) := by
    have hC0 : 0 < C := by linarith
    rw [mul_one_div, ← sub_le_iff_le_add', le_div_iff₀ hC0]; nlinarith
  rw [Real.rpow_def_of_pos hX, ← Real.exp_add]
  calc 1 - ‖g x‖ = Real.exp (Real.log (1 - ‖g x‖)) := (Real.exp_log hY).symm
    _ ≤ _ := Real.exp_le_exp.2 h9

/-- the constant in `near` -/
noncomputable def K (C : ℝ) : ℝ := 2 * Real.exp (C * (1 + Real.log 40) / 2) * Real.exp 4

lemma K_pos (C : ℝ) : 0 < K C := by unfold K; positivity

lemma QI.near (G : QI C g) {x y : ℂ} {ρ : ℝ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hxρ : 1 - ‖x‖ ≤ ρ) (hyρ : 1 - ‖y‖ ≤ ρ) (hd : dD x y ≤ Real.log 40) :
    ‖g x - g y‖ ≤ K C * ρ ^ (1 / C) := by
  have hC := G.one_le
  have hC' : 0 ≤ 1 / C := by positivity
  set B := Real.exp 4 * ρ ^ (1 / C) with hB
  have dep : ∀ z : ℂ, ‖z‖ < 1 → 1 - ‖z‖ ≤ ρ → 1 - ‖g z‖ ^ 2 ≤ 2 * B := fun z hz hzρ => by
    have h1 := G.depth hz
    have h2 : (1 - ‖z‖) ^ (1 / C) ≤ ρ ^ (1 / C) := Real.rpow_le_rpow (by linarith) hzρ hC'
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos 4).le
    have h4 := G.maps z hz
    nlinarith [norm_nonneg (g z)]
  have hgx := G.maps x hx
  have hgy := G.maps y hy
  have h1 := sq_of_dD hgx hgy ((G.up x y hx hy).trans (mul_le_mul_of_nonneg_left (add_le_add_right hd 1) (by linarith)))
  have h2 := dep x hx hxρ
  have h3 := dep y hy hyρ
  have p1 := Pick.pos hgx
  have p2 := Pick.pos hgy
  have hB0 : 0 ≤ B := by linarith
  have h4 : ‖g x - g y‖ ^ 2 ≤ (K C * ρ ^ (1 / C)) ^ 2 := by
    calc _ ≤ _ := h1
      _ ≤ Real.exp (C * (1 + Real.log 40)) * ((2 * B) * (2 * B)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 p2.le (by linarith)) (Real.exp_pos _).le
      _ = _ := by
        rw [show C * (1 + Real.log 40) = C * (1 + Real.log 40) / 2 + C * (1 + Real.log 40) / 2 by ring, Real.exp_add, hB, K]; ring
  have h5 : 0 ≤ K C * ρ ^ (1 / C) := by
    have : K C * ρ ^ (1 / C) = 2 * Real.exp (C * (1 + Real.log 40) / 2) * B := by rw [K, hB]; ring
    rw [this]; positivity
  exact le_of_sq_le_sq h4 h5

/-- points on a radius of depth `s` -/
lemma norm_rad {η : ℂ} (hη : ‖η‖ = 1) {s : ℝ} (hs : s ≤ 1) : ‖((1 - s : ℝ) : ℂ) * η‖ = 1 - s := by
  rw [norm_mul, hη, mul_one, norm_real, Real.norm_of_nonneg (by linarith)]

lemma dD40 {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) (h : ‖u - v‖ ^ 2 ≤ 9 * ((1 - ‖u‖) * (1 - ‖v‖))) : dD u v ≤ Real.log 40 := by
  have h1 := dD_of_sq (T := 9) hu hv (by norm_num) (h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (by nlinarith [norm_nonneg u]) (by nlinarith [norm_nonneg v]) (by linarith) (Pick.pos hu).le) (by norm_num)))
  rwa [show (4 * (1 + 9) : ℝ) = 40 by norm_num] at h1

/-- the constant in `radial` -/
noncomputable def Λ (C : ℝ) : ℝ := K C * 2 ^ (1 / C) / (2 ^ (1 / C) - 1)

lemma two_rpow (hC : 1 ≤ C) : (1 : ℝ) < 2 ^ (1 / C) := Real.one_lt_rpow (by norm_num) (by positivity)

lemma Λ_pos (hC : 1 ≤ C) : 0 < Λ C := by
  have := two_rpow hC
  exact div_pos (mul_pos (K_pos C) (by linarith)) (by linarith)

lemma QI.radial (G : QI C g) {η : ℂ} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ1 : ρ ≤ 1 / 2) (n : ℕ) : ∀ s : ℝ, 0 < s → s ≤ ρ → ρ ≤ 2 ^ n * s →
    ‖g (((1 - s : ℝ) : ℂ) * η) - g (((1 - ρ : ℝ) : ℂ) * η)‖ ≤ K C * ρ ^ (1 / C) + Λ C * (ρ ^ (1 / C) - s ^ (1 / C)) := by
  have hC := G.one_le
  have hC' : 0 ≤ 1 / C := by positivity
  have h2 := two_rpow hC
  have hΛ := Λ_pos hC
  have step : ∀ s t : ℝ, 0 < s → s ≤ t → t ≤ 2 * s → t ≤ 1 / 2 → dD (((1 - s : ℝ) : ℂ) * η) (((1 - t : ℝ) : ℂ) * η) ≤ Real.log 40 := fun s t hs hst hts ht => by
    have n1 := norm_rad hη (s := s) (by linarith)
    have n2 := norm_rad hη (s := t) (by linarith)
    refine dD40 (by rw [n1]; linarith) (by rw [n2]; linarith) ?_
    rw [n1, n2, ← sub_mul, norm_mul, hη, mul_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, sq_abs]
    nlinarith
  induction n with
  | zero =>
    intro s hs hsρ h
    rw [pow_zero, one_mul] at h
    obtain rfl := le_antisymm hsρ h
    rw [sub_self, sub_self, norm_zero, mul_zero, add_zero]
    exact mul_nonneg (K_pos C).le (Real.rpow_nonneg hs.le _)
  | succ n ih =>
    intro s hs hsρ h
    by_cases hc : ρ ≤ 2 * s
    · have h1 := G.near (ρ := ρ) (by rw [norm_rad hη (by linarith)]; linarith) (by rw [norm_rad hη (by linarith)]; linarith) (by rw [norm_rad hη (by linarith)]; linarith)
        (by rw [norm_rad hη (by linarith)]; linarith) (step s ρ hs hsρ hc hρ1)
      have h3 := Real.rpow_le_rpow hs.le hsρ hC'
      have h4 := mul_nonneg hΛ.le (sub_nonneg.2 h3)
      linarith
    · push Not at hc
      have h1 := G.near (ρ := 2 * s) (by rw [norm_rad hη (by linarith)]; linarith) (by rw [norm_rad hη (by linarith)]; linarith) (by rw [norm_rad hη (by linarith)]; linarith)
        (by rw [norm_rad hη (by linarith)]; linarith) (step s (2 * s) hs (by linarith) le_rfl (by linarith))
      have h3 := ih (2 * s) (by linarith) hc.le (by rw [pow_succ] at h; linarith)
      have h4 : K C * (2 * s) ^ (1 / C) = Λ C * ((2 * s) ^ (1 / C) - s ^ (1 / C)) := by
        have : (2 : ℝ) ^ (1 / C) - 1 ≠ 0 := by linarith
        rw [Real.mul_rpow zero_le_two hs.le, Λ]; field_simp
      have h5 := norm_sub_le_norm_sub_add_norm_sub (g (((1 - s : ℝ) : ℂ) * η)) (g (((1 - 2 * s : ℝ) : ℂ) * η)) (g (((1 - ρ : ℝ) : ℂ) * η))
      linarith

/-- two points close to each other and to the circle -/
lemma QI.shallow (G : QI C g) {ρ : ℝ} (hρ1 : ρ ≤ 1 / 4) {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (haρ : 1 - ‖a‖ ≤ ρ) (hbρ : 1 - ‖b‖ ≤ ρ) (hab : ‖a - b‖ ≤ ρ) :
    ‖g a - g b‖ ≤ (3 * K C + 2 * Λ C) * ρ ^ (1 / C) := by
  have hC := G.one_le
  have hρ : 0 < ρ := by linarith
  have one : ∀ a : ℂ, ‖a‖ < 1 → 1 - ‖a‖ ≤ ρ → ∃ a' : ℂ, ‖a'‖ = 1 - ρ ∧ ‖a - a'‖ ≤ ρ ∧ ‖g a - g a'‖ ≤ (K C + Λ C) * ρ ^ (1 / C) := fun a ha haρ => by
    have h0 : 0 < ‖a‖ := by linarith
    have h0c : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    set η := a / ‖a‖ with hη
    have hη1 : ‖η‖ = 1 := by rw [hη, norm_div, norm_real, norm_norm, div_self h0.ne']
    have h1 : ((1 - (1 - ‖a‖) : ℝ) : ℂ) * η = a := by rw [sub_sub_cancel, hη, mul_div_cancel₀ _ h0c]
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (ρ / (1 - ‖a‖)) (one_lt_two : (1 : ℝ) < 2)
    have h2 := G.radial hη1 (ρ := ρ) (by linarith) n (1 - ‖a‖) (by linarith) haρ (by rw [div_lt_iff₀ (by linarith)] at hn; exact hn.le)
    rw [h1] at h2
    refine ⟨_, norm_rad hη1 (s := ρ) (by linarith), ?_, h2.trans ?_⟩
    · nth_rw 1 [← h1]
      rw [← sub_mul, norm_mul, hη1, mul_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    · have h3 := mul_nonneg (Λ_pos hC).le (Real.rpow_nonneg (by linarith : 0 ≤ 1 - ‖a‖) (1 / C))
      linarith
  obtain ⟨a', a1, a2, a3⟩ := one a ha haρ
  obtain ⟨b', b1, b2, b3⟩ := one b hb hbρ
  have h1 : ‖a' - b'‖ ≤ 3 * ρ := by
    have e : a' - b' = -(a - a') + (a - b) + (b - b') := by ring
    rw [e]
    have := norm_add₃_le (a := -(a - a')) (b := a - b) (c := b - b')
    rw [norm_neg] at this; linarith
  have h2 := G.near (x := a') (y := b') (ρ := ρ) (by rw [a1]; linarith) (by rw [b1]; linarith) (by rw [a1]; linarith) (by rw [b1]; linarith)
    (dD40 (by rw [a1]; linarith) (by rw [b1]; linarith) (by rw [a1, b1]; nlinarith [norm_nonneg (a' - b')]))
  have e : g a - g b = (g a - g a') + (g a' - g b') + -(g b - g b') := by ring
  rw [e]
  have := norm_add₃_le (a := g a - g a') (b := g a' - g b') (c := -(g b - g b'))
  rw [norm_neg] at this; linarith

/-- the choice of the depth -/
lemma exists_depth (hC : 1 ≤ C) {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 4 ∧ A * ρ ^ (1 / C) ≤ ε := by
  have h0 : 0 < (ε / A) ^ C := Real.rpow_pos_of_pos (div_pos hε hA) _
  refine ⟨min (1 / 4) ((ε / A) ^ C), by positivity, min_le_left _ _, ?_⟩
  have h1 : (min (1 / 4) ((ε / A) ^ C)) ^ (1 / C) ≤ ((ε / A) ^ C) ^ (1 / C) := Real.rpow_le_rpow (by positivity) (min_le_right _ _) (by positivity)
  rw [← Real.rpow_mul (div_pos hε hA).le, mul_one_div_cancel (by linarith), Real.rpow_one] at h1
  calc _ ≤ A * (ε / A) := mul_le_mul_of_nonneg_left h1 hA.le
    _ = ε := by field_simp


open GeneralMultibrot.CenterBasinChart GeneralMultibrot.ActualMotionQuasisymmetry
open GeneralMultibrot.Slod

lemma norm_sub_le_two_pd {x y:ℂ}(hx:‖x‖<1)(hy:‖y‖<1):
    ‖x-y‖≤2*pd x y:=by
  have hden:0<‖1-conj x*y‖:=norm_pos_iff.2 (den_ne hx hy)
  have hh:‖1-conj x*y‖≤2:=by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one,norm_mul,RCLike.norm_conj]
    nlinarith [mul_nonneg (norm_nonneg x) (show 0≤1-‖y‖ by linarith)]
  rw [←pd_eq_φ,φ,norm_div,norm_sub_rev y x,←mul_div_assoc]
  apply (le_div_iff₀ hden).2
  nlinarith [mul_nonneg (norm_nonneg (x-y)) (show 0≤2-‖1-conj x*y‖ by linarith)]

/-- Uniform Euclidean modulus of continuity of the genuine disk conjugacy,
    with no assumed Mori or quasiconformal distortion axiom. -/
theorem actual_motion_disk_uniform :
    ∀ ε:ℝ,0<ε→∃ δ:ℝ,0<δ∧∀ (M:Motion) (s:ℂ),‖s‖≤1/2→
      ∀ {U V:Set ℂ} {z w:ℂ},IsOpen U→Uᶜ.Nonempty→IsOpen V→
      ∀ (B:BasinDisc U z) (D:BasinDisc V w),M.H s '' U=V→
      ∀ p p':ℂ,‖p‖≤1/3→‖p'‖≤1/3→M.H s (B.ψ p)=D.ψ p'→
      ∀ x y:ℂ,‖x‖<1→‖y‖<1→‖x-y‖≤δ→
      ‖D.φ (M.H s (B.ψ x))-D.φ (M.H s (B.ψ y))‖≤ε:=by
  intro ε hε
  obtain ⟨C,hC,hCoarse⟩:=actual_motion_disk_coarse_both
  obtain ⟨ρ,hρ,hρ1,hρε⟩:=exists_depth hC (A:=3*K C+2*Λ C) (by linarith [K_pos C,Λ_pos hC]) hε
  let ε' := min (1/2) (ε/2)
  have hε' : 0<ε':=by dsimp [ε'];positivity
  have hε'1:ε'<1:=(min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨η,hη,hη1,hPd⟩:=actual_motion_disk_pd_small ε' hε' hε'1
  let δ:=ρ*η/2
  refine ⟨δ,by dsimp [δ];positivity,?_⟩
  intro M s hs U V z w hU hUn hV B D hMV p p' hp hp' hpp x y hx hy hxy
  let g:=fun a:ℂ=>D.φ (M.H s (B.ψ a))
  have hg (a:ℂ)(ha:‖a‖<1):‖g a‖<1:=
    mem_ball_zero_iff.1 (D.normφ.mapsTo (hMV ▸ mem_image_of_mem _ (B.ψbij.mapsTo (mem_ball_zero_iff.2 ha))))
  have hp1:‖p‖<1:=hp.trans_lt (by norm_num)
  have hp1':‖p'‖<1:=hp'.trans_lt (by norm_num)
  have hgp:g p=p':=by dsimp [g];rw [hpp];exact D.inv.1 (mem_ball_zero_iff.2 hp1')
  have G:QI C g:=by
    refine ⟨hC,hg,?_,?_,⟨p,hp,by rwa [hgp]⟩⟩
    · intro x y hx hy
      simpa only [dD_eq,g] using (hCoarse M s hs hU hUn hV B D hMV x y hx hy).1
    · intro x y hx hy
      simpa only [dD_eq,g] using (hCoarse M s hs hU hUn hV B D hMV x y hx hy).2
  by_cases hdeep:ρ/2≤1-‖x‖
  · have hpdx:pd x y≤η:=by
      apply (pd_relative_upper hx hy).trans
      apply (div_le_iff₀ (by linarith)).2
      dsimp [δ] at hxy
      nlinarith [mul_nonneg hη.le (show 0≤1-‖x‖-ρ/2 by linarith)]
    have h:=hPd M s hs hU hUn hV B D hMV x y hx hy hpdx
    change pd (g x) (g y)≤ε' at h
    have hB:‖g x-g y‖≤2*ε':=(norm_sub_le_two_pd (hg x hx) (hg y hy)).trans (mul_le_mul_of_nonneg_left h (by norm_num))
    exact hB.trans (by dsimp [ε'];linarith [min_le_right (1/2:ℝ) (ε/2)])
  · have hδρ:δ≤ρ/2:=by dsimp [δ];nlinarith [mul_nonneg hρ.le (show 0≤1-η by linarith)]
    have hxyρ:‖x-y‖≤ρ:=hxy.trans (by linarith)
    have hxρ:1-‖x‖≤ρ:=by linarith
    have hyρ:1-‖y‖≤ρ:=by linarith [norm_sub_norm_le x y,hxy.trans hδρ]
    exact (G.shallow hρ1 hx hy hxρ hyρ hxyρ).trans hρε

end GeneralMultibrot.ActualMotionDiskBoundary

/-
Degree-free holomorphic half-plane estimates and recurrence on the unit
circle, adapted from Kaarel Kurik, mandelbrot-mlc, RayLA.lean,
pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296 (Apache-2.0).
The actual Green potential on a disk in the exterior is the real part of
an actual holomorphic logarithm of the dynamic Böttcher map.
-/
module

public import GeneralMultibrot.RationalRayLanding
public import Mathlib.Analysis.Complex.Schwarz

noncomputable section

@[expose] public section

open Set Filter Topology Metric Complex InnerProductSpace
open scoped ComplexConjugate
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.ExteriorCovering

namespace GeneralMultibrot.RayHarnack
set_option maxHeartbeats 500000

lemma add_conj_ne {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) : b + conj a ≠ 0 := fun h => by
  have := congrArg re h; simp at this; linarith

lemma sub_le_add_conj {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) : ‖b - a‖ ≤ ‖b + conj a‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
  simp only [sub_re, sub_im, add_re, add_im, conj_re, conj_im]
  nlinarith [mul_pos ha hb]

/-- **Schwarz-Pick at the center**, for a holomorphic map from a disk to the right half-plane. -/
theorem schwarz_half {F : ℂ → ℂ} {a z : ℂ} {R : ℝ} (hF : DifferentiableOn ℂ F (ball a R)) (hp : ∀ w ∈ ball a R, 0 < (F w).re) (hz : z ∈ ball a R) :
    ‖F z - F a‖ ≤ ‖z - a‖ / R * ‖F z + conj (F a)‖ := by
  have hR : 0 < R := pos_of_mem_ball hz
  have ha := hp a (mem_ball_self hR)
  let g : ℂ → ℂ := fun w => (F w - F a) / (F w + conj (F a))
  have hg : DifferentiableOn ℂ g (ball a R) := (hF.sub_const _).div (hF.add_const _) fun w hw => add_conj_ne ha (hp w hw)
  have h0 : g a = 0 := by simp [g]
  have hm : MapsTo g (ball a R) (closedBall (g a) 1) := fun w hw => by
    rw [h0, mem_closedBall_zero_iff, norm_div]
    exact div_le_one_of_le₀ (sub_le_add_conj ha (hp w hw)) (norm_nonneg _)
  have h1 := dist_le_div_mul_dist_of_mapsTo_ball hg hm hz
  rw [h0, dist_zero_right, dist_eq_norm, norm_div, div_le_iff₀ (norm_pos_iff.2 (add_conj_ne ha (hp z hz)))] at h1
  calc _ ≤ _ := h1
    _ = _ := by ring

lemma re_bounds {a b : ℂ} {d R : ℝ} (ha : 0 < a.re) (hb : 0 < b.re) (hd : 0 ≤ d) (hdR : d < R) (h : ‖b - a‖ ≤ d / R * ‖b + conj a‖) :
    (R - d) * b.re ≤ (R + d) * a.re ∧ (R - d) * a.re ≤ (R + d) * b.re := by
  have hR : 0 < R := hd.trans_lt hdR
  have h1 : R * ‖b - a‖ ≤ d * ‖b + conj a‖ := by
    calc _ ≤ R * (d / R * ‖b + conj a‖) := by gcongr
      _ = _ := by field_simp
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, mul_pow, Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply] at h2
  simp only [sub_re, sub_im, add_re, add_im, conj_re, conj_im] at h2
  have h3 : (R * (b.re - a.re)) ^ 2 ≤ (d * (b.re + a.re)) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hdR.le) (by linarith : 0 ≤ R + d)) (mul_self_nonneg (b.im - a.im))]
  have h4 := sq_le_sq.1 h3
  rw [abs_of_nonneg (by positivity : 0 ≤ d * (b.re + a.re)), abs_le] at h4
  constructor <;> linarith [h4.1, h4.2]

theorem exists_pow_near_one {l : ℂ} (hl : ‖l‖ = 1) {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, 0 < n ∧ ‖l ^ n - 1‖ < ε := by
  obtain ⟨x, -, φ, hφ, hx⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq (x := fun n : ℕ => l ^ n) fun n => by simp [hl]
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hx.cauchySeq ε hε
  have h1 := hN (N + 1) (by omega) N le_rfl
  have h2 : φ N < φ (N + 1) := hφ (Nat.lt_succ_self N)
  refine ⟨φ (N + 1) - φ N, by omega, ?_⟩
  simp only [Function.comp, dist_eq_norm] at h1
  have h3 : l ^ φ (N + 1) - l ^ φ N = l ^ φ N * (l ^ (φ (N + 1) - φ N) - 1) := by rw [mul_sub, ← pow_add, Nat.add_sub_cancel' h2.le, mul_one]
  rwa [h3, norm_mul, norm_pow, hl, one_pow, one_mul] at h1

/-- Positive harmonic Green potential on an exterior disk satisfies
Harnack via an actual analytic logarithm, so no abstract harmonic
conjugate assumption or general local-connectivity input is needed. -/
theorem green_harnack {d : ℕ} (hd : 2 ≤ d) {φ χ : ℂ × ℂ → ℂ}
    (C : GlobalChart d φ χ) {c : ℂ} (hc : c ∈ multibrotSet d)
    {a z : ℂ} {R : ℝ} (hB : ∀ w ∈ ball a R, 0 < greenPotential d c w)
    (hz : z ∈ ball a R) :
    (R - ‖z-a‖) * greenPotential d c z ≤ (R + ‖z-a‖) * greenPotential d c a := by
  let U := ball a R
  have hr : 0 < R := pos_of_mem_ball hz
  have ha : a ∈ U := mem_ball_self hr
  let : ContractibleSpace U := (convex_ball a R).contractibleSpace ⟨a,ha⟩
  have hsimply : IsSimplyConnected U := inferInstanceAs (SimplyConnectedSpace U)
  have hdom : ∀ w ∈ U, (c,w) ∈ dynamicalDomain d := by
    intro w hw
    change greenPotential d c 0 < greenPotential d c w
    rw [greenPotential_zero_of_mem hd hc]
    exact hB w hw
  have hφ : DifferentiableOn ℂ (fun w => φ (c,w)) U :=
    C.holo isOpen_ball (differentiableOn_const c) differentiableOn_id hdom
  have hφnorm : ∀ w ∈ U, ‖φ (c,w)‖ = Real.exp (greenPotential d c w) :=
    fun w hw => C.phi_norm _ (hdom w hw)
  have hne : ∀ w ∈ U, φ (c,w) ≠ 0 := fun w hw => norm_pos_iff.mp (hφnorm w hw ▸ Real.exp_pos _)
  obtain ⟨F,hF,he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsimply isOpen_ball hφ.continuousOn
    (by rintro ⟨w,hw,hzero⟩; exact hne w hw hzero)
  have he' : ∀ w ∈ U, Complex.exp (F w) = φ (c,w) := he
  have hFd : DifferentiableOn ℂ F U := by
    intro w hw
    have hh : (fun v => Complex.exp (F v)) =ᶠ[𝓝 w] fun v => φ (c,v) :=
      (show ∀ᶠ v in 𝓝 w, v∈U from isOpen_ball.mem_nhds hw).mono he'
    exact (HasDerivAt.of_comp_left (hF.continuousAt (isOpen_ball.mem_nhds hw))
      (Complex.hasDerivAt_exp (F w))
      (hφ.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
      (Complex.exp_ne_zero _) hh).differentiableAt.differentiableWithinAt
  have hG : ∀ w ∈ U, (F w).re = greenPotential d c w := by
    intro w hw
    have h := congrArg norm (he' w hw)
    rwa [Complex.norm_exp,hφnorm w hw,Real.exp_eq_exp] at h
  have hpos : ∀ w ∈ U, 0 < (F w).re := fun w hw => (hG w hw).symm ▸ hB w hw
  have h := (re_bounds (hpos a ha) (hpos z hz) (norm_nonneg _) (mem_ball_iff_norm.1 hz)
    (schwarz_half hFd hpos hz)).1
  rwa [hG _ hz,hG _ ha] at h

end GeneralMultibrot.RayHarnack

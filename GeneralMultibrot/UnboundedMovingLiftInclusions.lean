/- Degree-neutral radial comparison and actual lift inclusions,
source Moving.lean §15 (Jaswal 7.4), pinned Kurik Apache2.
Metric dD has already been proved equal to the actual disk metric. -/
module
public import GeneralMultibrot.UnboundedMovingActualPartA
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open scoped ComplexConjugate
open GeneralMultibrot.UnboundedCenterPick GeneralMultibrot.UnboundedMotionDisplaceAux
namespace GeneralMultibrot.UnboundedMovingLiftInclusions
set_option maxHeartbeats 1500000

lemma dD_ray {e : ℂ} (he : ‖e‖ = 1) {s t : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (hs : s < 1) :
    dD (s * e) (t * e) = dD (s * e) 0 - dD (t * e) 0 := by
  have hn : ∀ x : ℝ, 0 ≤ x → ‖(x : ℂ) * e‖ = x := fun x hx => by rw [norm_mul, he, mul_one, norm_real, Real.norm_of_nonneg hx]
  have hs0 := ht.trans hts
  have hst : 0 < 1 - s * t := by nlinarith
  have h1 : ‖φ (t * e) (s * e)‖ = (s - t) / (1 - s * t) := by
    have e1 : (s : ℂ) * e - t * e = ((s - t : ℝ) : ℂ) * e := by push_cast; ring
    have e2 : 1 - conj ((t : ℂ) * e) * (s * e) = ((1 - s * t : ℝ) : ℂ) := by
      have : conj e * e = 1 := by rw [mul_comm, mul_conj, normSq_eq_norm_sq, he]; norm_num
      rw [map_mul, conj_ofReal]; push_cast; linear_combination (-(t : ℂ) * s) * this
    rw [φ, e1, e2, norm_div, hn _ (by linarith), norm_real, Real.norm_of_nonneg hst.le]
  rw [dD_zero, dD_zero, E, E, hn s hs0, hn t ht, ← Real.log_div (by apply ne_of_gt; apply div_pos <;> linarith)
    (by apply ne_of_gt; apply div_pos <;> linarith), dD, h1]
  congr 1
  have h2 : 1 - s ≠ 0 := by linarith
  have h3 : 1 - t ≠ 0 := by linarith
  have h4 : 1 + t ≠ 0 := by linarith
  have h5 : 1 - s * t - (s - t) ≠ 0 := by have : 0 < (1 - s) * (1 + t) := by apply mul_pos <;> linarith
                                          apply ne_of_gt; linarith
  have h6 := hst.ne'
  rw [show 1 + (s - t) / (1 - s * t) = (1 - s * t + (s - t)) / (1 - s * t) by field_simp,
    show 1 - (s - t) / (1 - s * t) = (1 - s * t - (s - t)) / (1 - s * t) by field_simp, div_div_div_cancel_right₀ h6,
    div_div_div_eq, div_eq_div_iff h5 (mul_ne_zero h2 h4)]
  ring

lemma dD_ray_le {e : ℂ} (he : ‖e‖ = 1) {s t : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (ht1 : t < 1) (hs1 : s < 1) :
    dD (s * e) (t * e) ≤ |dD (s * e) 0 - dD (t * e) 0| := by
  rcases le_total t s with h | h
  · rw [dD_ray he ht h hs1]; exact le_abs_self _
  · rw [dD_comm, dD_ray he hs h ht1, abs_sub_comm]; exact le_abs_self _

lemma ray_ivt {F : ℂ → ℂ} (hF : ContinuousOn F (ball 0 1)) (h0 : F 0 = 0) {v : ℂ} (hv : v ∈ ball (0 : ℂ) 1) {c : ℝ} (hc : 0 ≤ c)
    (hcv : c ≤ ‖F v‖) : ∃ t ∈ Icc (0 : ℝ) 1, ‖F (t * v)‖ = c := by
  have h1 : ContinuousOn (fun t : ℝ => ‖F (t * v)‖) (Icc 0 1) := by
    refine (hF.comp (f := fun t : ℝ => (t : ℂ) * v) (by fun_prop) fun t ht => ?_).norm
    rw [mem_ball_zero_iff] at hv ⊢
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1]; nlinarith [ht.2, ht.1, norm_nonneg v]
  exact intermediate_value_Icc zero_le_one h1 ⟨by simpa [h0] using hc, by simpa using hcv⟩

/-- **(7.4)**, the hyperbolic part: a circle `|u| = 1 - α` and its image are compared with the circle `|u| = 1 - b` along radii. The
constant depends only on `q` and `C`. -/
lemma circle_compare (q : ℕ) {C : ℝ} (hC : 1 ≤ C) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (h g : ℂ → ℂ) (b ρ : ℝ), ContinuousOn g (ball 0 1) →
    (∀ u ∈ ball (0 : ℂ) 1, h u ∈ ball (0 : ℂ) 1) → (∀ u ∈ ball (0 : ℂ) 1, g u ∈ ball (0 : ℂ) 1) →
    (∀ u ∈ ball (0 : ℂ) 1, g (h u) = u) → (∀ u ∈ ball (0 : ℂ) 1, h (g u) = u) → h 0 = 0 → g 0 = 0 →
    (∀ u ∈ ball (0 : ℂ) 1, ∀ v ∈ ball (0 : ℂ) 1, dD (h u) (h v) ≤ q * (1 + dD u v) ∧ dD u v ≤ q * (1 + dD (h u) (h v))) →
    0 < b → b ≤ 1 / 2 → Real.exp (-ρ) / C ≤ b → b ≤ C * Real.exp (-ρ) →
    (∀ u : ℂ, ‖u‖ = 1 - b → ρ - C ≤ dD (h u) 0 ∧ dD (h u) 0 ≤ ρ + C) → ∀ α : ℝ, 0 < α → α < 1 → ∀ u ∈ ball (0 : ℂ) 1,
      (‖u‖ = 1 - α → 1 - ‖h u‖ ≤ K * b * Real.exp (q * |Real.log (b / α)|)) ∧
      (‖h u‖ = 1 - α → 1 - ‖u‖ ≤ K * b * Real.exp (q * |Real.log (b / α)|)) := by
  have hlC := Real.log_nonneg hC
  set D₀ := 1 + C + Real.log C with hD₀
  set K := 2 * C ^ 2 * Real.exp (C + q * (1 + D₀)) with hK
  have hK1 : 1 ≤ K := by
    have : 1 ≤ Real.exp (C + q * (1 + D₀)) := Real.one_le_exp (by positivity)
    nlinarith
  refine ⟨K, hK1, fun h g b ρ hgc hhm hgm hgh hhg h0 hg0 hq hb hb2 hρ1 hρ2 hcirc α hα hα1 u hu => ?_⟩
  have hC0 : 0 < C := by linarith
  have hzD : ‖(0 : ℂ)‖ < 1 := by simp
  -- the logarithms
  have l1 : -ρ ≤ Real.log C + Real.log b := by
    rw [div_le_iff₀ hC0] at hρ1
    have := Real.log_le_log (Real.exp_pos _) hρ1
    rwa [Real.log_exp, Real.log_mul hb.ne' hC0.ne', add_comm] at this
  have l2 : Real.log b ≤ Real.log C - ρ := by
    have := Real.log_le_log hb hρ2
    rwa [Real.log_mul hC0.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  have l3 : Real.log (b / α) = Real.log b - Real.log α := Real.log_div hb.ne' hα.ne'
  set X := |Real.log (b / α)| with hX
  have x1 : Real.log b - Real.log α ≤ X := l3 ▸ le_abs_self _
  have x2 : -(Real.log b - Real.log α) ≤ X := l3 ▸ neg_le_abs _
  have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  -- distances from the origin
  have o1 : ∀ (y : ℂ) (β : ℝ), 0 < β → ‖y‖ = 1 - β → -Real.log β ≤ dD y 0 ∧ dD y 0 ≤ -Real.log β + 1 := fun y β hβ hy => by
    have h1 := dD_zero_bounds (u := y) (by linarith)
    rw [hy, sub_sub_cancel, one_div, Real.log_inv, Real.log_div two_ne_zero hβ.ne'] at h1
    constructor <;> linarith [h1.1, h1.2]
  -- the conclusion from a lower bound of the distance
  have o2 : ∀ y : ℂ, ‖y‖ < 1 → ρ - (C + Real.log C) - q * (1 + (D₀ + X)) ≤ dD y 0 → 1 - ‖y‖ ≤ K * b * Real.exp (q * X) := fun y hy hd => by
    have h1 := hd.trans (dD_zero_bounds hy).2
    have hp : 0 < 1 - ‖y‖ := by linarith
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hp] at h1
    have e1 : Real.exp (ρ - (C + Real.log C) - q * (1 + (D₀ + X))) * (Real.exp (Real.log C) * Real.exp (C + q * (1 + D₀)) * Real.exp (q * X) * Real.exp (-ρ)) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff]; ring
    rw [Real.exp_log hC0] at e1
    set P := C * Real.exp (C + q * (1 + D₀)) * Real.exp (q * X) * Real.exp (-ρ) with hP
    have hP0 : 0 < P := by positivity
    have h2 : 1 - ‖y‖ ≤ 2 * P := by
      calc 1 - ‖y‖ = Real.exp (ρ - (C + Real.log C) - q * (1 + (D₀ + X))) * (1 - ‖y‖) * P := by linear_combination (-(1 - ‖y‖)) * e1
        _ ≤ 2 * P := by gcongr
    refine h2.trans ?_
    have h3 : Real.exp (-ρ) ≤ b * C := by rwa [div_le_iff₀ hC0] at hρ1
    calc 2 * P ≤ 2 * (C * Real.exp (C + q * (1 + D₀)) * Real.exp (q * X) * (b * C)) := by rw [hP]; gcongr
      _ = K * b * Real.exp (q * X) := by rw [hK]; ring
  have hu1 := mem_D.1 hu
  constructor
  · intro hun
    have hu0 : 0 < ‖u‖ := by linarith
    set e : ℂ := u / ‖u‖ with he
    have hne : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
    have hen : ‖e‖ = 1 := by rw [he, norm_div, norm_real, norm_norm, div_self hu0.ne']
    have hue : ((1 - α : ℝ) : ℂ) * e = u := by rw [← hun, he, mul_div_cancel₀ _ hne]
    set y : ℂ := ((1 - b : ℝ) : ℂ) * e with hy
    have hyn : ‖y‖ = 1 - b := by rw [hy, norm_mul, hen, mul_one, norm_real, Real.norm_of_nonneg (by linarith)]
    have hyD : y ∈ ball (0 : ℂ) 1 := mem_D.2 (by linarith)
    have d1 : dD u y ≤ D₀ + X := by
      have := dD_ray_le hen (s := 1 - α) (t := 1 - b) (by linarith) (by linarith) (by linarith) (by linarith)
      rw [hue, ← hy] at this
      refine this.trans (abs_le.2 ?_)
      have a1 := o1 u α hα hun; have a2 := o1 y b hb hyn
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    have d2 : dD (h u) (h y) ≤ q * (1 + (D₀ + X)) := (hq u hu y hyD).1.trans (by gcongr)
    have d3 := dD_tri (mem_D.1 (hhm y hyD)) (mem_D.1 (hhm u hu)) hzD
    rw [dD_comm (h y) (h u)] at d3
    exact o2 _ (mem_D.1 (hhm u hu)) (by linarith [(hcirc y hyn).1])
  · intro hun
    have hu0 : 0 < ‖h u‖ := by linarith
    set e : ℂ := h u / ‖h u‖ with he
    have hne : (‖h u‖ : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
    have hen : ‖e‖ = 1 := by rw [he, norm_div, norm_real, norm_norm, div_self hu0.ne']
    have hue : ((1 - α : ℝ) : ℂ) * e = h u := by rw [← hun, he, mul_div_cancel₀ _ hne]
    have hn : ∀ x : ℝ, 0 ≤ x → ‖(x : ℂ) * e‖ = x := fun x hx => by rw [norm_mul, hen, mul_one, norm_real, Real.norm_of_nonneg hx]
    -- a point of the image circle on the radius through `h u`
    obtain ⟨t, ht0, ht1, htn⟩ : ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ ‖g (t * e)‖ = 1 - b := by
      set β := Real.exp (-(q * (1 + (-Real.log b + 1)) + 1)) with hβ
      have hlb : Real.log b ≤ 0 := Real.log_nonpos hb.le (by linarith)
      have hβ0 : 0 < β := Real.exp_pos _
      have hq0 : (0 : ℝ) ≤ q * (1 + (-Real.log b + 1)) := by apply mul_nonneg (Nat.cast_nonneg q); linarith
      have hβ1 : β < 1 := by rw [hβ, Real.exp_lt_one_iff]; linarith
      have hvn := hn (1 - β) (by linarith)
      have hvD : ((1 - β : ℝ) : ℂ) * e ∈ ball (0 : ℂ) 1 := mem_D.2 (by rw [hvn]; linarith)
      have h2 : 1 - b ≤ ‖g (((1 - β : ℝ) : ℂ) * e)‖ := by
        by_contra! hcon
        have h3 := (hq _ (hgm _ hvD) 0 zero_D).1
        rw [hhg _ hvD, h0] at h3
        have h4 := (o1 _ β hβ0 hvn).1
        rw [hβ, Real.log_exp] at h4
        have h5 : dD (g (((1 - β : ℝ) : ℂ) * e)) 0 ≤ -Real.log b + 1 := by
          refine (dD_zero_bounds (mem_D.1 (hgm _ hvD))).2.trans ?_
          have : Real.log (2 / (1 - ‖g (((1 - β : ℝ) : ℂ) * e)‖)) ≤ Real.log (2 / b) :=
            Real.log_le_log (div_pos two_pos (by linarith [mem_D.1 (hgm _ hvD)])) (by gcongr; linarith)
          rw [Real.log_div two_ne_zero hb.ne'] at this; linarith
        have h6 : (q : ℝ) * (1 + dD (g (((1 - β : ℝ) : ℂ) * e)) 0) ≤ q * (1 + (-Real.log b + 1)) := by gcongr
        linarith
      obtain ⟨t, ht, htn⟩ := ray_ivt hgc hg0 hvD (by linarith) h2
      refine ⟨t * (1 - β), mul_nonneg ht.1 (by linarith), by nlinarith [ht.1, ht.2], ?_⟩
      rw [← htn]; congr 2; push_cast; ring
    set y := g (t * e) with hy
    have hvn := hn t ht0
    have hvD : (t : ℂ) * e ∈ ball (0 : ℂ) 1 := mem_D.2 (by rw [hvn]; exact ht1)
    have hyD : y ∈ ball (0 : ℂ) 1 := hgm _ hvD
    have hhy : h y = t * e := hhg _ hvD
    have d1 : dD (h u) (h y) ≤ D₀ + X := by
      have := dD_ray_le hen (s := 1 - α) (t := t) ht0 (by linarith) ht1 (by linarith)
      rw [hue, ← hhy] at this
      refine this.trans (abs_le.2 ?_)
      have a1 := o1 (h u) α hα hun; have a2 := hcirc y htn
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    have d2 : dD u y ≤ q * (1 + (D₀ + X)) := (hq u hu y hyD).2.trans (by gcongr)
    have d3 := dD_tri (mem_D.1 hyD) hu1 hzD
    rw [dD_comm y u] at d3
    exact o2 _ hu1 (by linarith [(o1 y b hb htn).1])

/-- **(7.4)** from the comparison of circles, by connectedness -/
lemma inclusions {h g : ℂ → ℂ} (hhc : ContinuousOn h (ball 0 1)) (hgc : ContinuousOn g (ball 0 1))
    (hhm : ∀ u ∈ ball (0 : ℂ) 1, h u ∈ ball (0 : ℂ) 1) (hgm : ∀ u ∈ ball (0 : ℂ) 1, g u ∈ ball (0 : ℂ) 1)
    (hgh : ∀ u ∈ ball (0 : ℂ) 1, g (h u) = u) (hhg : ∀ u ∈ ball (0 : ℂ) 1, h (g u) = u) (h0 : h 0 = 0) (hg0 : g 0 = 0)
    {α α' : ℝ} (hα : 0 < α) (hαα : α ≤ α')
    (H : α < 1 → ∀ u ∈ ball (0 : ℂ) 1, (‖u‖ = 1 - α → 1 - ‖h u‖ ≤ α') ∧ (‖h u‖ = 1 - α → 1 - ‖u‖ ≤ α')) :
    MapsTo h (ball 0 (1 - α')) (ball 0 (1 - α)) ∧ ∀ u ∈ ball (0 : ℂ) 1, h u ∈ ball (0 : ℂ) (1 - α') → u ∈ ball (0 : ℂ) (1 - α) := by
  have hsm : ∀ {v : ℂ} {t : ℝ}, v ∈ ball (0 : ℂ) 1 → t ∈ Icc (0 : ℝ) 1 → ‖(t : ℂ) * v‖ ≤ ‖v‖ := fun {v t} _ ht => by
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1]; exact mul_le_of_le_one_left (norm_nonneg v) ht.2
  constructor
  · intro u hu
    rw [mem_ball_zero_iff] at hu ⊢
    by_contra! hcon
    have hα1 : α < 1 := by linarith [norm_nonneg u]
    have huD : u ∈ ball (0 : ℂ) 1 := mem_D.2 (by linarith)
    obtain ⟨t, ht, htn⟩ := ray_ivt hhc h0 huD (by linarith) hcon
    have h1 := hsm huD ht
    have := (H hα1 _ (mem_D.2 (h1.trans_lt (mem_D.1 huD)))).2 htn
    linarith
  · intro u huD hu
    rw [mem_ball_zero_iff] at hu ⊢
    by_contra! hcon
    have hα1 : α < 1 := by linarith [norm_nonneg (h u)]
    have hvD := hhm u huD
    obtain ⟨t, ht, htn⟩ := ray_ivt hgc hg0 hvD (c := 1 - α) (by linarith) (by rw [hgh u huD]; exact hcon)
    have h1 := hsm hvD ht
    have htD : (t : ℂ) * h u ∈ ball (0 : ℂ) 1 := mem_D.2 (h1.trans_lt (mem_D.1 hvD))
    have := (H hα1 _ (hgm _ htD)).1 htn
    rw [hhg _ htD] at this
    linarith


lemma lift_inclusions {q : ℕ} {C Kc Q₀ A₀ L b ρ a P : ℝ} (hKc : ∀ (h g : ℂ → ℂ) (b ρ : ℝ), ContinuousOn g (ball 0 1) →
    (∀ u ∈ ball (0 : ℂ) 1, h u ∈ ball (0 : ℂ) 1) → (∀ u ∈ ball (0 : ℂ) 1, g u ∈ ball (0 : ℂ) 1) →
    (∀ u ∈ ball (0 : ℂ) 1, g (h u) = u) → (∀ u ∈ ball (0 : ℂ) 1, h (g u) = u) → h 0 = 0 → g 0 = 0 →
    (∀ u ∈ ball (0 : ℂ) 1, ∀ v ∈ ball (0 : ℂ) 1, dD (h u) (h v) ≤ q * (1 + dD u v) ∧ dD u v ≤ q * (1 + dD (h u) (h v))) →
    0 < b → b ≤ 1 / 2 → Real.exp (-ρ) / C ≤ b → b ≤ C * Real.exp (-ρ) →
    (∀ u : ℂ, ‖u‖ = 1 - b → ρ - C ≤ dD (h u) 0 ∧ dD (h u) 0 ≤ ρ + C) → ∀ α : ℝ, 0 < α → α < 1 → ∀ u ∈ ball (0 : ℂ) 1,
      (‖u‖ = 1 - α → 1 - ‖h u‖ ≤ Kc * b * Real.exp (q * |Real.log (b / α)|)) ∧
      (‖h u‖ = 1 - α → 1 - ‖u‖ ≤ Kc * b * Real.exp (q * |Real.log (b / α)|))) (hK0 : 0 ≤ Kc)
    {k : ℝ} (hk : 0 < k) (hb : b = Q₀ * L * A₀ / k) (hβ : 1 ≤ Q₀ * L * A₀) (ha : 1 ≤ a) (haP : a ≤ P)
    (hP : Kc * (Q₀ * L * A₀) ^ (q + 1) * a ^ q ≤ P) {h g : ℂ → ℂ} (hhc : ContinuousOn h (ball 0 1)) (hgc : ContinuousOn g (ball 0 1))
    (hhm : ∀ u ∈ ball (0 : ℂ) 1, h u ∈ ball (0 : ℂ) 1) (hgm : ∀ u ∈ ball (0 : ℂ) 1, g u ∈ ball (0 : ℂ) 1)
    (hgh : ∀ u ∈ ball (0 : ℂ) 1, g (h u) = u) (hhg : ∀ u ∈ ball (0 : ℂ) 1, h (g u) = u) (h0 : h 0 = 0) (hg0 : g 0 = 0)
    (hq : ∀ u ∈ ball (0 : ℂ) 1, ∀ v ∈ ball (0 : ℂ) 1, dD (h u) (h v) ≤ q * (1 + dD u v) ∧ dD u v ≤ q * (1 + dD (h u) (h v)))
    (hb2 : b ≤ 1 / 2) (hρ1 : Real.exp (-ρ) / C ≤ b) (hρ2 : b ≤ C * Real.exp (-ρ))
    (hcirc : ∀ u : ℂ, ‖u‖ = 1 - b → ρ - C ≤ dD (h u) 0 ∧ dD (h u) 0 ≤ ρ + C) :
    MapsTo h (ball 0 (1 - P / k)) (ball 0 (1 - a / k)) ∧
      ∀ u ∈ ball (0 : ℂ) 1, h u ∈ ball (0 : ℂ) (1 - P / k) → u ∈ ball (0 : ℂ) (1 - a / k) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by rw [hb]; positivity
  have hα : 0 < a / k := by positivity
  refine inclusions hhc hgc hhm hgm hgh hhg h0 hg0 hα (by gcongr) fun hα1 u hu => ?_
  have key : Kc * b * Real.exp (q * |Real.log (b / (a / k))|) ≤ P / k := by
    have h1 : b / (a / k) = Q₀ * L * A₀ / a := by rw [hb]; field_simp
    have h2 : |Real.log (b / (a / k))| ≤ Real.log (Q₀ * L * A₀ * a) := by
      rw [h1, Real.log_div (by positivity) ha0.ne', Real.log_mul (by positivity) ha0.ne', abs_le]
      constructor <;> linarith [Real.log_nonneg hβ, Real.log_nonneg ha]
    have h3 : Real.exp (q * |Real.log (b / (a / k))|) ≤ (Q₀ * L * A₀ * a) ^ q := by
      rw [← Real.exp_log (show 0 < (Q₀ * L * A₀ * a) ^ q by positivity), Real.log_pow]
      exact Real.exp_le_exp.2 (by gcongr)
    calc _ ≤ Kc * b * (Q₀ * L * A₀ * a) ^ q := by gcongr
      _ = Kc * (Q₀ * L * A₀) ^ (q + 1) * a ^ q / k := by rw [hb, mul_pow, pow_succ]; ring
      _ ≤ P / k := by gcongr
  have h4 := hKc h g b ρ hgc hhm hgm hgh hhg h0 hg0 hq hb0 hb2 hρ1 hρ2 hcirc (a / k) hα hα1 u hu
  exact ⟨fun h => (h4.1 h).trans key, fun h => (h4.2 h).trans key⟩


end GeneralMultibrot.UnboundedMovingLiftInclusions

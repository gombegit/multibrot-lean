/- Actual disk paths with bounded accumulated argument, adapted from
Kurik MLC/Shorten.lean 2267, Apache-2.0, pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296. -/
module
public import GeneralMultibrot.UnboundedShortenArgument
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate ENNReal unitInterval
open GeneralMultibrot.UnboundedCuspTheory
namespace GeneralMultibrot.UnboundedShorten
set_option maxHeartbeats 1500000
lemma arg_close {u v : ℂ} {a b : ℝ} (hu : 1 / 2 ≤ ‖u‖) (h1 : u = ‖u‖ * exp (a * Complex.I))
    (h2 : v = ‖v‖ * exp (b * Complex.I)) : ‖exp (a * Complex.I) - exp (b * Complex.I)‖ ≤ 4 * ‖u - v‖ := by
  have e : (‖u‖ : ℂ) * (exp (a * Complex.I) - exp (b * Complex.I)) = (u - v) + ((‖v‖ - ‖u‖ : ℝ) : ℂ) * exp (b * Complex.I) := by
    push_cast; linear_combination -h1 + h2
  have h3 : ‖u‖ * ‖exp (a * Complex.I) - exp (b * Complex.I)‖ ≤ 2 * ‖u - v‖ := by
    calc _ = ‖(‖u‖ : ℂ) * (exp (a * Complex.I) - exp (b * Complex.I))‖ := by rw [norm_mul, norm_real, norm_norm]
      _ ≤ ‖u - v‖ + |‖v‖ - ‖u‖| := by
        rw [e]; refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs]
      _ ≤ _ := by have := abs_norm_sub_norm_le v u; rw [norm_sub_rev] at this; linarith
  nlinarith [norm_nonneg (exp (a * Complex.I) - exp (b * Complex.I))]

lemma abs_le_of_exp_close {x : ℝ} (hx : |x| ≤ 1) : |x| ≤ 2 * ‖exp (x * Complex.I) - 1‖ := by
  have h1 := Complex.norm_exp_I_mul_ofReal_sub_one x
  rw [mul_comm] at h1
  rw [h1, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
  have h2 : |x| / 4 ≤ |Real.sin (x / 2)| := by
    have h3 := Real.mul_abs_le_abs_sin (x := x / 2) (by rw [abs_div, abs_two]; linarith [Real.pi_gt_three])
    have h4 : (1 : ℝ) / 2 ≤ 2 / π := by rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_le_four]
    rw [abs_div, abs_two] at h3
    nlinarith [abs_nonneg x]
  linarith

/-- **Angle and length.** If `h` moves by at most `A` times the distance on steps of size `r₀`, along a path of length at
most `ℓ`, and stays outside `D(0,1/2)`, then its argument changes by at most `8 A ℓ`. -/

noncomputable def dir (z:ℂ):ℂ:=z/‖z‖

lemma dir_eq {u : ℂ} (hu : u ≠ 0) {a : ℝ} (h : u = ‖u‖ * exp (a * Complex.I)) : dir u = exp (a * Complex.I) := by
  have h1 : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hu
  rw [dir, div_eq_iff h1, mul_comm]; exact h

lemma dir_mul_exp {r : ℝ} (hr : 0 < r) (a : ℝ) : dir (r * exp (a * Complex.I)) = exp (a * Complex.I) := by
  have h1 : (r : ℂ) * exp (a * Complex.I) ≠ 0 := mul_ne_zero (by exact_mod_cast hr.ne') (exp_ne_zero _)
  refine dir_eq h1 ?_
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr.le]

lemma dir_close {u v : ℂ} (hu : 1 / 2 ≤ ‖u‖) (hv : v ≠ 0) : ‖dir u - dir v‖ ≤ 4 * ‖u - v‖ := by
  have hu0 : u ≠ 0 := norm_pos_iff.1 (by linarith)
  have h1 := (norm_mul_exp_arg_mul_I u).symm
  have h2 := (norm_mul_exp_arg_mul_I v).symm
  rw [dir_eq hu0 h1, dir_eq hv h2]
  exact arg_close hu h1 h2

lemma dir_of_ang {h : unitInterval → ℂ} (hc : Continuous h) (h0 : ∀ t, h t ≠ 0) {M : ℝ} (H : Ang h M) (s t : unitInterval) :
    ‖dir (h s) - dir (h t)‖ ≤ M := by
  obtain ⟨θ, h1, h2⟩ := exists_arg hc h0
  rw [dir_eq (h0 s) (h2 s), dir_eq (h0 t) (h2 t)]
  refine le_trans ?_ (H θ h1 h2 s t)
  have h3 : exp (θ s * Complex.I) - exp (θ t * Complex.I) = exp (θ t * Complex.I) * (exp (Complex.I * ((θ s - θ t : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← exp_add, mul_one]; congr 2; push_cast; ring
  rw [h3, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq (Real.norm_eq_abs _))


section Good
variable {Ω : Set ℂ} {g : ℤ → ℂ → ℂ}
def Good (Ω : Set ℂ) (g : ℤ → ℂ → ℂ) (p : ℂ → ℂ) (J : Set ℤ) (x y : ℂ) (M : ℝ) : Prop := ∃ Γ : Path x y, (∀ t, ‖Γ t‖<1) ∧ (∀ t, p (Γ t) ∈ Ω) ∧
  ∀ l ∈ J, (∀ t, g l (p (Γ t)) ≠ 0) ∧ Ang ((g l ∘ p) ∘ Γ) M

lemma Good.symm {p : ℂ → ℂ} {J : Set ℤ} {x y : ℂ} {M : ℝ} (h : Good Ω g p J x y M) : Good Ω g p J y x M := by
  obtain ⟨Γ, hB, h1, h2⟩ := h
  exact ⟨Γ.symm, fun t=>hB _, fun t => h1 _, fun l hl => ⟨fun t => (h2 l hl).1 _, (h2 l hl).2.symm⟩⟩

lemma Good.trans {p : ℂ → ℂ} {J : Set ℤ} {x y z : ℂ} {M M' : ℝ} (hM : 0 ≤ M) (hM' : 0 ≤ M') (h : Good Ω g p J x y M)
    (h' : Good Ω g p J y z M') : Good Ω g p J x z (M + M') := by
  obtain ⟨Γ, hB, h1, h2⟩ := h
  obtain ⟨Γ', hB', h1', h2'⟩ := h'
  have hr : ∀ t, (∃ s, (Γ.trans Γ') t = Γ s) ∨ ∃ s, (Γ.trans Γ') t = Γ' s := fun t => by
    have : (Γ.trans Γ') t ∈ range (Γ.trans Γ') := ⟨t, rfl⟩
    rw [Path.trans_range] at this
    rcases this with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact Or.inl ⟨s, hs.symm⟩
    · exact Or.inr ⟨s, hs.symm⟩
  refine ⟨Γ.trans Γ', fun t => ?_, fun t => ?_, fun l hl => ⟨fun t => ?_, Ang.trans hM hM' (h2 l hl).2 (h2' l hl).2⟩⟩
  · rcases hr t with ⟨s, hs⟩ | ⟨s, hs⟩ <;> rw [hs]
    · exact hB s
    · exact hB' s
  · rcases hr t with ⟨s, hs⟩ | ⟨s, hs⟩ <;> rw [hs]
    · exact h1 s
    · exact h1' s
  · rcases hr t with ⟨s, hs⟩ | ⟨s, hs⟩ <;> rw [hs]
    · exact (h2 l hl).1 s
    · exact (h2' l hl).1 s

lemma Good.mono {p : ℂ → ℂ} {J : Set ℤ} {x y : ℂ} {M M' : ℝ} (h : Good Ω g p J x y M) (hM : M ≤ M') : Good Ω g p J x y M' := by
  obtain ⟨Γ, hB, h1, h2⟩ := h
  exact ⟨Γ, hB, h1, fun l hl => ⟨(h2 l hl).1, (h2 l hl).2.mono hM⟩⟩

lemma Good.dir {p : ℂ → ℂ} (hp : ContinuousOn p (ball 0 1)) {J : Set ℤ} {x y : ℂ} {M : ℝ} (h : Good Ω g p J x y M) {l : ℤ} (hl : l ∈ J)
    (hg : ContinuousOn (g l) Ω) : ‖dir (g l (p x)) - dir (g l (p y))‖ ≤ M := by
  obtain ⟨Γ, hB, h1, h2⟩ := h
  have := dir_of_ang (hg.comp_continuous (hp.comp_continuous Γ.continuous (fun t=>mem_ball_zero_iff.2 (hB t))) h1) (h2 l hl).1 (h2 l hl).2 0 1
  simpa using this


end Good
end GeneralMultibrot.UnboundedShorten

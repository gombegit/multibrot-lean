/- Actual disk short argument loops, adapted from Kurik MLC/Shorten.lean,
pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296, Apache-2.0. -/
module
public import GeneralMultibrot.UnboundedShortenClosedLoop
public import GeneralMultibrot.UnboundedShortenGMap
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate ENNReal unitInterval
open GeneralMultibrot.UnboundedCuspTheory
namespace GeneralMultibrot.UnboundedShorten
set_option maxHeartbeats 1500000
def Ang (h : unitInterval → ℂ) (M : ℝ) : Prop := ∀ θ : unitInterval → ℝ, Continuous θ →
  (∀ t, h t = ‖h t‖ * exp (θ t * Complex.I)) → ∀ s t, |θ s - θ t| ≤ M

lemma Ang.mono {h : unitInterval → ℂ} {M M' : ℝ} (H : Ang h M) (hM : M ≤ M') : Ang h M' :=
  fun θ h1 h2 s t => (H θ h1 h2 s t).trans hM

lemma Ang.trans {x y z : ℂ} {γ : Path x y} {γ' : Path y z} {g : ℂ → ℂ} {M M' : ℝ} (hM : 0 ≤ M) (hM' : 0 ≤ M')
    (H : Ang (g ∘ γ) M) (H' : Ang (g ∘ γ') M') : Ang (g ∘ (γ.trans γ')) (M + M') := by
  intro θ h1 h2
  set φ : unitInterval → unitInterval := fun t => ⟨t / 2, by linarith [t.2.1], by linarith [t.2.2]⟩ with hφ
  set ψ : unitInterval → unitInterval := fun t => ⟨(1 + t) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩ with hψ
  have e1 : ∀ t, (γ.trans γ') (φ t) = γ t := fun t => by
    rw [Path.trans_apply, dite_eq_left (by simp only [φ]; linarith [t.2.2])]
    congr 1; ext; simp only [φ]; ring
  have e2 : ∀ t, (γ.trans γ') (ψ t) = γ' t := fun t => by
    rw [Path.trans_apply]
    split_ifs with h
    · have h0 : (t : ℝ) = 0 := le_antisymm (by simp only [ψ] at h; linarith) t.2.1
      have h0' : t = 0 := Subtype.ext h0
      subst h0'
      have h3 : (⟨2 * (ψ 0 : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨(ψ 0).2.1, h⟩⟩ : unitInterval) = 1 := by
        ext; simp [ψ]
      rw [h3, γ.target, γ'.source]
    · congr 1; ext; simp only [ψ]; ring
  have hφc : Continuous φ := by fun_prop
  have hψc : Continuous ψ := by fun_prop
  have a1 := H (θ ∘ φ) (h1.comp hφc) fun t => by have := h2 (φ t); simp only [Function.comp_apply, e1] at this ⊢; exact this
  have a2 := H' (θ ∘ ψ) (h1.comp hψc) fun t => by have := h2 (ψ t); simp only [Function.comp_apply, e2] at this ⊢; exact this
  have hmid : φ 1 = ψ 0 := by ext; simp [φ, ψ]
  -- every time lies in one half
  have hh : ∀ s, (∃ t, φ t = s) ∨ ∃ t, ψ t = s := fun s => by
    rcases le_total (s : ℝ) (1 / 2) with h | h
    · exact Or.inl ⟨⟨2 * s, by linarith [s.2.1], by linarith⟩, by ext; simp only [φ]; ring⟩
    · exact Or.inr ⟨⟨2 * s - 1, by linarith, by linarith [s.2.2]⟩, by ext; simp only [ψ]; ring⟩
  simp only [Function.comp_apply] at a1 a2
  intro s t
  rcases hh s with ⟨s, rfl⟩ | ⟨s, rfl⟩ <;> rcases hh t with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · linarith [a1 s t]
  · have := abs_sub_le (θ (φ s)) (θ (φ 1)) (θ (ψ t)); have := a1 s 1; have := a2 0 t; rw [hmid] at *; linarith
  · have := abs_sub_le (θ (ψ s)) (θ (φ 1)) (θ (φ t)); have := a1 1 t; have := a2 s 0; rw [hmid] at *; linarith
  · linarith [a2 s t]

lemma Ang.symm {x y : ℂ} {γ : Path x y} {g : ℂ → ℂ} {M : ℝ} (H : Ang (g ∘ γ) M) : Ang (g ∘ γ.symm) M := by
  intro θ h1 h2 s t
  have := H (θ ∘ unitInterval.symm) (h1.comp unitInterval.continuous_symm) (fun t => by
    have := h2 (unitInterval.symm t); simpa using this) (unitInterval.symm s) (unitInterval.symm t)
  simpa using this

lemma exists_arg {h : unitInterval → ℂ} (hc : Continuous h) (h0 : ∀ t, h t ≠ 0) :
    ∃ θ : unitInterval → ℝ, Continuous θ ∧ ∀ t, h t = ‖h t‖ * exp (θ t * Complex.I) := by
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨fun x : ℝ => h (projIcc 0 1 zero_le_one x), hc.comp continuous_projIcc⟩ : C(ℝ, ℂ))
    (a₀ := 0) (e₀ := log (h (projIcc 0 1 zero_le_one 0))) (exp_log (h0 _)) (fun x => by simpa using h0 _)
  have hF' : ∀ t : unitInterval, exp (F t) = h t := fun t => by
    have := congrFun hF (t : ℝ); simpa using this
  refine ⟨fun t => (F t).im, by fun_prop, fun t => ?_⟩
  rw [← hF' t, norm_exp, ofReal_exp, ← exp_add, re_add_im]


theorem closed_of_ang {S : Finset ℂ} {p : ℂ → ℂ} (hp : Univ ((S : Set ℂ)ᶜ) p) {Ω : Set ℂ} {x y : ℂ} (Γ : Path x y) (hΓB : ∀ t, ‖Γ t‖<1) (hxy : p x = p y)
    (hΩ : ∀ t, p (Γ t) ∈ Ω)
    (hg : ∀ w ∈ S, ∃ B δ g, GMap Ω w B δ g ∧ (∀ t, g (p (Γ t)) ≠ 0) ∧ Ang ((g ∘ p) ∘ Γ) 1) : x = y := by
  have hγ : Continuous fun t => p (Γ t) := hp.diff.continuousOn.comp_continuous Γ.continuous (fun t=>mem_ball_zero_iff.2 (hΓB t))
  have h := closed_lift hp (γ := ⟨_, hγ⟩) (by simpa using hxy) (fun t => hp.maps (mem_ball_zero_iff.2 (hΓB t))) (fun w hw => ?_) (Γ := Γ.toContinuousMap) hΓB (fun t => rfl)
  · simpa using h
  · obtain ⟨B, δ, g, hG, hne, hang⟩ := hg w hw
    obtain ⟨l, hl1, hl2⟩ := hG.log
    have hgc : Continuous fun t => g (p (Γ t)) := hG.diff.continuousOn.comp_continuous hγ hΩ
    obtain ⟨θ, hθ, hθ'⟩ := exists_arg hgc hne
    have hlc : Continuous fun t => l (p (Γ t)) := hl1.comp_continuous hγ hΩ
    refine ⟨fun t => θ t + (l (p (Γ t))).im, hθ.add (continuous_im.comp hlc), fun t => ?_, fun s t hst => ?_⟩
    · simp only [ContinuousMap.coe_mk]
      rw [hl2 _ (hΩ t), norm_mul, norm_exp]
      have e1 : exp (l (p (Γ t))) = Real.exp (l (p (Γ t))).re * exp ((l (p (Γ t))).im * Complex.I) := by
        rw [ofReal_exp, ← exp_add, re_add_im]
      have e2 := hθ' t
      calc g (p (Γ t)) * exp (l (p (Γ t))) = (‖g (p (Γ t))‖ * exp (θ t * Complex.I)) * (Real.exp (l (p (Γ t))).re * exp ((l (p (Γ t))).im * Complex.I)) := by
            rw [← e2, ← e1]
        _ = _ := by push_cast; rw [add_mul, exp_add]; ring
    · simp only [ContinuousMap.coe_mk] at hst
      simp only [hst]
      congr 1
      have h1 := hθ' s; have h2 := hθ' t
      simp only [hst] at h1
      have h3 : (‖g (p (Γ t))‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (hne t)
      have h4 : exp (θ s * Complex.I) = exp (θ t * Complex.I) := mul_left_cancel₀ h3 (h1.symm.trans h2)
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h4
      have h5 : θ s - θ t = 2 * π * m := by
        have : ((θ s : ℝ) : ℂ) = ((θ t + 2 * π * m : ℝ) : ℂ) := by
          have h6 := mul_right_cancel₀ Complex.I_ne_zero (hm.trans (by ring : (θ t : ℂ) * Complex.I + m * (2 * π * Complex.I) = (θ t + 2 * π * m) * Complex.I))
          rw [h6]; push_cast; ring
        have := ofReal_injective this; linarith
      have h6 := hang θ hθ hθ' s t
      rw [h5, abs_mul, abs_of_pos (by positivity)] at h6
      have h7 : |(m : ℝ)| < 1 := by nlinarith [Real.pi_gt_three, abs_nonneg (m : ℝ)]
      have h8 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h7)
      rw [h8] at h5; simp at h5; linarith

end GeneralMultibrot.UnboundedShorten

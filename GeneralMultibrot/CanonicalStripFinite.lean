/-
Private general-degree Multibrot. Source: Kurik mandelbrot-mlc
1927e00ddc59c199d6968d699b3ab8f20c5e8296, MLC/CoverA.lean strip_left,
Apache-2.0. Actual marked nonzero exterior coordinate and holomorphic
means force the low end to be the correct left end, and boundedness
of the physical exterior coordinate excludes all half-plane cases.
-/
module
public import GeneralMultibrot.CanonicalCollarEndCoverage
public import GeneralMultibrot.CanonicalDeckStrip
public import GeneralMultibrot.CanonicalWinding
public import Mathlib.Analysis.Real.Pi.Bounds
@[expose] public section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ComplexConjugate ENNReal
namespace GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalWinding
lemma const_of_exp_eq_one {f : ℂ → ℂ} {U : Set ℂ} (hU : IsPreconnected U) (hf : ContinuousOn f U)
    (he : ∀ z ∈ U, exp (f z) = 1) {x y : ℂ} (hx : x ∈ U) (hy : y ∈ U) : f x = f y := by
  have e := log_unique hU hf (L₂:=fun _ => 0) continuousOn_const
    (fun z hz => by rw [he z hz, exp_zero]) hx hy
  simpa [sub_eq_zero,eq_comm] using e

lemma re_of_exp {a b : ℂ} (e : exp a = b) : Real.exp a.re = ‖b‖ := by rw [← e, Complex.norm_exp]

theorem strip_left {Y : Set ℂ} {θ : ℂ → ℂ} (θd : DifferentiableOn ℂ θ Y)
    (θn : ∀ w ∈ Y, 1 < ‖θ w‖) {J : Set ℝ}
    (hJ : (∃ h > 0, J = Ioo 0 h) ∨ J = Ioi 0 ∨ J = Iio 0)
    {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q (re ⁻¹' J))
    (hqY : MapsTo q (re ⁻¹' J) Y)
    (hper : ∀ s : ℂ, s.re ∈ J → q (s + 2 * π * I) = q s)
    {ρ : ℝ} {Ψ : ℂ → ℂ} (H : Eqv J ρ Ψ)
    (hθΨ : ∀ ζ ∈ vstrip ρ, θ (q (Ψ ζ)) = exp ζ) :
    (J ⊆ Ioi 0) ∧ ToLeft J ρ Ψ ∧
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (re ⁻¹' J) ∧
      (∀ s ∈ re ⁻¹' J, exp (g s) = θ (q s)) ∧
      ∀ s : ℂ, s.re ∈ J → g (s+2*π*I) = g s + 2*π*I := by
  have hp := Real.two_pi_pos
  have hJo := H.J_open
  have hSo : IsOpen (re ⁻¹' J) := hJo.preimage continuous_re
  have hSc : Convex ℝ (re ⁻¹' J : Set ℂ) := H.J_conn.convex.linear_preimage Complex.reLm
  have hθq : DifferentiableOn ℂ (fun s => θ (q s)) (re ⁻¹' J) := θd.comp hq hqY
  have hθ0 : ∀ s ∈ re ⁻¹' J, θ (q s) ≠ 0 := fun s hs he => by
    have := θn _ (hqY hs)
    rw [he,norm_zero] at this
    linarith
  -- `Ψ` leaves the compact sets
  have hc : ∀ C ⊆ J, IsCompact C → ∃ η > 0, ∀ ζ ∈ vstrip ρ, ζ.re < η → (Ψ ζ).re ∉ C := by
    intro C hC hCc
    rcases C.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
    · exact ⟨1, one_pos, by simp [h0]⟩
    have hR : IsCompact (C ×ℂ Icc 0 (2 * π)) := hCc.reProdIm isCompact_Icc
    obtain ⟨z, hz, hmin⟩ := hR.exists_isMinOn ⟨(x : ℂ), by simpa [mem_reProdIm, hp.le] using hx⟩
      (hθq.continuousOn.mono (fun s (hs : s ∈ C ×ℂ Icc 0 (2 * π)) => hC hs.1)).norm
    have h1 := θn _ (hqY (hC hz.1))
    refine ⟨Real.log ‖θ (q z)‖, Real.log_pos h1, fun ζ hζ hη hmem => ?_⟩
    obtain ⟨n, hn⟩ := exists_shift (Ψ ζ)
    have h2 : ‖θ (q z)‖ ≤ ‖θ (q (Ψ ζ + n * (2 * π * I)))‖ := hmin (a := Ψ ζ + n * (2 * π * I)) ⟨by simpa using hmem, hn⟩
    rw [← H.eqv_int hζ, hθΨ _ (add_int_mem hζ n), exp_add_int_I, Complex.norm_exp] at h2
    have h3 := Real.exp_lt_exp.2 hη
    rw [Real.exp_log (by linarith)] at h3; linarith
  -- the logarithm
  have hsc : IsSimplyConnected (re ⁻¹' J : Set ℂ) := by
    obtain ⟨ζ, hζ⟩ : (vstrip ρ).Nonempty := ⟨((ρ / 2 : ℝ) : ℂ), by
      have := H.ρ_pos
      change (((ρ / 2 : ℝ) : ℂ)).re ∈ Ioo 0 ρ
      rw [ofReal_re]; constructor <;> linarith⟩
    have : ContractibleSpace (re ⁻¹' J : Set ℂ) := hSc.contractibleSpace ⟨Ψ ζ, H.maps ζ hζ⟩
    unfold IsSimplyConnected; infer_instance
  obtain ⟨g, hgc, hge⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc hSo hθq.continuousOn (by rintro ⟨s, hs, h⟩; exact hθ0 s hs h)
  have hge : ∀ s ∈ re ⁻¹' J, exp (g s) = θ (q s) := fun s hs => hge hs
  have hgd : DifferentiableOn ℂ g (re ⁻¹' J) := fun s hs => by
    have hlift : exp ∘ g =ᶠ[𝓝 s] fun z => θ (q z) :=
      Filter.eventually_of_mem (hSo.mem_nhds hs) fun z hz => hge z hz
    exact (HasDerivAt.of_comp_left (hgc.continuousAt (hSo.mem_nhds hs))
      (hasStrictDerivAt_exp (g s)).hasDerivAt
      (hθq.differentiableAt (hSo.mem_nhds hs)).hasDerivAt
      (exp_ne_zero _) hlift).differentiableAt.differentiableWithinAt
  have hpos : ∀ s ∈ re ⁻¹' J, 0 < (g s).re := fun s hs => by
    rw [← Real.one_lt_exp_iff, re_of_exp (hge s hs)]; exact θn _ (hqY hs)
  have hgΨ : ∀ ζ ∈ vstrip ρ, (g (Ψ ζ)).re = ζ.re := fun ζ hζ => by
    rw [← Real.exp_eq_exp, re_of_exp (hge _ (H.maps ζ hζ)), hθΨ ζ hζ, Complex.norm_exp]
  have hmemJ : ∀ s ∈ re ⁻¹' J, s + 2 * π * I ∈ re ⁻¹' J := fun s hs => by
    have : (s + 2 * π * I).re = s.re := by simp
    rw [mem_preimage, this]; exact hs
  have hw : ∀ s : ℂ, s.re ∈ J → g (s + 2 * π * I) = g s + 2 * π * I := by
    have h1 : ∀ ζ ∈ vstrip ρ, ∀ ζ' ∈ vstrip ρ, g (Ψ ζ) - ζ = g (Ψ ζ') - ζ' := fun ζ hζ ζ' hζ' =>
      const_of_exp_eq_one (f := fun ζ => g (Ψ ζ) - ζ) convex_vstrip.isPreconnected ((hgc.comp H.cont H.maps).sub continuousOn_id)
        (fun z hz => by rw [exp_sub, hge _ (H.maps z hz), hθΨ z hz, div_self (exp_ne_zero _)]) hζ hζ'
    have hζ : ((ρ / 2 : ℝ) : ℂ) ∈ vstrip ρ := by
      have := H.ρ_pos
      change (((ρ / 2 : ℝ) : ℂ)).re ∈ Ioo 0 ρ
      rw [ofReal_re]; constructor <;> linarith
    intro s hs
    have h2 := const_of_exp_eq_one (f := fun s => g (s + 2 * π * I) - g s) hSc.isPreconnected
      ((hgc.comp (by fun_prop) hmemJ).sub hgc) (fun z hz => by
        rw [exp_sub, hge _ (hmemJ z hz), hge z hz, hper z hz, div_self (hθ0 z hz)]) hs (H.maps _ hζ)
    have h3 := h1 (((ρ / 2 : ℝ) : ℂ) + 2 * π * I) (by have := add_int_mem hζ 1; rwa [Int.cast_one, one_mul] at this) _ hζ
    rw [← H.eqv _ hζ] at h2
    have h4 : g (Ψ (((ρ / 2 : ℝ) : ℂ) + 2 * π * I)) - g (Ψ ((ρ / 2 : ℝ) : ℂ)) = 2 * π * I := by linear_combination h3
    rw [h4] at h2; linear_combination h2
  -- positivity and smallness of the means
  have mpos : ∀ x ∈ J, 0 < ∫ y in (0 : ℝ)..2 * π, (g (x + y * I)).re := fun x hx => by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun y _ => hpos _ (by simpa using hx)) hp
    exact ContinuousOn.intervalIntegrable (continuous_re.comp_continuousOn (hgc.comp (by fun_prop) fun u hu => by simpa using hx))
  have mle : ∀ x ∈ J, ∀ η, (∀ y : ℝ, (g (x + y * I)).re ≤ η) → ∫ y in (0 : ℝ)..2 * π, (g (x + y * I)).re ≤ 2 * π * η := fun x hx η h => by
    have h1 := intervalIntegral.integral_mono_on (a := 0) (b := 2 * π) (μ := MeasureTheory.volume) hp.le
      (ContinuousOn.intervalIntegrable (continuous_re.comp_continuousOn (hgc.comp (by fun_prop) fun u hu => by simpa using hx)))
      (intervalIntegrable_const (c := η)) fun y _ => h y
    simpa using h1
  have shift := fun x hx x' hx' => mean_shift H.J_conn hgd hw (x := x) (x' := x') hx hx'
  -- the right end is impossible
  have hleft : ToLeft J ρ Ψ := by
    refine (H.ends hc).resolve_right fun hr => ?_
    have Hr := H.refl
    have hl' : ToLeft (Neg.neg ⁻¹' J) ρ (fun ζ => -(starRingEnd ℂ) (Ψ ζ)) := fun x hx => by
      obtain ⟨η, h1, h2⟩ := hr (-x) hx
      exact ⟨η, h1, fun ζ hζ h3 => by have := h2 ζ hζ h3; simp; linarith⟩
    obtain ⟨x, hx⟩ : J.Nonempty := by
      rcases hJ with ⟨h, h0, rfl⟩ | rfl | rfl
      · exact ⟨h / 2, by constructor <;> linarith⟩
      · exact ⟨1, one_pos (α := ℝ)⟩
      · exact ⟨-1, by simp⟩
    have hm := mpos x hx
    set m := ∫ y in (0 : ℝ)..2 * π, (g (x + y * I)).re with hmdef
    obtain ⟨x₁, hx₁, hcov⟩ := Hr.cover hl' (η := min (m / (4 * π)) ρ) (lt_min (by positivity) H.ρ_pos)
    -- a point of `J` to the right of `x` and of `-x₁`
    obtain ⟨x', hx', h1, h2⟩ : ∃ x' ∈ J, x ≤ x' ∧ -x₁ < x' := by
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hJo _ (show max x (-x₁) ∈ J by rcases max_choice x (-x₁) with h | h <;> rw [h]; exacts [hx, hx₁])
      refine ⟨max x (-x₁) + ε / 2, hb (by rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]; linarith), ?_, ?_⟩
      · linarith [le_max_left x (-x₁)]
      · linarith [le_max_right x (-x₁)]
    have h3 := mle x' hx' (m / (4 * π)) fun y => by
      obtain ⟨ζ, hζ, he⟩ := hcov (-(starRingEnd ℂ) (x' + y * I)) (by simpa using hx') (by simp; linarith)
      have he' : Ψ ζ = x' + y * I := (starRingEnd ℂ).injective (neg_injective he)
      rw [← he', hgΨ ζ (vstrip_mono (min_le_right _ _) hζ)]
      exact (hζ.2.trans_le (min_le_left _ _)).le
    have h4 := shift x hx x' hx'
    have h5 : 2 * π * (m / (4 * π)) = m / 2 := by field_simp; ring
    rw [h5] at h3
    have h6 : 2 * π * x ≤ 2 * π * x' := by gcongr
    linarith
  have hJ0 : J ⊆ Ioi 0 := by
    rcases hJ with ⟨h, h0, rfl⟩ | rfl | rfl
    · exact Ioo_subset_Ioi_self
    · exact subset_rfl
    · exfalso
      obtain ⟨x₁, hx₁, hcov⟩ := H.cover hleft H.ρ_pos
      set x' : ℝ := x₁ - 1 - ρ - |∫ y in (0 : ℝ)..2 * π, (g (((-1 : ℝ) : ℂ) + y * I)).re| with hx'
      have ha := abs_nonneg (∫ y in (0 : ℝ)..2 * π, (g (((-1 : ℝ) : ℂ) + y * I)).re)
      have ha' := le_abs_self (∫ y in (0 : ℝ)..2 * π, (g (((-1 : ℝ) : ℂ) + y * I)).re)
      have h0 := H.ρ_pos
      have hx₁' : x₁ < 0 := hx₁
      have h1 : x' ∈ Iio (0 : ℝ) := by change x' < 0; linarith
      have h2 := shift x' h1 (-1) (by simp)
      have h3 := mpos x' h1
      have h4 : 2 * π * x' ≤ 1 * x' := mul_le_mul_of_nonpos_right (by linarith [Real.pi_gt_three]) (le_of_lt h1)
      nlinarith [Real.pi_gt_three]
  exact ⟨hJ0, hleft, g, hgd, hge, hw⟩


/-- With a bounded physical exterior coordinate, the marked universal
annular chart is a genuine finite strip, not a puncture model. -/
theorem strip_finite {Y : Set ℂ} {θ : ℂ → ℂ} (θd : DifferentiableOn ℂ θ Y)
    (θn : ∀ w ∈ Y, 1 < ‖θ w‖) (hB : ∃ M : ℝ, ∀ w ∈ Y, ‖θ w‖ ≤ M)
    {J : Set ℝ} (hJ : Kind J) {q : ℂ → ℂ}
    (hq : DifferentiableOn ℂ q (re ⁻¹' J)) (hqY : MapsTo q (re ⁻¹' J) Y)
    (hper : ∀ s : ℂ, s.re ∈ J → q (s+2*π*I) = q s)
    {ρ : ℝ} {Ψ : ℂ → ℂ} (H : Eqv J ρ Ψ)
    (hθΨ : ∀ ζ ∈ vstrip ρ, θ (q (Ψ ζ)) = exp ζ) :
    (∃ h > 0, J = Ioo 0 h) ∧ ToLeft J ρ Ψ ∧
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (re ⁻¹' J) ∧
      (∀ s ∈ re ⁻¹' J, exp (g s) = θ (q s)) ∧
      ∀ s : ℂ, s.re ∈ J → g (s+2*π*I) = g s + 2*π*I := by
  obtain ⟨b0,b1,g,g1,g2,g3⟩ := strip_left θd θn hJ hq hqY hper H hθΨ
  refine ⟨?_,b1,g,g1,g2,g3⟩
  rcases hJ with h | rfl | rfl
  · exact h
  · obtain ⟨M,hM⟩ := hB
    have hgM : ∀ s : ℂ, 0 < s.re → (g s).re ≤ Real.log M := fun s hs => by
      have h1 := hM _ (hqY (show s ∈ re ⁻¹' Ioi 0 from hs))
      have h2 := re_of_exp (g2 s hs)
      rw [← h2] at h1
      rwa [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) h1)]
    set m := ∫ y in (0 : ℝ)..2 * π, (g (((1 : ℝ) : ℂ) + y * I)).re with hm
    set x : ℝ := 1 + |Real.log M - m / (2 * π)| + 1 with hx
    have hx0 : 0 < x := by positivity
    have h1 := mean_shift ordConnected_Ioi g1 g3 (x := x) (x' := 1) hx0 (one_pos : (0 : ℝ) < 1)
    have h2 : ∫ y in (0 : ℝ)..2 * π, (g ((x : ℂ) + y * I)).re ≤ 2 * π * Real.log M := by
      have h3 := intervalIntegral.integral_mono_on (a := 0) (b := 2 * π) (μ := MeasureTheory.volume) (by positivity)
        (ContinuousOn.intervalIntegrable (continuous_re.comp_continuousOn
          (g1.continuousOn.comp (by fun_prop) fun u hu => by simpa using hx0)))
        (intervalIntegrable_const (c := Real.log M)) fun y _ => hgM (x + y * I) (by simpa using hx0)
      simpa using h3
    have h4 := le_abs_self (Real.log M - m / (2 * π))
    have h5 : 2 * π * (m / (2 * π)) = m := by field_simp
    have h6 : 2 * π * (Real.log M - m / (2 * π) + 2) ≤ 2 * π * x := by gcongr; linarith
    have h6' : 2*π*Real.log M - m + 4*π ≤ 2*π*x := by
      calc
        _ = 2*π*(Real.log M - m/(2*π) + 2) := by linear_combination h5
        _ ≤ _ := h6
    rw [← hm] at h1
    exfalso
    linarith [Real.pi_pos]
  · exfalso
    have := b0 (show (-1:ℝ) ∈ Iio 0 by simp)
    norm_num at this

end GeneralMultibrot.CanonicalDeckStrip

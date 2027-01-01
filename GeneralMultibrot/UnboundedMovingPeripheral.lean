/- Genuine short lifted loops near a finite puncture. The lift is
nonclosed by removable singularity contradiction; its hyperbolic
distance is quantitatively small by the actual disk Schwarz-Pick. -/
module
public import GeneralMultibrot.UnboundedMotionLiftCompare
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedMotionLiftCompare
open GeneralMultibrot.UnboundedMotionDisplaceAux
open GeneralMultibrot.UnboundedCenterPick
namespace GeneralMultibrot.UnboundedMovingPeripheral
set_option maxHeartbeats 1500000

theorem actual_short_peripheral_loop {W : Set ℂ} {α w : ℂ} {π : ℂ → ℂ} (B : Based Wᶜ α π) (hW : IsOpen Wᶜ) (hw : w ∈ W) {σ : ℝ} (hσ : 0 < σ)
    (hsub : ball w σ \ {w} ⊆ Wᶜ) {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) (h1 : ‖π u - w‖ < Real.exp (-200) * σ) :
    ∃ u' ∈ ball (0 : ℂ) 1, π u = π u' ∧ u ≠ u' ∧ dD u u' < 1 / 10 := by
  set P : Set ℂ := {z | z.re < Real.log σ} with hP
  have hPo : IsOpen P := isOpen_lt continuous_re continuous_const
  have hPc : Convex ℝ P := convex_halfSpace_re_lt _
  have hexp : ∀ z ∈ P, w + exp z ∈ ball w σ \ {w} := fun z hz => by
    refine ⟨?_, fun h => exp_ne_zero z (by simp at h)⟩
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_exp]
    exact (Real.lt_log_iff_exp_lt hσ).1 hz
  have hne : π u - w ≠ 0 := fun h => B.maps u hu (by rw [sub_eq_zero.1 h]; exact hw)
  set z₀ := log (π u - w) with hz₀
  have hez : exp z₀ = π u - w := exp_log hne
  have hz₀re : z₀.re < Real.log σ - 200 := by
    rw [hz₀, log_re]
    have := Real.log_lt_log (norm_pos_iff.2 hne) h1
    rw [Real.log_mul (Real.exp_pos _).ne' hσ.ne', Real.log_exp] at this; linarith
  have hz₀P : z₀ ∈ P := by change z₀.re < Real.log σ; linarith
  obtain ⟨Φ, F1, F2, F3, F4⟩ := actual_lift_convex B.univ hW hPc (K := fun z : ℂ => w+exp z) (by fun_prop) (fun z hz => hsub (hexp z hz)) hz₀P hu
    (by rw [hez]; ring)
  have hΦd : DifferentiableOn ℂ Φ P := differentiableOn_of_lift hPo (f:=fun z : ℂ=>w+exp z) (by fun_prop) F1 F3
    (fun x hx=>⟨_,B.univ.deriv_ne _ (F2 hx),(B.diff.analyticAt (isOpen_ball.mem_nhds (F2 hx))).hasStrictDerivAt⟩)
  have hpi := Real.pi_lt_four
  have hpi0 := Real.pi_pos
  have hPper : ∀ z ∈ P, z + 2 * Real.pi * I ∈ P := fun z hz => by
    change (z + 2 * Real.pi * I).re < Real.log σ
    have : (z + 2 * Real.pi * I).re = z.re := by simp
    rw [this]; exact hz
  refine ⟨Φ (z₀ + 2 * Real.pi * I), F2 (hPper _ hz₀P), ?_, ?_, ?_⟩
  · rw [F3 _ (hPper _ hz₀P), exp_add, exp_two_pi_mul_I, mul_one, hez]; ring
  · -- otherwise the covering would extend over `w`
    intro hcon
    have hper : ∀ z ∈ P, Φ (z + 2 * Real.pi * I) = Φ z := B.lift_uniq hPc.isPreconnected
      (F1.comp (by fun_prop) hPper) F1 (fun z hz => F2 (hPper z hz))
      (fun z hz => by rw [F3 _ (hPper _ hz), F3 _ hz, exp_add, exp_two_pi_mul_I, mul_one]) hz₀P (by rw [F4]; exact hcon.symm)
    have hperN : ∀ (n : ℕ), ∀ z ∈ P, Φ (z + n * (2 * Real.pi * I)) = Φ z ∧ z + n * (2 * Real.pi * I) ∈ P := fun n => by
      induction n with
      | zero => intro z hz; simpa using hz
      | succ n ih =>
        intro z hz
        obtain ⟨a1, a2⟩ := ih z hz
        have e1 : z + (n + 1 : ℕ) * (2 * Real.pi * I) = z + n * (2 * Real.pi * I) + 2 * Real.pi * I := by push_cast; ring
        rw [e1, hper _ a2, a1]; exact ⟨rfl, hPper _ a2⟩
    have hexpeq : ∀ z ∈ P, ∀ z' ∈ P, exp z = exp z' → Φ z = Φ z' := fun z hz z' hz' h => by
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
      obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
      · rw [hn]; push_cast; exact (hperN m z' hz').1
      · have : z' = z + m * (2 * Real.pi * I) := by rw [hn]; push_cast; ring
        rw [this]; exact ((hperN m z hz).1).symm
    have hlogP : ∀ y ∈ ball w σ \ {w}, log (y - w) ∈ P := fun y hy => by
      change (log (y - w)).re < Real.log σ
      rw [log_re]
      exact Real.log_lt_log (norm_pos_iff.2 (sub_ne_zero.2 hy.2)) (mem_ball_iff_norm.1 hy.1)
    set Ψ : ℂ → ℂ := fun y => Φ (log (y - w)) with hΨ
    have hΨd : DifferentiableOn ℂ Ψ (ball w σ \ {w}) := fun y hy => by
      have hy0 : y - w ≠ 0 := sub_ne_zero.2 hy.2
      set Lg : ℂ → ℂ := fun x => log ((x - w) / (y - w)) + log (y - w) with hLg
      have hLy : Lg y = log (y - w) := by simp [hLg, div_self hy0]
      have hLd : DifferentiableAt ℂ Lg y := by
        refine DifferentiableAt.add_const _ (DifferentiableAt.clog (by fun_prop) ?_)
        rw [div_self hy0]; exact one_mem_slitPlane
      have hΦy : DifferentiableAt ℂ Φ (Lg y) := by rw [hLy]; exact hΦd.differentiableAt (hPo.mem_nhds (hlogP y hy))
      refine DifferentiableAt.differentiableWithinAt ((hΦy.comp y hLd).congr_of_eventuallyEq ?_)
      have hopen : IsOpen (ball w σ \ {w}) := isOpen_ball.sdiff isClosed_singleton
      filter_upwards [hopen.mem_nhds hy, hLd.continuousAt.preimage_mem_nhds (by rw [hLy]; exact hPo.mem_nhds (hlogP y hy))]
        with x hx hx'
      refine hexpeq _ (hlogP x hx) _ hx' ?_
      rw [exp_log (sub_ne_zero.2 hx.2), hLg, exp_add, exp_log hy0, exp_log (div_ne_zero (sub_ne_zero.2 hx.2) hy0),
        div_mul_cancel₀ _ hy0]
    have hΨD : ∀ y ∈ ball w σ \ {w}, Ψ y ∈ ball (0 : ℂ) 1 := fun y hy => F2 (hlogP y hy)
    have hΨπ : ∀ y ∈ ball w σ \ {w}, π (Ψ y) = y := fun y hy => by
      rw [hΨ, F3 _ (hlogP y hy), exp_log (sub_ne_zero.2 hy.2)]; ring
    have hrem := Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds w hσ) hΨd
      ⟨1, by rintro _ ⟨y, hy, rfl⟩; exact (mem_D.1 (hΨD y hy)).le⟩
    set Ψ' := Function.update Ψ w (limUnder (𝓝[≠] w) Ψ) with hΨ'
    have hwb : w ∈ ball w σ := mem_ball_self hσ
    have hΨ'ne : ∀ y, y ≠ w → Ψ' y = Ψ y := fun y hy => Function.update_of_ne hy _ _
    have hcw : ContinuousAt Ψ' w := hrem.continuousOn.continuousAt (isOpen_ball.mem_nhds hwb)
    have hpun : ∀ᶠ y in 𝓝[≠] w, y ∈ ball w σ \ {w} := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hwb)] with y a b using ⟨b, a⟩
    have hw1 : ‖Ψ' w‖ ≤ 1 := by
      refine le_of_tendsto (hcw.norm.tendsto.mono_left (nhdsWithin_le_nhds (s := {w}ᶜ))) ?_
      filter_upwards [hpun] with y hy
      rw [hΨ'ne y hy.2]; exact (mem_D.1 (hΨD y hy)).le
    have hin : ∀ t ∈ ball (0 : ℂ) 1, w + σ * t ∈ ball w σ := fun t ht => by
      rw [mem_ball_zero_iff] at ht
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hσ.le]; nlinarith
    have hσc : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
    have hle : ∀ y ∈ ball w σ, ‖Ψ' y‖ ≤ 1 := fun y hy => by
      by_cases h : y = w
      · rw [h]; exact hw1
      · rw [hΨ'ne y h]; exact (mem_D.1 (hΨD y ⟨hy, h⟩)).le
    have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
    have hw2 : ‖Ψ' w‖ < 1 := by
      by_contra! hcon
      have hEq:‖Ψ' w‖=1:=le_antisymm hw1 hcon
      have hMax:IsMaxOn (norm ∘ Ψ') (ball w σ) w:=fun y hy=>by simpa [Function.comp_def,hEq] using hle y hy
      have hh:=Complex.norm_eqOn_of_isPreconnected_of_isMaxOn (convex_ball _ _).isPreconnected isOpen_ball hrem hwb hMax (hin _ hhalf)
      have h3:w+σ*(1/2)≠w:=by simpa using hσc
      simp only [Function.comp_def,hEq,hΨ'ne _ h3] at hh
      change ‖Ψ (w+σ*(1/2))‖=1 at hh
      have hn:=mem_D.1 (hΨD _ ⟨hin _ hhalf,h3⟩)
      linarith
    have hlim : Tendsto (fun y => π (Ψ' y)) (𝓝[≠] w) (𝓝 (π (Ψ' w))) :=
      ((B.diff.differentiableAt (isOpen_ball.mem_nhds (mem_D.2 hw2))).continuousAt.tendsto.comp hcw.tendsto).mono_left nhdsWithin_le_nhds
    have hlim2 : Tendsto (fun y => π (Ψ' y)) (𝓝[≠] w) (𝓝 w) := by
      refine Tendsto.congr' ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
      filter_upwards [hpun] with y hy
      rw [hΨ'ne y hy.2, hΨπ y hy]; rfl
    have h4 := tendsto_nhds_unique hlim hlim2
    exact B.maps _ (mem_D.2 hw2) (by rw [h4]; exact hw)
  · -- the length
    have hin : ∀ t ∈ ball (0 : ℂ) 1, z₀ + 200 * t ∈ P := fun t ht => by
      rw [mem_ball_zero_iff] at ht
      change (z₀ + 200 * t).re < Real.log σ
      have h2 : (z₀ + 200 * t).re = z₀.re + 200 * t.re := by simp
      rw [h2]; have := (le_abs_self _).trans (abs_re_le_norm t); linarith
    set t₁ : ℂ := ((2 * Real.pi / 200 : ℝ) : ℂ) * I with ht₁
    have ht₁n : ‖t₁‖ = 2 * Real.pi / 200 := by
      rw [ht₁, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by positivity)]
    have ht₁D : ‖t₁‖ < 1 := by rw [ht₁n]; linarith
    have h2 := dD_pick (f := fun t => Φ (z₀ + 200 * t)) (hΦd.comp (by fun_prop) hin) (fun t ht => mem_D.1 (F2 (hin t (mem_D.2 ht))))
      ht₁D (v := 0) (by simp)
    have h3 : z₀ + 200 * t₁ = z₀ + 2 * Real.pi * I := by rw [ht₁]; push_cast; ring
    simp only [h3, mul_zero, add_zero, F4] at h2
    rw [dD_comm]
    refine h2.trans_lt ?_
    rw [dD_zero, E, ht₁n]
    have h5 : (1 + 2 * Real.pi / 200) / (1 - 2 * Real.pi / 200) ≤ 1.09 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have h6 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (1 + 2 * Real.pi / 200) / (1 - 2 * Real.pi / 200) from
      div_pos (by positivity) (by linarith))
    linarith


end GeneralMultibrot.UnboundedMovingPeripheral

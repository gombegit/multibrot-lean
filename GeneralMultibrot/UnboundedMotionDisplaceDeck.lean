/- Every boundary direction is accumulated on by the actual
finite-puncture deck orbit. Source Kurik Displace §3 (Apache-2.0). -/
module
public import GeneralMultibrot.UnboundedMotionDisplaceAux
public import GeneralMultibrot.UnboundedPunctureCharts
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped ComplexConjugate
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedPunctureCharts
open GeneralMultibrot.UnboundedMotionDisplaceAux GeneralMultibrot.UnboundedCenterPick
namespace GeneralMultibrot.UnboundedMotionDisplaceDeck
set_option maxHeartbeats 2600000
/-- a compact set of the domain is covered by a compact part of the disk -/
lemma compact_cover {Y : Set ℂ} {π : ℂ → ℂ} (H : Univ Y π) (hY : IsOpen Y) (hc : IsPreconnected Y) {K : Set ℂ} (hK : IsCompact K) (hKY : K ⊆ Y) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ K ⊆ π '' ball 0 ρ := by
  let R : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hR0 : ∀ n, 0 < R n := fun n => by
    have : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    simp only [R]; linarith
  have hR1 : ∀ n, R n < 1 := fun n => by have : 0 < 1 / ((n : ℝ) + 2) := by positivity
                                         simp only [R]; linarith
  have hRm : Monotone R := fun m n h => by
    have : (m : ℝ) ≤ n := by exact_mod_cast h
    simp only [R]; gcongr
  obtain ⟨n, hn⟩ := hK.elim_directed_cover (fun n => π '' ball 0 (R n)) (fun n => by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball (hR1 n).le hz
    have h := (H.diff.analyticAt (isOpen_ball.mem_nhds hz1)).hasStrictDerivAt
    rw [← h.map_nhds_eq (H.deriv_ne z hz1)]
    exact image_mem_map (isOpen_ball.mem_nhds hz)) (fun x hx => by
      obtain ⟨z, hz, rfl⟩ := H.surj hY hc x (hKY hx)
      have h1 : 0 < 1 - ‖z‖ := by have := mem_ball_zero_iff.1 hz; linarith
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - ‖z‖))
      refine mem_iUnion.2 ⟨n, z, ?_, rfl⟩
      rw [mem_ball_zero_iff]
      have h2 : 1 / ((n : ℝ) + 2) < 1 - ‖z‖ := by
        rw [div_lt_iff₀ h1] at hn
        rw [div_lt_iff₀ (by positivity)]; nlinarith
      simp only [R]; linarith) (Monotone.directed_le fun m n h => image_mono (ball_subset_ball (hRm h)))
  exact ⟨R n, hR0 n, hR1 n, hn⟩

/-- a rational function that vanishes at the points of `W` and at `∞` -/
noncomputable def sf (W : Finset ℂ) (α z : ℂ) : ℂ := (z - α)⁻¹ * ∏ w ∈ W, ((z - w) / (z - α))

lemma ne_cob (α : ℂ) : ∀ᶠ z in Bornology.cobounded ℂ, z ≠ α :=
  Bornology.isBounded_def.1 (Bornology.isBounded_singleton (x := α))

lemma sf_norm (W : Finset ℂ) (α z : ℂ) : ‖sf W α z‖ = ‖∏ w ∈ W, (z - w)‖ / ‖z - α‖ ^ (W.card + 1) := by
  rw [sf, Finset.prod_div_distrib, Finset.prod_const, norm_mul, norm_div, norm_pow, norm_inv, pow_succ]
  rcases eq_or_ne ‖z - α‖ 0 with h | h
  · simp [h]
  · field_simp

lemma sf_tendsto (W : Finset ℂ) (α : ℂ) : Tendsto (sf W α) (Bornology.cobounded ℂ) (𝓝 0) := by
  have h1 : Tendsto (fun z : ℂ => (z - α)⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
    tendsto_inv₀_cobounded.comp (by simp [sub_eq_add_neg])
  have h2 : ∀ w ∈ W, Tendsto (fun z : ℂ => (z - w) / (z - α)) (Bornology.cobounded ℂ) (𝓝 1) := fun w _ => by
    have h3 := (h1.const_mul (α - w)).const_add 1
    rw [mul_zero, add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [ne_cob α] with z hz
    have : z - α ≠ 0 := sub_ne_zero.2 hz
    field_simp; ring
  have h3 := h1.mul (tendsto_finsetProd W h2)
  rw [zero_mul] at h3
  exact h3

/-- where the function is not small is a compact part of the plane without `W` -/
lemma sf_compact (W : Finset ℂ) {α : ℂ} (hα : α ∉ W) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ (W : Set ℂ)ᶜ ∧ ∀ z ∉ K, ‖sf W α z‖ < ε := by
  refine ⟨{z | ε * ‖z - α‖ ^ (W.card + 1) ≤ ‖∏ w ∈ W, (z - w)‖}, Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) (by fun_prop)) ?_, ?_, ?_⟩
  · rw [Bornology.isBounded_def]
    have h1 := (sf_tendsto W α).norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < ε by simpa using hε))
    filter_upwards [h1, ne_cob α] with z hz hz'
    have : 0 < ‖z - α‖ := norm_pos_iff.2 (sub_ne_zero.2 hz')
    rw [sf_norm, div_lt_iff₀ (by positivity)] at hz
    exact not_le.2 hz
  · intro z hz hzW
    have h1 : ∏ w ∈ W, (z - w) = 0 := Finset.prod_eq_zero hzW (sub_self z)
    have h2 : 0 < ‖z - α‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hα (h ▸ hzW))
    rw [mem_ofPred_eq, h1, norm_zero] at hz
    have : 0 < ε * ‖z - α‖ ^ (W.card + 1) := by positivity
    linarith
  · intro z hz
    rw [mem_ofPred_eq, not_le] at hz
    have h2 : 0 < ‖z - α‖ := by
      refine (norm_nonneg _).lt_of_ne fun h => ?_
      rw [← h, zero_pow (by omega), mul_zero] at hz
      exact absurd hz (not_lt.2 (norm_nonneg _))
    rw [sf_norm, div_lt_iff₀ (by positivity)]; exact hz

/-- **A bounded holomorphic function on a cap of the disk that tends to `0` on the arc vanishes.** -/
lemma cap_zero {ζ : ℂ} (hζ : ‖ζ‖ = 1) {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {G : ℂ → ℂ} (hd : DifferentiableOn ℂ G {u | ‖u‖ < 1 ∧ c < (conj ζ * u).re})
    (hcont : ContinuousOn G {u | ‖u‖ ≤ 1 ∧ c ≤ (conj ζ * u).re}) (h0 : ∀ u : ℂ, ‖u‖ = 1 → c ≤ (conj ζ * u).re → G u = 0) :
    G (((1 + c) / 2 : ℝ) * ζ) = 0 := by
  set U := {u : ℂ | ‖u‖ < 1 ∧ c < (conj ζ * u).re} with hU
  set Kc := {u : ℂ | ‖u‖ ≤ 1 ∧ c ≤ (conj ζ * u).re} with hKc
  have hre : Continuous fun u : ℂ => (conj ζ * u).re := continuous_re.comp (continuous_const.mul continuous_id)
  have hUo : IsOpen U := (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const hre)
  have hKcl : IsClosed Kc := (isClosed_le continuous_norm continuous_const).inter (isClosed_le continuous_const hre)
  have hUK : U ⊆ Kc := fun u hu => ⟨hu.1.le, hu.2.le⟩
  have hcl : closure U ⊆ Kc := closure_minimal hUK hKcl
  have hKb : Bornology.IsBounded Kc := isBounded_closedBall.subset fun u hu => mem_closedBall_zero_iff.2 hu.1
  obtain ⟨M, hM⟩ := (Metric.isCompact_of_isClosed_isBounded hKcl hKb).exists_bound_of_continuousOn hcont
  set u₀ : ℂ := ((1 + c) / 2 : ℝ) * ζ with hu₀
  have e1 : (conj ζ * u₀).re = (1 + c) / 2 := by
    have : conj ζ * u₀ = ((1 + c) / 2 : ℝ) := by
      rw [hu₀, mul_left_comm, mul_comm (conj ζ), mul_conj, normSq_eq_norm_sq, hζ]; push_cast; ring
    rw [this, ofReal_re]
  have hu : u₀ ∈ U := ⟨by rw [hu₀, norm_mul, hζ, norm_real, Real.norm_of_nonneg (by positivity)]; linarith, by rw [e1]; linarith⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM u₀ (hUK hu))
  have key : ∀ l : ℝ, 0 ≤ l → ‖G u₀‖ ≤ M * Real.exp (-(l * ((1 - c) / 2))) := fun l hl => by
    have hn : ∀ u : ℂ, ‖G u * exp (l * (conj ζ * u - c))‖ = ‖G u‖ * Real.exp (l * ((conj ζ * u).re - c)) := fun u => by
      rw [norm_mul, norm_exp, re_ofReal_mul, sub_re, ofReal_re]
    have hD : DiffContOnCl ℂ (fun u => G u * exp (l * (conj ζ * u - c))) U :=
      ⟨hd.mul (by fun_prop), (hcont.mono hcl).mul (by fun_prop)⟩
    have h1 := Complex.norm_le_of_forall_mem_frontier_norm_le (hKb.subset hUK) hD (C := M) (fun u hu' => by
      have hK := hcl hu'.1
      have hnU : u ∉ U := by have := hu'.2; rwa [hUo.interior_eq] at this
      rw [hn]
      by_cases h2 : ‖u‖ = 1
      · rw [h0 u h2 hK.2, norm_zero, zero_mul]; exact hM0
      · have h3 : (conj ζ * u).re = c := le_antisymm (not_lt.1 fun h => hnU ⟨lt_of_le_of_ne hK.1 h2, h⟩) hK.2
        rw [h3, sub_self, mul_zero, Real.exp_zero, mul_one]; exact hM u hK) (subset_closure hu)
    rw [hn, e1, show (1 + c) / 2 - c = (1 - c) / 2 by ring] at h1
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]; exact h1
  have hlim : Tendsto (fun l : ℝ => M * Real.exp (-(l * ((1 - c) / 2)))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const (show 0 < (1 - c) / 2 by linarith))).const_mul M
    simpa using this
  have := ge_of_tendsto hlim ((eventually_ge_atTop 0).mono key)
  exact norm_eq_zero.1 (le_antisymm this (norm_nonneg _))

/-- covering transformations are isometries of `dD` -/
lemma deck {Y : Set ℂ} {π : ℂ → ℂ} (H : Univ Y π) {a b : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hb : b ∈ ball (0 : ℂ) 1) (hab : π b = π a) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ MapsTo g (ball 0 1) (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, π (g z) = π z) ∧ g a = b ∧
      ∀ u ∈ ball (0 : ℂ) 1, ∀ v ∈ ball (0 : ℂ) 1, dD (g u) (g v) = dD u v := by
  obtain ⟨g, h1, h2, h3, h4⟩ := H.lift π H.diff H.maps a ha b hb hab
  obtain ⟨s, k1, k2, k3, k4⟩ := H.lift π H.diff H.maps b hb a ha hab.symm
  have hid : EqOn (fun z => s (g z)) (fun z => z) (ball 0 1) :=
    H.lift_unique (F := fun z => s (g z)) (G := fun z => z) (k1.comp h1 h2) differentiableOn_id (fun z hz => k2 (h2 hz))
      (fun z hz => by rw [k3 _ (h2 hz), h3 z hz]) ha (by simp only [h4, k4])
  refine ⟨g, h1, h2, h3, h4, fun u hu v hv => le_antisymm (dD_pick h1 (fun z hz => mem_D.1 (h2 (mem_D.2 hz))) (mem_D.1 hu) (mem_D.1 hv)) ?_⟩
  have h := dD_pick k1 (fun z hz => mem_D.1 (k2 (mem_D.2 hz))) (mem_D.1 (h2 hu)) (mem_D.1 (h2 hv))
  have a1 : s (g u) = u := hid hu
  have a2 : s (g v) = v := hid hv
  rwa [a1, a2] at h

/-- **The limit set is the whole circle.** The orbit of `0` under the covering transformations accumulates at every point of the circle. -/
theorem dense {W : Finset ℂ} {π : ℂ → ℂ} (H : Univ (W : Set ℂ)ᶜ π) {ζ : ℂ} (hζ : ‖ζ‖ = 1) {η : ℝ} (hη : 0 < η) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ (∀ u ∈ ball (0 : ℂ) 1, g u ∈ ball (0 : ℂ) 1 ∧ π (g u) = π u) ∧
      (∀ u ∈ ball (0 : ℂ) 1, ∀ v ∈ ball (0 : ℂ) 1, dD (g u) (g v) = dD u v) ∧ ‖g 0 - ζ‖ < η := by
  by_contra! hcon
  set α := π 0 with hα0
  have hYo : IsOpen (W : Set ℂ)ᶜ := W.finite_toSet.isClosed.isOpen_compl
  have hYc : IsPreconnected (W : Set ℂ)ᶜ :=
    (W.countable_toSet.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected
  have hα : α ∉ W := H.maps zero_D
  set F : ℂ → ℂ := fun u => sf W α (π u) with hF
  -- `F` is small near the arc
  have small : ∀ ζ' : ℂ, ‖ζ'‖ = 1 → ‖ζ' - ζ‖ < η → ∀ ε > 0, ∃ τ > 0, ∀ u : ℂ, ‖u‖ < 1 → ‖u - ζ'‖ < τ → ‖F u‖ < ε := by
    intro ζ' h1 h2 ε hε
    obtain ⟨K, k1, k2, k3⟩ := sf_compact W hα hε
    obtain ⟨ρ, r0, r1, r2⟩ := compact_cover H hYo hYc k1 k2
    set D := Real.log (2 / (1 - ρ)) with hD
    set A := 4 + 8 * Real.exp D with hA
    have hA0 : 0 < A := by positivity
    refine ⟨(η - ‖ζ' - ζ‖) / (A + 1), div_pos (by linarith) (by linarith), fun u hu hu' => k3 _ fun hK => ?_⟩
    obtain ⟨v, hv, hvu⟩ := r2 hK
    have hv0 := mem_ball_zero_iff.1 hv
    have hv1 : ‖v‖ < 1 := hv0.trans r1
    obtain ⟨g, g1, g2, g3, g4, g5⟩ := deck H (mem_D.2 hv1) (mem_D.2 hu) hvu.symm
    refine absurd (hcon g g1 (fun u hu => ⟨g2 hu, g3 u hu⟩) g5) (not_le.2 ?_)
    have h3 : dD (g 0) u ≤ D := by
      rw [← g4]
      refine (dD_pick g1 (fun z hz => mem_D.1 (g2 (mem_D.2 hz))) (by simp) hv1).trans ?_
      rw [dD_comm]
      refine (dD_zero_bounds hv1).2.trans (Real.log_le_log (by have : 0 < 1 - ‖v‖ := by linarith
                                                               positivity) ?_)
      have : 0 < 1 - ρ := by linarith
      gcongr
    have h4 := dD_norm (mem_D.1 (g2 zero_D)) hu h3
    have h5 : 1 - ‖u‖ ≤ ‖u - ζ'‖ := by have := norm_sub_norm_le ζ' u; rw [h1, norm_sub_rev] at this; exact this
    have h6 : ‖g 0 - ζ‖ ≤ ‖g 0 - u‖ + ‖u - ζ'‖ + ‖ζ' - ζ‖ := by
      have : g 0 - ζ = (g 0 - u) + (u - ζ') + (ζ' - ζ) := by ring
      rw [this]; exact norm_add₃_le
    rw [lt_div_iff₀ (by linarith)] at hu'
    have h7 : A * (1 - ‖u‖) ≤ A * ‖u - ζ'‖ := by gcongr
    linarith
  -- the cap
  obtain ⟨c, c0, c1, c2⟩ : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ 2 - 2 * c < η ^ 2 := by
    refine ⟨max (1 / 2) (1 - η ^ 2 / 4), by positivity, max_lt (by norm_num) (by linarith [sq_pos_of_pos hη]), ?_⟩
    linarith [le_max_right (1 / 2) (1 - η ^ 2 / 4), sq_pos_of_pos hη]
  have hcap : ∀ u : ℂ, ‖u‖ ≤ 1 → c ≤ (conj ζ * u).re → ‖u - ζ‖ < η := fun u h1 h2 => by
    have e : ‖u - ζ‖ ^ 2 = ‖u‖ ^ 2 + ‖ζ‖ ^ 2 - 2 * (conj ζ * u).re := by
      simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, mul_re, conj_re, conj_im]; ring
    rw [hζ] at e
    refine lt_of_pow_lt_pow_left₀ 2 hη.le ?_
    nlinarith [norm_nonneg u]
  have hne : ∀ u : ℂ, ‖u‖ < 1 → c ≤ (conj ζ * u).re → π u - α ≠ 0 := fun u h1 h2 h3 => by
    obtain ⟨g, g1, g2, g3, g4, g5⟩ := deck H zero_D (mem_D.2 h1) (by exact sub_eq_zero.1 h3)
    have := hcon g g1 (fun u hu => ⟨g2 hu, g3 u hu⟩) g5
    rw [g4] at this
    exact absurd (hcap u h1.le h2) (not_lt.2 this)
  have hFd : ∀ u : ℂ, ‖u‖ < 1 → c ≤ (conj ζ * u).re → DifferentiableAt ℂ F u := fun u h1 h2 => by
    have h3 := H.diff.differentiableAt (isOpen_ball.mem_nhds (mem_D.2 h1))
    have h4 := hne u h1 h2
    simp only [hF, sf]
    refine ((h3.sub_const α).inv h4).mul ?_
    exact DifferentiableAt.fun_finsetProd fun w _ => (h3.sub_const w).div (h3.sub_const α) h4
  let G : ℂ → ℂ := fun u => if ‖u‖ < 1 then F u else 0
  have hGF : ∀ u : ℂ, ‖u‖ < 1 → G =ᶠ[𝓝 u] F := fun u hu => by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hu] with v hv using ite_eq_left hv
  have hz := cap_zero hζ c0 c1 (G := G) (fun u hu => ((hGF u hu.1).differentiableAt_iff.2 (hFd u hu.1 hu.2.le)).differentiableWithinAt)
    (fun u hu => by
      rcases lt_or_eq_of_le hu.1 with h | h
      · exact ((hGF u h).differentiableAt_iff.2 (hFd u h hu.2)).continuousAt.continuousWithinAt
      · have e : G u = 0 := ite_eq_right (by rw [h]; exact lt_irrefl _)
        refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.2 fun ε hε => ?_)
        obtain ⟨τ, t1, t2⟩ := small u h (hcap u hu.1 hu.2) ε hε
        refine ⟨τ, t1, fun {v} hv => ?_⟩
        rw [e, dist_zero_right]
        by_cases h' : ‖v‖ < 1
        · rw [show G v = F v from ite_eq_left h']; exact t2 v h' (by rwa [← dist_eq_norm])
        · rw [show G v = 0 from ite_eq_right h', norm_zero]; exact hε)
    fun u hu _ => ite_eq_right (by rw [hu]; exact lt_irrefl _)
  set u₀ : ℂ := ((1 + c) / 2 : ℝ) * ζ with hu₀
  have hu1 : ‖u₀‖ < 1 := by rw [hu₀, norm_mul, hζ, norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  have hu2 : c ≤ (conj ζ * u₀).re := by
    have : conj ζ * u₀ = ((1 + c) / 2 : ℝ) := by
      rw [hu₀, mul_left_comm, mul_comm (conj ζ), mul_conj, normSq_eq_norm_sq, hζ]; push_cast; ring
    rw [this, ofReal_re]; linarith
  rw [show G u₀ = F u₀ from ite_eq_left hu1] at hz
  have h3 := hne u₀ hu1 hu2
  have h4 := H.maps (mem_D.2 hu1)
  refine mul_ne_zero (inv_ne_zero h3) (Finset.prod_ne_zero_iff.2 fun w hw => div_ne_zero (sub_ne_zero.2 fun h => h4 ?_) h3) hz
  rw [h]; exact hw

/-- change of the base point -/
lemma univ_move {Y : Set ℂ} {π : ℂ → ℂ} (H : Univ Y π) {a : ℂ} (ha : ‖a‖ < 1) : Univ Y fun z => π (φ (-a) z) := by
  have ha' : ‖-a‖ < 1 := by rwa [norm_neg]
  have hm : MapsTo (φ (-a)) (ball 0 1) (ball 0 1) := fun z hz => mem_D.2 (φ_lt ha' (mem_D.1 hz))
  have hm' : MapsTo (φ a) (ball 0 1) (ball 0 1) := fun z hz => mem_D.2 (φ_lt ha (mem_D.1 hz))
  have hi : ∀ z ∈ ball (0 : ℂ) 1, φ a (φ (-a) z) = z := fun z hz => by have := φ_neg ha' (mem_D.1 hz); rwa [neg_neg] at this
  refine ⟨H.diff.comp (φ_diff ha') hm, fun z hz => H.maps (hm hz), fun z hz => ?_, fun f hf hfm b hb c hc hbc => ?_⟩
  · have hn := isOpen_ball.mem_nhds hz
    have h1 := ((φ_diff ha').differentiableAt hn).hasDerivAt
    have h2 := (H.diff.differentiableAt (isOpen_ball.mem_nhds (hm hz))).hasDerivAt
    have h3 := ((φ_diff ha).differentiableAt (isOpen_ball.mem_nhds (hm hz))).hasDerivAt
    have h4 : HasDerivAt (fun w => φ a (φ (-a) w)) _ z := h3.comp z h1
    have h5 : HasDerivAt (fun w => φ a (φ (-a) w)) 1 z :=
      (hasDerivAt_id z).congr_of_eventuallyEq (by filter_upwards [hn] with w hw using hi w hw)
    have h6 := h4.unique h5
    have h7 : HasDerivAt (fun w => π (φ (-a) w)) _ z := h2.comp z h1
    rw [h7.deriv]
    exact mul_ne_zero (H.deriv_ne _ (hm hz)) fun h => by rw [h, mul_zero] at h6; exact zero_ne_one h6
  · obtain ⟨F, h1, h2, h3, h4⟩ := H.lift f hf hfm b hb _ (hm hc) hbc
    exact ⟨fun z => φ a (F z), (φ_diff ha).comp h1 h2, fun z hz => hm' (h2 hz), fun z hz => by
      rw [φ_neg ha (mem_D.1 (h2 hz))]; exact h3 z hz, by simp only [h4]; exact hi c hc⟩


end GeneralMultibrot.UnboundedMotionDisplaceDeck

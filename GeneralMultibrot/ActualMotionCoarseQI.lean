/- Adapted from Kaarel Kurik, MLC/MotionFacts.lean §4, Apache-2.0, pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296. License: ported/LICENSE-Kurik-Apache-2.0. True annular core curve, absolute half-ball bound and uniform coarse quasi-isometry for all actual marked moving covers. -/
module
public import GeneralMultibrot.ActualMotionImageRing
@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function MeasureTheory TauCeti
open scoped Real ENNReal ComplexConjugate
namespace GeneralMultibrot.ActualMotionCircularStrip
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S S_mono)
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S cs ds ds_mem ds_diff ds_cs cs_mem)
open GeneralMultibrot.ActualMotionBersDifferential (An WQ ring_lift motion_wq motion_an_three)
open GeneralMultibrot.ActualJordanRingHeight (RingCoordinates actual_ring_coordinates_exists)
open GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedDiskMetric.Pick
open GeneralMultibrot.UnboundedMotionDisplaceAux
open GeneralMultibrot.UnboundedPLYLoopMetric
open GeneralMultibrot.UnboundedArcDerivativeSum (φ_le)
open GeneralMultibrot.UnboundedMovingActualStep (ActualMotionQI)
open GeneralMultibrot.Slod
set_option maxHeartbeats 3800000
/-- the radius of the hyperbolic disk that contains the image of `|u| ≤ 1 / 2` -/
noncomputable def R₀ : ℝ := Real.exp (6 * π ^ 2 / Real.log 2) / (Real.exp (6 * π ^ 2 / Real.log 2) + 1)

lemma R₀_lt : R₀ < 1 := by rw [R₀, div_lt_one (by positivity)]; linarith
lemma R₀_pos : 0 < R₀ := by rw [R₀]; positivity

/-- the constant -/
noncomputable def C₀ : ℝ := 2 * Real.log ((1 + R₀) / (1 - R₀))

lemma C₀_nonneg : 0 ≤ C₀ := by
  have h1 := R₀_lt; have h2 := R₀_pos
  exact mul_nonneg zero_le_two (Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith))

/-- the image of the disk of radius `1 / 2` has bounded hyperbolic diameter -/
theorem half {H : ℂ ≃ₜ ℂ} {π₁ π₂ h k : ℂ → ℂ} (L : HL H π₁ π₂ h k) {C:ℝ}(hC:0≤C)(hWQ:WQ H C)(hQ:An 3 H) (h0 : h 0 = 0) {v : ℂ} (hv : ‖v‖ ≤ 1 / 2) :
    dD (h v) 0 ≤ C₀ := by
  have hρ : (0 : ℝ) < 1 / 2 := by norm_num
  have hρ1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hKs := img_sub L hρ hρ1
  obtain ⟨R⟩:=actual_ring_coordinates_exists isOpen_ball
    ((convex_ball (0:ℂ) 1).isSimplyConnected ⟨0,mem_ball_self one_pos⟩) isBounded_ball
    (img_compact L hρ hρ1) (img_conn L hρ hρ1).isPreconnected (img_full L hρ hρ1) (img_nontrivial L hρ hρ1) hKs
  let A:=R.chart.af
  let P:=R.P
  let m:=R.h
  obtain ⟨hm, F, n, hn, f1, f2, f3⟩ := actual_ring_big L hC hWQ hQ h0 hρ hρ1 R
  have hm0 := A.h_pos
  have hPb : MapsTo P (S m) (ball 0 1) := fun z hz => (A.maps hz).1
  have hr : Real.exp (π / m) / (Real.exp (π / m) + 1) ≤ R₀ := by
    have h1 : π / m ≤ 6 * π ^ 2 / Real.log 2 := by
      have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [show (1 / (1 / 2) : ℝ) = 2 by norm_num, div_le_iff₀ (by positivity)] at hm
      rw [div_le_div_iff₀ hm0 hl]; nlinarith [Real.pi_pos]
    have h2 := Real.exp_le_exp.2 h1
    rw [R₀, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  -- the core curve
  set z₁ : ℂ := ((m / 2 : ℝ) : ℂ) * I with hz₁
  have hz : ∀ t : ℝ, z₁ + t ∈ S m := fun t => by
    refine ⟨?_, ?_⟩ <;> simp only [hz₁, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im] <;> linarith
  have hz0 : z₁ ∈ S m := mid_mem hm0
  set Γ : ℝ → ℂ := fun t => P (z₁ + t) with hΓ
  have hΓc : ContinuousOn Γ (Icc 0 1) := A.diff.continuousOn.comp (by fun_prop) fun t _ => hz t
  have hΓ1 : Γ 0 = Γ 1 := by simp only [hΓ, ofReal_zero, add_zero, ofReal_one]; exact (A.period _ hz0).symm
  have hw0 : GeneralMultibrot.CanonicalWinding.wind Γ 0 ≠ 0 := fun h => by
    have h3 := GeneralMultibrot.CanonicalWinding.wind_eq (J := Γ) (q := 0) (L := fun t => -(2 * π * I) * F (z₁ + t)) (continuousOn_const.mul (f1.comp (by fun_prop) fun t _ => hz t)) (fun t _ => by
      rw [sub_zero]; exact f2 _ (hz t))
    beta_reduce at h3
    rw [h, mul_zero, ofReal_one, ofReal_zero, add_zero, f3 _ hz0, show -(2 * π * I) * (F z₁ + n) - -(2 * π * I) * F z₁ = -(2 * π * I) * (n : ℂ) by ring] at h3
    exact hn (by exact_mod_cast (mul_eq_zero.1 h3).resolve_left (neg_ne_zero.2 tpi))
  have hin : ∀ q ∈ h '' closedBall 0 (1 / 2), ‖φ (P z₁) q‖ < R₀ := fun q hq => by
    refine wind_ball hΓc hΓ1 (mem_ball_zero_iff.1 (hPb hz0)) R₀_lt.le (fun t _ => mem_ball_zero_iff.1 (hPb (hz t))) (fun t ht => (core_short hm0 A.diff hPb ht).trans_le hr) ?_
    rw [GeneralMultibrot.CanonicalWinding.wind_const hΓc hΓ1 (img_conn L hρ hρ1).isPreconnected (fun q hq t _ e => (A.maps (hz t)).2 (by change P (z₁+t) ∈ h '' closedBall 0 (1/2); rw [show P (z₁ + t) = q from e]; exact hq)) hq
      (show (0 : ℂ) ∈ h '' closedBall 0 (1 / 2) from ⟨0, mem_closedBall_self hρ.le, h0⟩)]
    exact hw0
  have hvK : h v ∈ h '' closedBall 0 (1 / 2) := ⟨v, mem_closedBall_zero_iff.2 hv, rfl⟩
  have h0K : (0 : ℂ) ∈ h '' closedBall 0 (1 / 2) := ⟨0, mem_closedBall_self hρ.le, h0⟩
  have hc := mem_ball_zero_iff.1 (hPb hz0)
  have hd : ∀ q ∈ h '' closedBall 0 (1 / 2), dD q (P z₁) ≤ Real.log ((1 + R₀) / (1 - R₀)) := fun q hq => log_mono (norm_nonneg _) (hin q hq).le R₀_lt
  have h5 := dD_tri (mem_ball_zero_iff.1 (hKs hvK)) hc (by rw [norm_zero]; exact one_pos)
  have h6 := hd _ hvK
  have h7 := hd _ h0K
  rw [dD_comm] at h7
  rw [C₀]; linarith

/-- the bound along a chain -/
theorem chain {H : ℂ ≃ₜ ℂ} {π₁ π₂ h k : ℂ → ℂ} (L : HL H π₁ π₂ h k) {C:ℝ}(hC:0≤C)(hWQ:WQ H C)(hQ:An 3 H) :
    ∀ (n : ℕ) (u v : ℂ), ‖u‖ < 1 → ‖v‖ < 1 → E (φ u v) ≤ 3 ^ n → dD (h v) (h u) ≤ n * C₀ := by
  -- one step
  have one : ∀ u v : ℂ, ‖u‖ < 1 → ‖v‖ < 1 → ‖φ u v‖ ≤ 1 / 2 → dD (h v) (h u) ≤ C₀ := fun u v hu hv h1 => by
    have h2 := half (L.rebase hu) hC hWQ hQ (by beta_reduce; rw [phi_self0]; simp [φ]) h1
    beta_reduce at h2
    rw [φ_neg hu hv] at h2
    have h3 : dD (φ (h u) (h v)) 0 = dD (h v) (h u) := dD_zero _
    rwa [h3] at h2
  intro n
  induction n with
  | zero =>
    intro u v hu hv h1
    have h2 := φ_lt hu hv
    rw [pow_zero, E, div_le_one (by linarith)] at h1
    have h3 : φ u v = 0 := norm_eq_zero.1 (le_antisymm (by linarith) (norm_nonneg _))
    have h4 : v = u := by have := φ_neg hu hv; rw [h3, phi_self0] at this; exact this.symm
    rw [h4]; simp [dD_self]
  | succ n ih =>
    intro u v hu hv h1
    have hu' : ‖-u‖ < 1 := by rwa [norm_neg]
    set w := φ u v with hw
    have hw1 : ‖w‖ < 1 := φ_lt hu hv
    have hc₀ := C₀_nonneg
    by_cases hs : ‖w‖ ≤ 1 / 2
    · have := one u v hu hv hs
      push_cast; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    push_neg at hs
    set s := ‖w‖ with hsd
    set s' := (s - 1 / 2) / (1 - s / 2) with hs'
    have hd : 0 < 1 - s / 2 := by linarith
    have hs0 : 0 < s' := div_pos (by linarith) hd
    have hs1 : s' < s := by rw [hs', div_lt_iff₀ hd]; nlinarith
    set w' : ℂ := ((s' / s : ℝ) : ℂ) * w with hw'
    have hspos : 0 < s := by linarith
    have hwn : ‖w'‖ = s' := by rw [hw', norm_mul, norm_real, Real.norm_of_nonneg (by positivity), ← hsd]; field_simp
    have hw'1 : ‖w'‖ < 1 := by rw [hwn]; linarith
    have e1 : φ u (φ (-u) w') = w' := phi_neg' hu hw'1
    have h2 := ih u (φ (-u) w') hu (φ_lt hu' hw'1) (by
      rw [e1, E, hwn]
      rw [E, div_le_iff₀ (by linarith)] at h1
      have e2 : (1 + s') / (1 - s') = (1 + s) / (1 - s) / 3 := by
        have h9 : s' * (1 - s / 2) = s - 1 / 2 := by rw [hs']; exact div_mul_cancel₀ _ hd.ne'
        rw [div_div, div_eq_div_iff (by linarith) (by nlinarith)]
        linear_combination 4 * h9
      rw [e2, div_div, div_le_iff₀ (by linarith)]
      rw [pow_succ] at h1; linarith)
    have h3 : ‖φ (φ (-u) w') v‖ ≤ 1 / 2 := by
      have e3 := φ_inv (a := u) hu hv (φ_lt hu' hw'1)
      change ‖φ (φ u (φ (-u) w')) (φ u v)‖ = ‖φ (φ (-u) w') v‖ at e3
      rw [e1, ← hw] at e3
      have e4 : w = φ u v := hw
      rw [← e3, φ, norm_div]
      have h4 : conj w' * w = ((s' * s : ℝ) : ℂ) := by
        rw [hw', map_mul, conj_ofReal, mul_assoc, conj_mul', ← hsd]; push_cast; field_simp
      have h5 : ‖w - w'‖ = s - s' := by
        rw [hw', show w - ((s' / s : ℝ) : ℂ) * w = ((1 - s' / s : ℝ) : ℂ) * w by push_cast; ring, norm_mul, norm_real, Real.norm_of_nonneg (by rw [sub_nonneg, div_le_one hspos]; exact hs1.le), ← hsd, sub_mul, one_mul, div_mul_cancel₀ _ hspos.ne']
      have h6 : ‖1 - conj w' * w‖ = 1 - s' * s := by
        rw [h4, show (1 : ℂ) - ((s' * s : ℝ) : ℂ) = ((1 - s' * s : ℝ) : ℂ) by push_cast; ring, norm_real, Real.norm_of_nonneg (by nlinarith)]
      rw [h5, h6, div_le_div_iff₀ (by nlinarith) (by norm_num)]
      have h7 : s' * (1 - s / 2) = s - 1 / 2 := by rw [hs']; exact div_mul_cancel₀ _ hd.ne'
      nlinarith
    have h4 := one _ v (φ_lt hu' hw'1) hv h3
    have m1 : ∀ x : ℂ, ‖x‖ < 1 → ‖h x‖ < 1 := fun x hx => mem_ball_zero_iff.1 (L.hm (mem_ball_zero_iff.2 hx))
    have h5 := dD_tri (m1 v hv) (m1 _ (φ_lt hu' hw'1)) (m1 u hu)
    push_cast; linarith

theorem coarse {H : ℂ ≃ₜ ℂ} {π₁ π₂ h k : ℂ → ℂ} (L : HL H π₁ π₂ h k) {C:ℝ}(hC:0≤C)(hWQ:WQ H C)(hQ:An 3 H) {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    dD (h u) (h v) ≤ C₀ * (1 + dD u v) := by
  have h0 := dD_nonneg hu hv
  have h1 : dD u v = Real.log (E (φ v u)) := rfl
  have hE := E_pos (φ_lt hv hu)
  have h3 : (1 : ℝ) ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]; exact Real.exp_one_lt_d9.le.trans (by norm_num)
  have h2 := chain L hC hWQ hQ ⌈dD u v⌉₊ v u hv hu (by
    rw [← Real.log_le_log_iff hE (by positivity), ← h1, Real.log_pow]
    have := Nat.le_ceil (dD u v)
    nlinarith)
  refine h2.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [Nat.ceil_lt_add_one h0]) C₀_nonneg


/-- Absolute uniform coarse quasi-isometry for every actual marked punctured-plane disk lift. -/
theorem actual_motion_QI : ∃C:ℝ,1≤C∧ActualMotionQI C := by
  refine ⟨max 1 C₀,le_max_left _ _,?_⟩
  intro M W s α α' P Q h hs B B' H u hu v hv
  obtain ⟨k,L,_⟩:=actual_lifted_HL M W s α α' B B' H
  obtain ⟨N,hN⟩:=actual_inverse_time_motion M (hs.trans_lt (by norm_num))
  obtain ⟨C,hC,hWQ⟩:=motion_wq M hs
  obtain ⟨C',hC',hWQ'⟩:=motion_wq N hs
  have hQ:=motion_an_three M hs
  have hQ':=motion_an_three N hs
  rw [hN] at hWQ' hQ'
  have up : ∀ x y : ℂ, ‖x‖<1→‖y‖<1→C₀*(1+dD x y)≤max 1 C₀*(1+dD x y):=
    fun x y hx hy=>mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith [dD_nonneg hx hy])
  have hu':=mem_ball_zero_iff.1 hu
  have hv':=mem_ball_zero_iff.1 hv
  have mu:=mem_ball_zero_iff.1 (L.hm hu)
  have mv:=mem_ball_zero_iff.1 (L.hm hv)
  have hforward: dD (h u) (h v)≤max 1 C₀*(1+dD u v):=(coarse L hC hWQ hQ hu' hv').trans (up _ _ hu' hv')
  have hreverse:=coarse L.symm hC' hWQ' hQ' mu mv
  rw [L.kh u hu,L.kh v hv] at hreverse
  have hr:=hreverse.trans (up _ _ mu mv)
  simpa only [dD_eq_dd] using And.intro hforward hr

end GeneralMultibrot.ActualMotionCircularStrip

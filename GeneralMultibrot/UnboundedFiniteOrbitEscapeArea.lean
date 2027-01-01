/- Copyright (c) 2026 Kaarel Kurik and contributors, Apache-2.0.
Degree-general escape version of [Jas26b, Lemma A.6(b)] from
MLC/FiniteOrbit.lean (pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296).
The escape cutoff depends on d only. This supplies the true A.6 area
input required for the uniform finite-visit estimate in the delay seed. -/
module
public import GeneralMultibrot.UnboundedFiniteOrbitArea
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory
open scoped UpperHalfPlane Real ComplexConjugate ENNReal MatrixGroups
namespace GeneralMultibrot.UnboundedFiniteOrbitArea
set_option maxHeartbeats 3000000
set_option linter.concreteInstances false
variable [D : DynamicsDegree]
/-- Schottky's theorem in the form needed, deduced from the covering of the plane minus two points. -/
lemma schottky (hU : CuspUniformization) (A : ℝ) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ g : ℍ → ℂ, Hol g →
    (∀ z, g z ≠ 0 ∧ g z ≠ 1) → ∀ x y, 2 ≤ ‖g x‖ → ‖g x‖ ≤ A → dist x y < ρ → ‖g y‖ < ‖g x‖ + 1 := by
  classical
  set S : Finset ℂ := {0, 1}
  have hmemS : ∀ z : ℂ, z ∈ ((S : Set ℂ)ᶜ) ↔ z ≠ 0 ∧ z ≠ 1 := fun z => by simp [S]
  obtain ⟨p, hp⟩ := hU ((S : Set ℂ)ᶜ) 0 S.finite_toSet.isClosed.isOpen_compl (isConnected_compl_finset S)
    (by simp [S]) (eventually_compl_finset S 0) ⟨1, one_ne_zero, by simp [S]⟩
  -- a compact set over the annulus
  set K : Set ℂ := {z | 2 ≤ ‖z‖ ∧ ‖z‖ ≤ A}
  have hK : IsCompact K := by
    refine (isCompact_closedBall (0 : ℂ) A).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun z hz => by simpa using hz.2
  have hKS : ∀ z ∈ K, z ∈ ((S : Set ℂ)ᶜ) := fun z hz => by
    rw [hmemS]
    constructor <;> rintro rfl
    · have := hz.1; rw [norm_zero] at this; linarith
    · have := hz.1; rw [norm_one] at this; linarith
  have hopen : ∀ x : ℍ, p '' (ball x 1) ∈ 𝓝 (p x) := fun x => by
    have := (hp.cov.isLocalHomeomorphOn.map_nhds_eq (hp.maps x))
    rw [← this]; exact image_mem_map (ball_mem_nhds x one_pos)
  choose! s hs using hp.surj
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover (fun z => p '' (ball (s z) 1)) fun z hz => by
    have := hopen (s z); rwa [hs z (hKS z hz)] at this
  set C : Set ℍ := ⋃ z ∈ t, closedBall (s z) 1
  have hC : IsCompact C := t.isCompact_biUnion fun z _ => isCompact_closedBall _ _
  have hunif := hC.uniformContinuousAt_of_continuousAt p (fun x _ => hp.hol.continuous.continuousAt)
    (Metric.dist_mem_uniformity one_pos)
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.mem_uniformity_dist.1 hunif
  refine ⟨ρ, hρ, fun g hg hgo x y h1 h2 hxy => ?_⟩
  obtain ⟨z, hz, b, hb, hbx⟩ : ∃ z ∈ t, ∃ b ∈ ball (s z) 1, p b = g x := by
    have := ht (show g x ∈ K from ⟨h1, h2⟩)
    simp only [mem_iUnion] at this
    obtain ⟨z, hz, b, hb, hbx⟩ := this
    exact ⟨z, hz, b, hb, hbx⟩
  obtain ⟨F, hF, hF1, hF2⟩ := hp.toCov.lift hg (fun z => (hmemS _).2 (hgo z)) hbx
  have hbC : b ∈ C := mem_biUnion hz (ball_subset_closedBall hb)
  have h3 : dist b (F y) < ρ := by
    rw [← hF2]; exact (schwarz_pick hF x y).trans_lt hxy
  have h4 : dist (p b) (p (F y)) < 1 := hρ' h3 hbC
  rw [hbx, hF1, dist_eq_norm] at h4
  have := norm_sub_norm_le (g y) (g x)
  rw [norm_sub_rev] at this
  linarith

/-- The constant `c₁₁` of the paper: in the plane without `a`, `b`, the circles of radii `R/2` and `R` have
distance at least `ρ`. -/
lemma dist_circles (hU : CuspUniformization) (B:ℝ) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ (R : ℝ) (a b : ℂ), 5000 ≤ R → R ≤ B →
    99 ≤ ‖a‖ → ‖a‖ ≤ R / 40 → ‖b‖ ^ 2 ≤ ‖a‖ + 3 → ∀ q : ℍ → ℂ, Hol q → (∀ z, q z ≠ a ∧ q z ≠ b) →
    ∀ x y, ‖q x‖ < R / 2 → dist x y < ρ → ‖q y‖ < R := by
  obtain ⟨ρ, hρ, h⟩ := schottky hU B
  refine ⟨ρ / 2, by positivity, fun R a b hR1 hR2 ha99 ha2 hb q hq hqo x y hx hxy => ?_⟩
  by_contra hcon
  push Not at hcon
  have hb1 : ‖b‖ ≤ ‖a‖ / 5 := by
    by_contra hc; push Not at hc; nlinarith [norm_nonneg b]
  have hab1 : ‖a - b‖ ≤ 6 / 5 * ‖a‖ := (norm_sub_le _ _).trans (by linarith)
  have hab2 : 4 / 5 * ‖a‖ ≤ ‖a - b‖ := by linarith [norm_sub_norm_le a b]
  have hab0 : 0 < ‖a - b‖ := by linarith
  have hab : a - b ≠ 0 := norm_pos_iff.1 hab0
  -- a point near `y` on the circle of radius `R/2`
  obtain ⟨x', hx', hx'2⟩ : ∃ x' ∈ ball x (ρ / 2), ‖q x'‖ = R / 2 := by
    have hconn : IsPreconnected (ball x (ρ / 2)) := by
      rw [← UpperHalfPlane.isEmbedding_coe.isInducing.isPreconnected_image, UpperHalfPlane.image_coe_ball]
      exact (convex_ball _ _).isPreconnected
    have := hconn.intermediate_value (mem_ball_self (by positivity)) (show y ∈ ball x (ρ / 2) by rwa [mem_ball, dist_comm])
      hq.continuous.norm.continuousOn
    obtain ⟨x', h1, h2⟩ := this ⟨hx.le, by linarith⟩
    exact ⟨x', h1, h2⟩
  have hx'y : dist x' y < ρ := by
    rw [mem_ball] at hx'; linarith [dist_triangle x' x y]
  set g : ℍ → ℂ := fun z => (q z - b) / (a - b)
  have hg : Hol g := hq.post (g := fun v => (v - b) / (a - b)) fun z => by fun_prop
  have hn : ∀ z, ‖g z‖ = ‖q z - b‖ / ‖a - b‖ := fun z => norm_div _ _
  have hgo : ∀ z, g z ≠ 0 ∧ g z ≠ 1 := fun z => by
    refine ⟨div_ne_zero (sub_ne_zero.2 (hqo z).2) hab, fun hc => (hqo z).1 ?_⟩
    rw [div_eq_one_iff_eq hab] at hc; linear_combination hc
  have e1 : ‖q x' - b‖ ≤ R / 2 + ‖b‖ := by rw [← hx'2]; exact norm_sub_le _ _
  have e2 : R / 2 - ‖b‖ ≤ ‖q x' - b‖ := by rw [← hx'2]; exact norm_sub_norm_le _ _
  have e3 : R - ‖b‖ ≤ ‖q y - b‖ := by linarith [norm_sub_norm_le (q y) b]
  have hGupper:‖g x'‖≤B:=by
    rw [hn,div_le_iff₀ hab0]
    have hB0:0≤B:=by linarith
    have hab_ge:1≤‖a-b‖:=by linarith
    have hsum:‖q x'-b‖≤B:=by linarith
    exact hsum.trans (le_mul_of_one_le_right hB0 hab_ge)
  have h5 := h g hg hgo x' y (by rw [hn,le_div_iff₀ hab0];nlinarith) hGupper hx'y
  rw [hn, hn, div_add_one hab0.ne', div_lt_div_iff_of_pos_right hab0] at h5
  linarith

set_option maxHeartbeats 800000 in
/-- `ϱ_Y ≤ C ϱ_{Y'}` in the form: the lift `ι` of the inclusion has hyperbolic derivative at least `r`. -/
lemma lift_deriv_ge {Y Y' : Set ℂ} {p₀ q : ℍ → ℂ} (h₀ : Cov Y p₀) (hq : Cov Y' q) {ι : ℍ → ℍ} (hι : Hol (up ι))
    (hι1 : ∀ z, q (ι z) = p₀ z) {ρ : ℝ} (hρ : 0 < ρ) {z : ℍ} (hz : ∀ y, dist (ι z) y < ρ → q y ∈ Y) :
    Real.tanh (ρ / 2) * (ι z).im ≤ ‖dh (up ι) z‖ * z.im := by
  obtain ⟨r, hr⟩ : ∃ r, r = Real.tanh (ρ / 2) := ⟨_, rfl⟩
  rw [← hr]
  have hr0 : 0 < r := by have := tanh_lt (half_pos hρ); rwa [Real.tanh_zero, ← hr] at this
  have hr1 : r < 1 := hr ▸ Real.tanh_lt_one _
  obtain ⟨b, hb⟩ : ∃ b, b = ι z := ⟨_, rfl⟩
  rw [← hb] at hz ⊢
  obtain ⟨i₀, hi₀⟩ : ∃ i : ℍ, i = UpperHalfPlane.I := ⟨_, rfl⟩
  have hu : ∀ y : ℍ, ‖(r : ℂ) * ycay i₀ y‖ < r := fun y => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    nlinarith [norm_ycay_lt i₀ y]
  have hu1 : ∀ y : ℍ, ‖(r : ℂ) * ycay i₀ y‖ < 1 := fun y => (hu y).trans hr1
  set θ : ℍ → ℍ := fun y => ⟨cay b (r * ycay i₀ y), cay_im b (hu1 y)⟩
  have hθ0 : θ i₀ = b := UpperHalfPlane.ext (by change cay b _ = _; rw [ycay_self, mul_zero, cay_zero])
  have hθd : ∀ y : ℍ, HasDerivAt (fun w : ℂ => cay b (r * ((w - i₀) / (w - conj (i₀ : ℂ)))))
      (deriv (cay b) (r * ycay i₀ y) * (r * (2 * I * i₀.im / (y - conj (i₀ : ℂ)) ^ 2))) y := fun y => by
    have e1 := (hd_ycay i₀ y).const_mul (r : ℂ)
    have e2 : HasDerivAt (cay b) (deriv (cay b) (r * ycay i₀ y))
        ((fun w : ℂ => (r : ℂ) * ((w - i₀) / (w - conj (i₀ : ℂ)))) y) := (diff_cay b (hu1 y)).hasDerivAt
    exact e2.comp (y : ℂ) e1
  have hθ : Hol (up θ) := hol_of (fun y => (hθd y).differentiableAt) fun y => rfl
  have hθ' : dh (up θ) i₀ = r * b.im := by
    have := (hd_of (f := up θ) (hθd i₀) fun y => rfl).deriv
    rw [dh, this, ycay_self, mul_zero, (hd_cay b).deriv]
    have e : ((i₀ : ℍ) : ℂ) = I := by rw [hi₀]; rfl
    have e' : (i₀.im : ℂ) = 1 := by simp [hi₀]
    rw [e, e', conj_I, show (I - -I) ^ 2 = -4 by linear_combination 4 * I_sq]
    linear_combination -(r * b.im : ℂ) * I_sq
  have hθρ : ∀ y, dist b (θ y) < ρ := fun y => by
    have e1 : ycay b (θ y) = r * ycay i₀ y := by
      have e2 : ((θ y : ℍ) : ℂ) = cay b (r * ycay i₀ y) := rfl
      have e3 := one_sub_ne (hu1 y)
      have e4 : (b : ℂ) - conj (b : ℂ) ≠ 0 := conj_sub_ne b b
      rw [ycay, e2, cay, div_eq_iff]
      · field_simp; ring
      · rw [← sub_ne_zero] at e4 ⊢
        have : (b - conj (b : ℂ) * (r * ycay i₀ y)) / (1 - r * ycay i₀ y) - conj (b : ℂ) - 0
            = (b - conj (b : ℂ)) / (1 - r * ycay i₀ y) := by field_simp; ring
        rw [this]; exact div_ne_zero (by simpa using e4) e3
    have e2 := hu y
    rw [← e1, norm_ycay, hr] at e2
    by_contra hc
    push Not at hc
    rw [dist_comm] at hc
    rcases hc.eq_or_lt with h | h
    · rw [← h] at e2; exact lt_irrefl _ e2
    · exact lt_asymm e2 (tanh_lt (by linarith))
  obtain ⟨σ, hσ, hσ1, hσ2⟩ := h₀.lift (hq.hol.comp hθ) (fun y => hz _ (hθρ y)) (a := i₀) (b := z)
    (by rw [Function.comp_apply, hθ0, hb, hι1])
  have hcomp : ι ∘ σ = θ := lift_unique hq.hol (z₀ := i₀) (p := q ∘ θ)
    (by
      rw [dh_comp hq.hol hθ, hθ']
      refine mul_ne_zero (hq.dh_ne _) (mul_ne_zero (by exact_mod_cast hr0.ne') ?_)
      exact_mod_cast b.im_pos.ne')
    (hι.up_comp hσ) hθ (fun y => by rw [Function.comp_apply, hι1, hσ1]) (fun y => rfl)
    (by rw [Function.comp_apply, hσ2, hθ0, hb])
  have e1 := dh_comp (f := up ι) hι hσ i₀
  have e2 : up ι ∘ σ = up θ := by rw [← hcomp]; rfl
  rw [e2, hθ', hσ2] at e1
  have e3 := sp_deriv hσ i₀
  rw [hσ2, hi₀, UpperHalfPlane.I_im, mul_one, ← hi₀] at e3
  have e4 : r * b.im = ‖dh (up ι) z‖ * ‖dh (up σ) i₀‖ := by
    rw [← norm_mul, ← e1, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      Real.norm_of_nonneg b.im_pos.le]
  rw [e4]; gcongr


lemma square_growth {c:ℂ} (hc:‖c‖≤3) (v:ℂ):‖v‖^2-3≤‖f c v‖:=by
  by_cases hv:1≤‖v‖
  · have hh:=norm_sub_norm_le (v^D.val) (-c)
    rw [norm_neg,sub_neg_eq_add,norm_pow] at hh
    have hpow:‖v‖^2≤‖v‖^D.val:=pow_le_pow_right₀ hv D.two_le
    change ‖v‖^2-3≤‖v^D.val+c‖
    linarith
  · nlinarith [norm_nonneg v,norm_nonneg (f c v)]

/-- Orbits of points outside `D̄(0,3)` grow in every d≥2. -/
lemma norm_le_three {c : ℂ} (hc : ‖c‖ ≤ 3) {l : ℕ} {z m : ℂ} (h : IsCycle c l z m) {w : ℂ} (hw : w ∈ cyc c l z) :
    ‖w‖ ≤ 3 := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ n, 3 < ‖(f c)^[n] w‖ ∧ (1 ≤ n → ‖w‖ < ‖(f c)^[n] w‖) := by
    intro n; induction n with
    | zero => exact ⟨hcon, fun h => absurd h (by norm_num)⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      set v := (f c)^[n] w
      have e1 : ‖v‖ ^ 2 - 3 ≤ ‖f c v‖ := square_growth hc v
      have e2 : ‖w‖ ≤ ‖v‖ := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · simp [v, h0]
        · exact (ih.2 h0).le
      constructor
      · nlinarith [ih.1]
      · intro _; nlinarith [ih.1]
  have := (h1 l).2 h.pos
  rw [h.fix_of_mem hw] at this
  exact lt_irrefl _ this

lemma isConnected_ball_diff (S : Finset ℂ) {R : ℝ} (hR : 0 < R) : IsConnected (ball (0 : ℂ) R \ S) := by
  set U := OpenPartialHomeomorph.univBall (0 : ℂ) R
  have hs : U.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have ht : U.target = ball 0 R := OpenPartialHomeomorph.univBall_target _ hR
  have hi : InjOn U univ := hs ▸ U.injOn
  have hf : (U ⁻¹' (S : Set ℂ)).Finite := S.finite_toSet.preimage (hi.mono (subset_univ _))
  have h1 : IsConnected (U ⁻¹' (S : Set ℂ))ᶜ :=
    hf.countable.isConnected_compl_of_one_lt_rank (by rw [rank_real_complex]; norm_num)
  have h2 := h1.image U (OpenPartialHomeomorph.continuous_univBall _ _).continuousOn
  convert h2 using 1
  ext x; constructor
  · rintro ⟨h3, h4⟩
    rw [← ht] at h3
    exact ⟨U.symm x, by simpa [U.right_inv h3] using h4, U.right_inv h3⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨ht ▸ U.map_source (hs ▸ mem_univ y), hy⟩


/-- Degree-dependent escape scale, chosen once before the cycle and N. -/
def escapeRadius : ℝ := 10000+(100:ℝ)^D.val

/-- Quantitative area estimate for the actual escaping orbit. -/
theorem est_escape (hU : CuspUniformization) (hGB : GaussBonnet) : ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
    ∀ (c : ℂ) (N : ℕ), ‖c‖ ≤ 3 → escapeRadius ≤ ‖(f c)^[N] 0‖ → (∀ i < N, ‖(f c)^[i] 0‖ < escapeRadius) →
    ∀ (l : ℕ) (z m : ℂ), IsCycle c l z m → m ≠ 0 → 1 ≤ ‖m‖ ∧
    ∀ (k : ℕ), 1 ≤ k → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ‖1 - (m ^ k)⁻¹‖ ≤ δ →
      κ ^ 2 * (l / (104000 * δ)) ≤ 2 * π * (N + l) := by
  classical
  obtain ⟨ρ, hρ, hcirc⟩ := dist_circles hU (escapeRadius^D.val+3)
  have hr0 : 0 < Real.tanh (ρ / 2) := by have := tanh_lt (half_pos hρ); rwa [Real.tanh_zero] at this
  refine ⟨Real.tanh (ρ / 2), hr0, Real.tanh_lt_one _, fun c N hc hN hN' l z m h hm => ?_⟩
  have hf1 : ∀ v, ‖f c v‖ ≤ ‖v‖ ^ D.val + 3 := fun v => by
    change ‖v^D.val+c‖≤_
    exact (norm_add_le _ _).trans (by rw [norm_pow];linarith)
  have hf2 : ∀ v, ‖v‖ ^ 2 - 3 ≤ ‖f c v‖ :=square_growth hc
  have hRbig : (10000:ℝ)≤escapeRadius:=by unfold escapeRadius;linarith [show 0≤(100:ℝ)^D.val by positivity]
  have hRgt : (3:ℝ)^D.val+3<escapeRadius:=by
    unfold escapeRadius
    have hh: (3:ℝ)^D.val≤(100:ℝ)^D.val:=pow_le_pow_left₀ (by norm_num) (by norm_num) _
    linarith
  -- `N ≥ 3`
  have hd0:D.val≠0:=by have :=D.two_le;omega
  have h1 : ‖(f c)^[1] 0‖ ≤ 3 := by simpa [f,criticalIter,zero_pow hd0] using hc
  have h2 : ‖(f c)^[2] 0‖ ≤ (3:ℝ)^D.val+3 := by
    rw [Function.iterate_succ_apply']; refine (hf1 _).trans ?_
    gcongr
  have hN3 : 3 ≤ N := by
    by_contra hcon
    have : N = 0 ∨ N = 1 ∨ N = 2 := by lia
    rcases this with rfl | rfl | rfl
    · simp at hN;linarith
    · linarith
    · linarith
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by lia⟩
  set a := (f c)^[n + 1] 0
  set b := (f c)^[n] 0
  have hab : f c b = a := (Function.iterate_succ_apply' _ _ _).symm
  have haN : f c a = (f c)^[n + 2] 0 := (Function.iterate_succ_apply' _ _ _).symm
  set R := ‖(f c)^[n + 2] 0‖ / 2
  have hRN : ‖(f c)^[n + 2] 0‖ = 2 * R := by simp only [R]; ring
  have hR1 : 5000 ≤ R := by simp only [R]; linarith
  have ha4 : ‖a‖ < escapeRadius := hN' _ (by lia)
  have hfa1 := hf1 a; have hfa2 := hf2 a; have hfb := hf2 b
  rw [haN, hRN] at hfa1 hfa2
  rw [hab] at hfb
  have hR2 : R ≤ escapeRadius^D.val+3 := by
    have hh:=pow_le_pow_left₀ (norm_nonneg a) ha4.le D.val
    linarith
  have ha99:99≤‖a‖:=by
    by_contra! h
    have hh:‖a‖^D.val≤(100:ℝ)^D.val:=pow_le_pow_left₀ (norm_nonneg a) (by linarith) _
    have hNbig:10000+(100:ℝ)^D.val≤2*R:=by simpa only [escapeRadius,hRN] using hN
    linarith
  have hsmall : ∀ v : ℂ, ‖v‖ ^ 2 - 3 ≤ R → ‖v‖ ≤ R / 4 := fun v hv => by
    by_contra hcon; push Not at hcon; nlinarith [norm_nonneg v]
  have haR : ‖a‖ ≤ R / 40 := by
    by_contra hcon; push Not at hcon; nlinarith [norm_nonneg a]
  -- the domains
  set S : Finset ℂ := (Finset.Icc 1 (n + 1)).image (fun i => (f c)^[i] 0) ∪ cyc c l z
  have hmemS : ∀ i, 1 ≤ i → i ≤ n + 1 → (f c)^[i] 0 ∈ S := fun i h1 h2 =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.2 ⟨h1, h2⟩))
  have hZS : ∀ w ∈ cyc c l z, w ∈ S := fun w hw => Finset.mem_union_right _ hw
  have hScard : S.card ≤ n + 1 + l := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [h.card]
    have := Finset.card_image_le (s := Finset.Icc 1 (n + 1)) (f := fun i => (f c)^[i] 0)
    rw [Nat.card_Icc] at this
    lia
  have haS : a ∈ S := hmemS _ (by lia) le_rfl
  have hbS : b ∈ S := hmemS _ (by lia) (by lia)
  have hane : b ≠ a := by
    rintro he
    have : ‖b‖ ^ 2 - 3 ≤ ‖b‖ := by rw [he] at hfb ⊢; exact hfb
    rw [he] at this
    nlinarith [norm_nonneg a]
  have hS2 : 2 ≤ S.card := by
    have : ({b, a} : Finset ℂ) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc 2 = ({b, a} : Finset ℂ).card := (Finset.card_pair hane).symm
      _ ≤ _ := Finset.card_le_card this
  set Y : Set ℂ := ball 0 R \ S
  have hYo : IsOpen Y := isOpen_ball.sdiff S.finite_toSet.isClosed
  have hYc : IsConnected Y := isConnected_ball_diff S (by linarith)
  have hcY : c ∉ Y := fun hcY => hcY.2 (by have := hmemS 1 le_rfl (by lia); simpa [f,criticalIter,zero_pow hd0] using this)
  have hYsm : ∀ v, f c v ∈ Y → ‖v‖ ≤ R / 4 := fun v hv => hsmall v (by
    have := hv.1; rw [mem_ball_zero_iff] at this; linarith [hf2 v])
  have hYb : ∀ v, f c v ∈ Y → v ∈ Y := fun v hv => by
    refine ⟨by rw [mem_ball_zero_iff]; linarith [hYsm v hv], fun hvS => ?_⟩
    rcases Finset.mem_union.1 hvS with h3 | h3
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h3
      rw [Finset.mem_Icc] at hi
      rw [← Function.iterate_succ_apply' (f c)] at hv
      rcases hi.2.eq_or_lt with h4 | h4
      · subst h4
        have := hv.1; rw [mem_ball_zero_iff] at this
        have e : ‖(f c)^[(n + 1).succ] 0‖ = 2 * R := hRN
        linarith
      · exact hv.2 (hmemS _ (by lia) (by lia))
    · exact hv.2 (hZS _ (h.maps h3))
  have hZi : ∀ w ∈ cyc c l z, ∀ᶠ y in 𝓝[≠] w, y ∈ Y := fun w hw => by
    have h3 := norm_le_three hc h hw
    filter_upwards [eventually_compl_finset S w, nhdsWithin_le_nhds
      (isOpen_ball.mem_nhds (show w ∈ ball (0 : ℂ) R by rw [mem_ball_zero_iff]; linarith))] with y h1 h2
    exact ⟨h2, h1⟩
  have hbb : ∀ w, ∃ b, b ≠ w ∧ b ∈ S := fun w => by
    obtain ⟨b, hb, hbw⟩ := Finset.exists_mem_ne (by lia : 1 < S.card) w
    exact ⟨b, hbw, hb⟩
  have hz : z ∈ cyc c l z := h.mem 0
  obtain ⟨p₀, h₀⟩ := hU Y z hYo hYc (fun hzY => hzY.2 (hZS z hz)) (hZi z hz)
    (by obtain ⟨b, h1, h2⟩ := hbb z; exact ⟨b, h1, fun h => h.2 h2⟩)
  refine ⟨one_le_norm hcY hYb h hm h₀, fun k hk δ hδ hδ2 hmk => ?_⟩
  obtain ⟨q, hq⟩ := hU ((S : Set ℂ)ᶜ) z S.finite_toSet.isClosed.isOpen_compl (isConnected_compl_finset S)
    (by simpa using hZS z hz) (eventually_compl_finset S z)
    (by obtain ⟨b, h1, h2⟩ := hbb z; exact ⟨b, h1, by simpa using h2⟩)
  obtain ⟨E, hE1, hE2, hE3, hE4⟩ := core hU hYo hYc hcY hYb h hm (fun w hw hwY => hwY.2 (hZS w hw)) hZi
    (fun w _ => by obtain ⟨b, h1, h2⟩ := hbb w; exact ⟨b, h1, fun h => h.2 h2⟩) hk hδ hδ2 hmk h₀.toCov
  have hE5 := hE4 R (by linarith) (fun y hy => by simpa using hy.1) hYsm
  -- the inclusion
  obtain ⟨x₁, hx₁⟩ := hq.surj (p₀ UpperHalfPlane.I) (h₀.maps _).2
  obtain ⟨ι, hι, hι1, -⟩ := hq.toCov.lift h₀.hol (fun z => (h₀.maps z).2) hx₁
  have hιi : InjOn ι E := fun x hx y hy hxy => hE2 hx hy (by rw [← hι1, hxy, hι1])
  have hd : ∀ x ∈ E, Real.tanh (ρ / 2) * (ι x).im ≤ ‖dh (up ι) x‖ * x.im := fun x hx =>
    lift_deriv_ge h₀.toCov hq.toCov hι hι1 hρ fun y hy => by
      have h3 := hq.maps y
      refine ⟨?_, h3⟩
      rw [mem_ball_zero_iff]
      refine hcirc R a b hR1 hR2 ha99 haR (by linarith) q hq.hol (fun w => ?_) (ι x) y
        (by rw [hι1]; exact hE5 x hx) hy
      exact ⟨fun he => hq.maps w (by rw [he]; exact haS), fun he => hq.maps w (by rw [he]; exact hbS)⟩
  have hvol := volume_image_ge hι hE1 hιi hr0.le hd
  have hmeas : MeasurableSet (ι '' E) := by
    have h3 : MeasurableSet ((↑) '' E : Set ℂ) := UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.2 hE1
    have hG : ∀ z : ℍ, (up ι ∘ UpperHalfPlane.ofComplex) z = ι z := fun z => by simp
    have h4 : MeasurableSet ((up ι ∘ UpperHalfPlane.ofComplex) '' ((↑) '' E : Set ℂ)) := by
      refine h3.image_of_continuousOn_injOn ?_ ?_
      · rintro _ ⟨y, _, rfl⟩; exact (hι y).continuousAt.continuousWithinAt
      · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
        rw [hG, hG] at hxy; rw [hιi hx hy (UpperHalfPlane.ext hxy)]
    have h5 : ι '' E = (↑) ⁻¹' ((up ι ∘ UpperHalfPlane.ofComplex) '' ((↑) '' E : Set ℂ)) := by
      rw [image_image, image_congr fun z _ => hG z]
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩
      · rintro ⟨y, hy, hxy⟩; exact ⟨y, hy, UpperHalfPlane.ext hxy⟩
    rw [h5]; exact UpperHalfPlane.measurable_coe h4
  have hinj : InjOn q (ι '' E) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    rw [hι1, hι1] at hxy; rw [hE2 hx hy hxy]
  have hfin := hvol.trans (hGB S hS2 q hq.toCov _ hmeas hinj)
  have hfin2 : ENNReal.ofReal (Real.tanh (ρ / 2) ^ 2 * (l / (104000 * δ))) ≤ ENNReal.ofReal (2 * π * (S.card - 1)) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact (by gcongr : _ ≤ _).trans hfin
  have h5 : (2 : ℝ) ≤ S.card := by exact_mod_cast hS2
  have h6 : (S.card : ℝ) ≤ n + 1 + l := by exact_mod_cast hScard
  have hπ := Real.pi_pos
  have h7 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (by linarith))).1 hfin2
  refine h7.trans ?_
  push_cast
  gcongr
  linarith

end GeneralMultibrot.UnboundedFiniteOrbitArea

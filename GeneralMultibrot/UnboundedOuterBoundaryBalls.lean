/- Copyright (c) 2026 Kaarel Kurik and contributors. Apache-2.0.
Pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296 MLC/OuterB.lean
PartBalls. Actual finite hyperbolic-ball union outer boundary, on any
punctured plane, not conditioned on generic radius or transversality. -/
module
public import GeneralMultibrot.UnboundedOuterBoundaryGraph
public import GeneralMultibrot.UnboundedDiskMetric

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal
namespace GeneralMultibrot.UnboundedOuterBoundaryBalls
open UnboundedOuterBoundaryGraph UnboundedDiskMetric UnboundedCuspTheory
open GeneralMultibrot.CanonicalWinding
open GeneralMultibrot.UnboundedPLYLoopMetric (len)
set_option maxHeartbeats 3000000
def OuterBoundary : Prop := ∀ (E : Set ℂ), E.Finite → E.Nontrivial → ∀ P : ℂ → ℂ, Univ Eᶜ P → ∀ (N : Finset ℂ), (N : Set ℂ) ⊆ Eᶜ → ∀ R : ℝ, 0 < R →
  IsConnected (⋃ p ∈ N, Bl P p R) → ∃ s : ℂ → ℝ, (∀ p ∈ N, R ≤ s p ∧ s p ≤ R + 1) ∧ ∃ J : ℝ → ℂ, PwSmooth J ∧ J 0 = J 1 ∧ InjOn J (Ico 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, (∃ p ∈ N, ∃ a b : ℂ, ‖a‖ < 1 ∧ ‖b‖ < 1 ∧ P a = p ∧ P b = J t ∧ dd a b = s p) ∧
      J t ∉ ⋃ p ∈ N, Bl P p (s p) ∧ J t ∈ closure (outer (⋃ p ∈ N, Bl P p (s p)))) ∧
    (∀ z ∈ ⋃ p ∈ N, Bl P p (s p), wind J z = 1 ∨ wind J z = -1) ∧
    len Eᶜ J ≤ ENNReal.ofReal (N.card * (2 * π * Real.sinh (R + 1)))

section PartBalls

/-! ## 3. Hyperbolic balls -/

/-- the Euclidean radius of the hyperbolic disk of radius `R` about `0` -/
noncomputable def rr (R : ℝ) : ℝ := (Real.exp R - 1) / (Real.exp R + 1)

lemma rr_pos {R : ℝ} (hR : 0 < R) : 0 < rr R := div_pos (by linarith [Real.one_lt_exp_iff.2 hR]) (by positivity)
lemma rr_lt (R : ℝ) : rr R < 1 := by rw [rr, div_lt_one (by positivity)]; linarith

lemma dd_lt_iff {w : ℂ} (hw : ‖w‖ < 1) (R : ℝ) : dd 0 w < R ↔ ‖w‖ < rr R := by
  have := Real.exp_pos R
  rw [rr, ← Real.exp_lt_exp, exp_dd_zero hw, Pick.E, div_lt_iff₀ (by linarith), lt_div_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

lemma dd_eq_iff {w : ℂ} (hw : ‖w‖ < 1) (R : ℝ) : dd 0 w = R ↔ ‖w‖ = rr R := by
  have := Real.exp_pos R
  rw [rr, ← Real.exp_injective.eq_iff, exp_dd_zero hw, Pick.E, div_eq_iff (by linarith), eq_div_iff (by linarith)]
  constructor <;> intro h <;> linarith

lemma sinh_rr (R : ℝ) : 2 * rr R / (1 - rr R ^ 2) = Real.sinh R := by
  have h1 := Real.exp_pos R
  have h2 : 1 - rr R ^ 2 ≠ 0 := by
    have h3 := rr_lt R
    have h4 : -1 < rr R := by rw [rr, lt_div_iff₀ (by linarith)]; linarith
    nlinarith
  rw [Real.sinh_eq, Real.exp_neg, div_eq_iff h2, rr]
  field_simp
  ring

/-- the ball about `P a` as the image of a disk about `0` -/
lemma Bl_zero {Y : Set ℂ} {P : ℂ → ℂ} (hP : Univ Y P) {a : ℂ} (ha : ‖a‖ < 1) (R : ℝ) : Bl P (P a) R = (fun w => P (mob a w)) '' ball 0 (rr R) := by
  rw [Bl_eq hP ha]
  ext z; constructor
  · rintro ⟨b, ⟨h1, h2⟩, rfl⟩
    have h3 := mob_neg_lt ha h1
    rw [dd_mob] at h2
    exact ⟨mob (-a) b, mem_ball_zero_iff.2 ((dd_lt_iff h3 R).1 h2), by simp only []; rw [mob_neg_mob ha h1]⟩
  · rintro ⟨w, hw, rfl⟩
    have h1 := mem_ball_zero_iff.1 hw
    have h2 := h1.trans (rr_lt R)
    refine ⟨mob a w, ⟨norm_mob_lt ha h2, ?_⟩, rfl⟩
    have h3 := dd_mob_mob ha (x := 0) (y := w) (by simp) h2
    rw [mob_zero] at h3; rw [h3]; exact (dd_lt_iff h2 R).2 h1

/-- two hyperbolic circles of the same radius with different centers have finitely many common points -/
lemma circles_fin {b : ℂ} (hb : ‖b‖ < 1) (hb0 : b ≠ 0) {r : ℝ} (hr1 : r < 1) : {w : ℂ | ‖w‖ = r ∧ dd b w = dd 0 w}.Finite := by
  set t₀ : ℝ := ‖b‖ ^ 2 * (1 + r ^ 2) / 2 with ht₀
  set s₀ : ℝ := √((‖b‖ * r) ^ 2 - t₀ ^ 2) with hs₀
  refine (show ({(⟨t₀, s₀⟩ : ℂ) / conj b, (⟨t₀, -s₀⟩ : ℂ) / conj b} : Set ℂ).Finite by simp).subset ?_
  rintro w ⟨hw, hd⟩
  have hw1 : ‖w‖ < 1 := by rw [hw]; exact hr1
  have hcb : conj b ≠ 0 := (map_ne_zero _).2 hb0
  have h1 : pd b w = r := by
    have h2 := pd_le_of_dd hb hw1 (by simp) hw1 hd.le
    have h3 := pd_le_of_dd (by simp) hw1 hb hw1 hd.ge
    rw [pd_zero, hw] at h2 h3; exact le_antisymm h2 h3
  have hden : 0 < ‖1 - conj b * w‖ := norm_pos_iff.2 (Pick.den_ne hb hw1)
  have hr0 : 0 ≤ r := hw ▸ norm_nonneg w
  have h2 : ‖b - w‖ ^ 2 = r ^ 2 * ‖1 - conj b * w‖ ^ 2 := by
    rw [pd, div_eq_iff hden.ne'] at h1; rw [h1]; ring
  set z := conj b * w with hz
  have hzn : ‖z‖ ^ 2 = (‖b‖ * r) ^ 2 := by rw [hz, norm_mul, RCLike.norm_conj, hw]
  have h3 : z.re = t₀ := by
    have e1 : ‖b - w‖ ^ 2 = ‖b‖ ^ 2 + ‖w‖ ^ 2 - 2 * z.re := by
      simp only [Complex.sq_norm, normSq_apply, hz]; simp; ring
    have e2 : ‖1 - z‖ ^ 2 = 1 + ‖z‖ ^ 2 - 2 * z.re := by
      simp only [Complex.sq_norm, normSq_apply]; simp; ring
    rw [e1, e2, hzn, hw] at h2
    have h4 : 1 - r ^ 2 ≠ 0 := by nlinarith
    refine mul_right_cancel₀ h4 ?_
    rw [ht₀]; nlinarith
  have h4 : z.im ^ 2 = (‖b‖ * r) ^ 2 - t₀ ^ 2 := by
    rw [← hzn, ← h3, Complex.sq_norm, normSq_apply]; ring
  have h5 : w = z / conj b := by rw [hz, mul_div_cancel_left₀ _ hcb]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show z.im ^ 2 = s₀ ^ 2 by rw [hs₀, Real.sq_sqrt (by rw [← h4]; positivity), h4]) with h6 | h6
  · left; rw [h5]; congr 1; exact Complex.ext h3 h6
  · right; rw [h5]; congr 1; exact Complex.ext h3 h6

/-- the point of the circle of radius `r` -/
lemma circ_eq {r : ℝ} (hr : 0 < r) {θ θ' : ℝ} (h : (r : ℂ) * exp (θ * I) = r * exp (θ' * I)) : ∃ n : ℤ, θ' = θ + n * (2 * π) := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ (by exact_mod_cast hr.ne') h).symm
  refine ⟨n, ?_⟩
  have h1 : ((θ' : ℝ) : ℂ) * I = ((θ + n * (2 * π) : ℝ) : ℂ) * I := by rw [hn]; push_cast; ring
  exact_mod_cast mul_right_cancel₀ I_ne_zero h1

lemma circ_norm {r : ℝ} (hr : 0 < r) (θ : ℝ) : ‖(r : ℂ) * exp (θ * I)‖ = r := by
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr.le]

lemma circ_fin {r : ℝ} (hr : 0 < r) {F : Set ℂ} (hF : F.Finite) : {θ : ℝ | θ ∈ Icc 0 (2 * π) ∧ (r : ℂ) * exp (θ * I) ∈ F}.Finite := by
  have h1 : {θ : ℝ | θ ∈ Icc 0 (2 * π) ∧ (r : ℂ) * exp (θ * I) ∈ F} = ⋃ w ∈ F, {θ : ℝ | θ ∈ Icc 0 (2 * π) ∧ (r : ℂ) * exp (θ * I) = w} := by
    ext θ; simp
  rw [h1]
  refine hF.biUnion fun w _ => ?_
  rcases Set.eq_empty_or_nonempty {θ : ℝ | θ ∈ Icc 0 (2 * π) ∧ (r : ℂ) * exp (θ * I) = w} with h | ⟨θ₀, h2, h3⟩
  · rw [h]; exact finite_empty
  · refine (show ({θ₀ - 2 * π, θ₀, θ₀ + 2 * π} : Set ℝ).Finite by simp).subset ?_
    rintro θ ⟨h4, h5⟩
    obtain ⟨n, hn⟩ := circ_eq hr (h3.trans h5.symm)
    have hp := Real.two_pi_pos
    have a1 : (-2 : ℝ) < n := by by_contra! hc; nlinarith [h2.1, h2.2, h4.1, h4.2]
    have a2 : (n : ℝ) < 2 := by by_contra! hc; nlinarith [h2.1, h2.2, h4.1, h4.2]
    have b1 : -2 < n := by exact_mod_cast a1
    have b2 : n < 2 := by exact_mod_cast a2
    obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by omega
    · left; rw [hn]; push_cast; ring
    · right; left; rw [hn]; push_cast; ring
    · right; right; rw [mem_singleton_iff, hn]; push_cast; ring

/-- the coincidences of two projected circles, or of one with itself, are locally finite in number -/
lemma coinc_local {Y : Set ℂ} {P Q : ℂ → ℂ} (hP : Univ Y P) (hQ : Univ Y Q) (hPQ : P 0 = Q 0 → P = Q) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (x : ℝ × ℝ) :
    ∃ W ∈ 𝓝 x, (W ∩ {y | (y.1 ∈ Icc 0 (2 * π) ∧ y.2 ∈ Icc 0 (2 * π)) ∧ P (r * exp (y.1 * I)) = Q (r * exp (y.2 * I)) ∧
      ¬ (P = Q ∧ ∃ n : ℤ, y.2 = y.1 + n * (2 * π))}).Finite := by
  have hlt : ∀ θ : ℝ, ‖(r : ℂ) * exp (θ * I)‖ < 1 := fun θ => by rw [circ_norm hr]; exact hr1
  have hcc : Continuous fun θ : ℝ => (r : ℂ) * exp (θ * I) := by fun_prop
  have hP' : Continuous fun θ : ℝ => P (r * exp (θ * I)) := hP.diff.continuousOn.comp_continuous hcc fun θ => mem_ball1.2 (hlt θ)
  have hQ' : Continuous fun θ : ℝ => Q (r * exp (θ * I)) := hQ.diff.continuousOn.comp_continuous hcc fun θ => mem_ball1.2 (hlt θ)
  by_cases he : P (r * exp (x.1 * I)) = Q (r * exp (x.2 * I))
  · obtain ⟨T, k1, k2, k3, k4, k5⟩ := transfer hP hQ (hlt x.1) (hlt x.2) he.symm
    obtain ⟨U, hUo, hU, -, hUi⟩ := hQ.local_inj (mem_ball1.2 (hlt x.2))
    have hTc : Continuous fun θ : ℝ => T (r * exp (θ * I)) := k1.continuousOn.comp_continuous hcc fun θ => mem_ball1.2 (hlt θ)
    have hW : {y : ℝ × ℝ | T (r * exp (y.1 * I)) ∈ U ∧ (r : ℂ) * exp (y.2 * I) ∈ U} ∈ 𝓝 x :=
      ((hUo.preimage (hTc.comp continuous_fst)).inter (hUo.preimage (hcc.comp continuous_snd))).mem_nhds ⟨by
        change T _ ∈ U; rw [k4]; exact hU, hU⟩
    have hT0 : ‖T 0‖ < 1 := mem_ball1.1 (k2 (by simp))
    have hTi : ∀ a b : ℂ, ‖a‖ < 1 → ‖b‖ < 1 → T a = T b → a = b := fun a b ha hb h => dd_eq_zero ha hb (by rw [← k5 a b ha hb, h, dd_self])
    refine ⟨_, hW, ?_⟩
    have key : ∀ y : ℝ × ℝ, (T (r * exp (y.1 * I)) ∈ U ∧ (r : ℂ) * exp (y.2 * I) ∈ U) → P (r * exp (y.1 * I)) = Q (r * exp (y.2 * I)) →
        T (r * exp (y.1 * I)) = r * exp (y.2 * I) := fun y hy h => hUi hy.1 hy.2 (by rw [k3 _ (hlt _), h])
    by_cases hb : T 0 = 0
    · have hPQ' := hPQ (by rw [← k3 0 (by simp), hb])
      have hid : EqOn T id (ball 0 1) := hP.lift_unique k1 differentiableOn_id k2 (fun z hz => by
        have := k3 z (mem_ball1.1 hz); rw [← hPQ'] at this; exact this) (a := 0) (by simp) hb
      convert finite_empty
      rw [eq_empty_iff_forall_notMem]
      rintro y ⟨h1, -, h3, h4⟩
      have h5 := key y h1 h3
      rw [hid (mem_ball1.2 (hlt _))] at h5
      exact h4 ⟨hPQ', circ_eq hr h5⟩
    · have hF := circles_fin hT0 hb hr1
      have hF' : {a : ℂ | ‖a‖ < 1 ∧ T a ∈ {w : ℂ | ‖w‖ = r ∧ dd (T 0) w = dd 0 w}}.Finite :=
        Set.Finite.of_finite_image (f := T) (hF.subset (by rintro _ ⟨a, ha, rfl⟩; exact ha.2)) fun a ha b hb h => hTi a b ha.1 hb.1 h
      refine ((circ_fin hr hF').prod (circ_fin hr hF)).subset ?_
      rintro y ⟨h1, ⟨h2, h2'⟩, h3, -⟩
      have h5 := key y h1 h3
      have h6 : (r : ℂ) * exp (y.2 * I) ∈ {w : ℂ | ‖w‖ = r ∧ dd (T 0) w = dd 0 w} := by
        refine ⟨circ_norm hr _, ?_⟩
        rw [← h5, k5 _ _ (by simp) (hlt _), h5, dd, dd, pd_zero, pd_zero, circ_norm hr, circ_norm hr]
      exact ⟨⟨h2, hlt _, by rw [h5]; exact h6⟩, h2', h6⟩
  · refine ⟨{y | P (r * exp (y.1 * I)) ≠ Q (r * exp (y.2 * I))}, (isOpen_ne_fun (hP'.comp continuous_fst) (hQ'.comp continuous_snd)).mem_nhds he, ?_⟩
    convert finite_empty
    rw [eq_empty_iff_forall_notMem]
    rintro y ⟨h1, -, h2, -⟩
    exact h1 h2

/-- the coincidences are finite in number -/
lemma coinc_fin {Y : Set ℂ} {P Q : ℂ → ℂ} (hP : Univ Y P) (hQ : Univ Y Q) (hPQ : P 0 = Q 0 → P = Q) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    {y : ℝ × ℝ | (y.1 ∈ Icc 0 (2 * π) ∧ y.2 ∈ Icc 0 (2 * π)) ∧ P (r * exp (y.1 * I)) = Q (r * exp (y.2 * I)) ∧
      ¬ (P = Q ∧ ∃ n : ℤ, y.2 = y.1 + n * (2 * π))}.Finite := by
  set Z := {y : ℝ × ℝ | (y.1 ∈ Icc 0 (2 * π) ∧ y.2 ∈ Icc 0 (2 * π)) ∧ P (r * exp (y.1 * I)) = Q (r * exp (y.2 * I)) ∧
      ¬ (P = Q ∧ ∃ n : ℤ, y.2 = y.1 + n * (2 * π))} with hZ
  have h1 : (Icc 0 (2 * π) ×ˢ Icc 0 (2 * π) ∩ Z).Finite := by
    refine (isCompact_Icc.prod isCompact_Icc).induction_on (p := fun s : Set (ℝ × ℝ) => (s ∩ Z).Finite) (by simp)
      (fun s t hst ht => ht.subset (inter_subset_inter_left _ hst)) (fun s t hs ht => by rw [union_inter_distrib_right]; exact hs.union ht) fun x _ => ?_
    obtain ⟨W, hW, h⟩ := coinc_local hP hQ hPQ hr hr1 x
    exact ⟨W, mem_nhdsWithin_of_mem_nhds hW, h⟩
  exact h1.subset fun y hy => ⟨hy.1, hy⟩

lemma open_image {f : ℂ → ℂ} {O S : Set ℂ} (hO : IsOpen O) (hf : DifferentiableOn ℂ f O) (hd : ∀ z ∈ O, deriv f z ≠ 0) (hS : IsOpen S) (hSO : S ⊆ O) :
    IsOpen (f '' S) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  rw [← ((hf.analyticAt (hO.mem_nhds (hSO hz))).hasStrictDerivAt).map_nhds_eq (hd z (hSO hz))]
  exact image_mem_map (hS.mem_nhds hz)

/-- **The balls form a system of curves.** `p` is the covering `P p` with `P p 0 = p`; the circles are the images of the circle of radius `rr R`. -/
theorem ballSys {ι : Type*} [Finite ι] {Y : Set ℂ} {P : ι → ℂ → ℂ} (hP : ∀ i, Univ Y (P i)) (hinj : ∀ i j, P i 0 = P j 0 → i = j) {R : ℝ} (hR : 0 < R)
    (hc : IsConnected (⋃ i, P i '' ball 0 (rr R))) :
    Sys (fun i ζ => P i (rr R * exp ζ)) (-Real.log (rr R)) (⋃ i, P i '' ball 0 (rr R)) := by
  have hr := rr_pos hR
  have hr1 := rr_lt R
  have hn : ∀ ζ : ℂ, ‖(rr R : ℂ) * exp ζ‖ = rr R * Real.exp ζ.re := fun ζ => by
    rw [norm_mul, norm_exp, norm_real, Real.norm_of_nonneg hr.le]
  have hlt : ∀ ζ : ℂ, ζ.re < -Real.log (rr R) → ‖(rr R : ℂ) * exp ζ‖ < 1 := fun ζ hζ => by
    rw [hn, ← lt_div_iff₀' hr, one_div, ← Real.lt_log_iff_exp_lt (inv_pos.2 hr), Real.log_inv]; exact hζ
  have hder : ∀ i ζ, ζ.re < -Real.log (rr R) → HasDerivAt (fun ζ => P i (rr R * exp ζ)) (deriv (P i) (rr R * exp ζ) * (rr R * exp ζ)) ζ := fun i ζ hζ => by
    have h1 : HasDerivAt (P i) (deriv (P i) (rr R * exp ζ)) (rr R * exp ζ) :=
      ((hP i).diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball1.2 (hlt ζ hζ)))).hasDerivAt
    exact h1.comp ζ ((hasDerivAt_exp ζ).const_mul _)
  have hcb : closedBall (0 : ℂ) (rr R) ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hK : IsCompact (⋃ i, P i '' closedBall 0 (rr R)) :=
    isCompact_iUnion fun i => (isCompact_closedBall _ _).image_of_continuousOn ((hP i).diff.continuousOn.mono hcb)
  have hVK : (⋃ i, P i '' ball 0 (rr R)) ⊆ ⋃ i, P i '' closedBall 0 (rr R) := iUnion_mono fun i => image_mono ball_subset_closedBall
  have hop : IsOpen (⋃ i, P i '' ball 0 (rr R)) := isOpen_iUnion fun i =>
    open_image isOpen_ball (hP i).diff (hP i).deriv_ne isOpen_ball (ball_subset_closedBall.trans hcb)
  refine ⟨neg_pos.2 (Real.log_neg hr hr1), fun i ζ hζ => (hder i ζ hζ).differentiableAt.differentiableWithinAt, fun i ζ hζ => ?_, fun i ζ hζ => ?_, hop,
    hc.2, hK.isBounded.subset hVK, fun z hz => ?_, fun i θ => ?_, fun i => ?_⟩
  · rw [(hder i ζ hζ).deriv]
    exact mul_ne_zero ((hP i).deriv_ne _ (mem_ball1.2 (hlt ζ hζ))) (mul_ne_zero (by exact_mod_cast hr.ne') (exp_ne_zero _))
  · refine mem_iUnion.2 ⟨i, _, mem_ball_zero_iff.2 ?_, rfl⟩
    rw [hn]; exact mul_lt_of_lt_one_right hr (Real.exp_lt_one_iff.2 hζ)
  · rw [frontier, hop.interior_eq] at hz
    obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 (closure_minimal hVK hK.isClosed hz.1)
    have h1 : ‖w‖ = rr R := le_antisymm (mem_closedBall_zero_iff.1 hw) (by
      by_contra! h; exact hz.2 (mem_iUnion.2 ⟨i, w, mem_ball_zero_iff.2 h, rfl⟩))
    refine ⟨i, arg w, ?_⟩
    rw [← h1, norm_mul_exp_arg_mul_I]
  · rw [show ((θ + 2 * π : ℝ) * I : ℂ) = θ * I + 2 * π * I by push_cast; ring, exp_add, exp_two_pi_mul_I, mul_one]
  · have h1 : ∀ j, _ := fun j => coinc_fin (hP i) (hP j) (fun h => by rw [hinj i j h]) hr hr1
    refine (finite_iUnion fun j => (h1 j).image Prod.fst).subset ?_
    rintro θ ⟨hθ, j, θ', he, hne⟩
    obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos θ' 0
    rw [zsmul_eq_mul, zero_add] at hn
    have hen : exp ((θ' + n * (2 * π) : ℝ) * I) = exp (θ' * I) := by
      rw [show ((θ' + n * (2 * π) : ℝ) * I : ℂ) = θ' * I + n * (2 * π * I) by push_cast; ring, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
    refine mem_iUnion.2 ⟨j, (θ, θ' + n * (2 * π)), ⟨⟨hθ, Ico_subset_Icc_self hn⟩, ?_, ?_⟩, rfl⟩
    · rw [hen]; exact he
    · rintro ⟨h2, m, hm⟩
      refine hne ⟨hinj i j (by rw [h2]), m - n, ?_⟩
      push_cast; linarith

/-- **The outer boundary of a finite union of balls** (`ArmLoop.OuterBoundary`). It holds for every radius: the generic choice of the radii in the paper is
not needed. -/
theorem outer_balls {E : Set ℂ} (hE : E.Finite) {P : ℂ → ℂ} (hP : Univ Eᶜ P) {N : Finset ℂ} (hN : (N : Set ℂ) ⊆ Eᶜ) {R : ℝ} (hR : 0 < R)
    (hc : IsConnected (⋃ p ∈ N, Bl P p R)) : ∃ J : ℝ → ℂ, PwSmooth J ∧ J 0 = J 1 ∧ InjOn J (Ico 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, (∃ p ∈ N, ∃ a b : ℂ, ‖a‖ < 1 ∧ ‖b‖ < 1 ∧ P a = p ∧ P b = J t ∧ dd a b = R) ∧
      J t ∈ frontier (outer (⋃ p ∈ N, Bl P p R))) ∧
    (∀ z ∈ ⋃ p ∈ N, Bl P p R, wind J z = 1 ∨ wind J z = -1) ∧ len Eᶜ J ≤ ENNReal.ofReal (N.card * (2 * π * Real.sinh R)) := by
  have hYo : IsOpen Eᶜ := hE.isClosed.isOpen_compl
  have hYc : IsPreconnected Eᶜ := (isPathConnected_compl hE).isConnected.isPreconnected
  have hr := rr_pos hR
  have hr1 := rr_lt R
  choose a ha haP using fun p : N => hP.surj hYo hYc p (hN p.2)
  have ha1 : ∀ p, ‖a p‖ < 1 := fun p => mem_ball1.1 (ha p)
  set Pp : N → ℂ → ℂ := fun p w => P (mob (a p) w) with hPp
  have hPU : ∀ p, Univ Eᶜ (Pp p) := fun p => univ_mob hP (ha1 p)
  have hP0 : ∀ p, Pp p 0 = p := fun p => by simp only [hPp]; rw [mob_zero, haP]
  have hV : (⋃ p ∈ N, Bl P p R) = ⋃ p : N, Pp p '' ball 0 (rr R) := by
    rw [iUnion_subtype]
    refine iUnion₂_congr fun p hp => ?_
    have := Bl_zero hP (ha1 ⟨p, hp⟩) R
    rw [haP] at this; exact this
  rw [hV] at hc ⊢
  have H := ballSys hPU (fun i j h => Subtype.ext (by rw [← hP0 i, ← hP0 j, h])) hR hc
  have : Nonempty N := by
    obtain ⟨z, hz⟩ := hc.1
    exact ⟨(mem_iUnion.1 hz).choose⟩
  obtain ⟨J, h1, h2, h3, h4, h5, h6⟩ := H.exists_loop
  refine ⟨J, h1, h2, h3, fun t ht => ⟨?_, h4 t ht⟩, h5, ?_⟩
  · obtain ⟨p, θ, -, h7⟩ := H.L_K (h4 t ht)
    have h8 := circ_norm hr θ
    have h9 : ‖(rr R : ℂ) * exp (θ * I)‖ < 1 := by rw [h8]; exact hr1
    refine ⟨p, p.2, a p, mob (a p) (rr R * exp (θ * I)), ha1 p, norm_mob_lt (ha1 p) h9, haP p, h7.symm, ?_⟩
    have h10 := dd_mob_mob (ha1 p) (x := 0) (by simp) h9
    rw [mob_zero] at h10; rw [h10]; exact (dd_eq_iff h9 R).2 h8
  · have h7 := h6 Eᶜ (Real.sinh R) (Real.sinh_nonneg_iff.2 hR.le) fun p θ => by
      have h8 := circ_norm hr θ
      have h9 : ‖(rr R : ℂ) * exp (θ * I)‖ < 1 := by rw [h8]; exact hr1
      have h10 := (hPU p).lam_mul hYo (mem_ball1.2 h9)
      have h11 : HasDerivAt (fun ζ => Pp p (rr R * exp ζ)) (deriv (Pp p) (rr R * exp (θ * I)) * (rr R * exp (θ * I))) (θ * I) := by
        have h1 : HasDerivAt (Pp p) (deriv (Pp p) (rr R * exp (θ * I))) (rr R * exp (θ * I)) :=
          ((hPU p).diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball1.2 h9))).hasDerivAt
        exact HasDerivAt.comp (h₂ := Pp p) (θ * I : ℂ) h1 ((hasDerivAt_exp (θ * I)).const_mul (rr R : ℂ))
      rw [h11.deriv, norm_mul, ← mul_assoc, h10, h8, ← sinh_rr]; ring
    rwa [Fintype.card_coe] at h7

/-- **`OuterBoundary` is a theorem.** -/
theorem outerBoundary : OuterBoundary := fun E hE _ P hP N hN R hR hc => by
  obtain ⟨J, h1, h2, h3, h4, h5, h6⟩ := outer_balls hE hP hN hR hc
  have hVo : IsOpen (⋃ p ∈ N, Bl P p R) := by
    have hYo : IsOpen Eᶜ := hE.isClosed.isOpen_compl
    have hYc : IsPreconnected Eᶜ := (isPathConnected_compl hE).isConnected.isPreconnected
    refine isOpen_biUnion fun p hp => ?_
    obtain ⟨a, ha, rfl⟩ := hP.surj hYo hYc p (hN hp)
    rw [Bl_zero hP (mem_ball1.1 ha)]
    have hU := univ_mob hP (mem_ball1.1 ha)
    exact open_image isOpen_ball hU.diff hU.deriv_ne isOpen_ball (ball_subset_ball (rr_lt R).le)
  have hVb : ∀ t ∈ Icc (0 : ℝ) 1, J t ∉ ⋃ p ∈ N, Bl P p R := fun t ht h => by
    have h7 := frontier_subset_closure (h4 t ht).2
    have h8 : Disjoint (⋃ p ∈ N, Bl P p R) (outer (⋃ p ∈ N, Bl P p R)) := disjoint_left.2 fun z hz hz' => hz'.1 (subset_closure hz)
    exact disjoint_left.1 (h8.closure_right hVo) h h7
  refine ⟨fun _ => R, fun p _ => ⟨le_rfl, by linarith⟩, J, h1, h2, h3, fun t ht => ⟨(h4 t ht).1, hVb t ht, frontier_subset_closure (h4 t ht).2⟩, h5,
    h6.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have := Real.sinh_le_sinh.2 (show R ≤ R + 1 by linarith)
  have := Real.pi_pos
  gcongr

end PartBalls

end GeneralMultibrot.UnboundedOuterBoundaryBalls

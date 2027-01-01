/- Adapted from Kaarel Kurik, MLC/MotionFacts.lean §4, Apache-2.0, pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296. License: ported/LICENSE-Kurik-Apache-2.0. Actual image disk, full compact continuum, annular uniformization and universal modulus bound with global deck fibers. -/
module
public import GeneralMultibrot.ActualMotionRadialModulus
public import GeneralMultibrot.ActualJordanRingHeight
@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function MeasureTheory TauCeti
open scoped Real ENNReal ComplexConjugate
namespace GeneralMultibrot.ActualMotionCircularStrip
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S S_mono)
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S cs ds ds_mem ds_diff ds_cs cs_mem)
open GeneralMultibrot.ActualMotionBersDifferential (An WQ ring_lift motion_wq motion_an_three)
open GeneralMultibrot.ActualJordanRingHeight (RingCoordinates actual_ring_coordinates_exists)
open GeneralMultibrot.CanonicalIdeal (AF)
open GeneralMultibrot.BoundedUniversalCoverCore (DCov)
open GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedDiskMetric.Pick
open GeneralMultibrot.UnboundedMotionDisplaceAux
open GeneralMultibrot.UnboundedPLYLoopMetric
open GeneralMultibrot.UnboundedArcDerivativeSum (φ_le)
open GeneralMultibrot.Slod
set_option maxHeartbeats 3600000
lemma out_conn (r : ℝ) (hr : 0 < r) : IsPreconnected {v : ℂ | r < ‖v‖} := by
  have hp : 0 < 2 * π := by positivity
  have h1 : {v : ℂ | r < ‖v‖} = ex '' {z : ℂ | Real.log r / (2 * π) < z.im} := by
    ext v
    have h2 : ∀ z, r < ‖ex z‖ ↔ Real.log r / (2 * π) < z.im := fun z => by rw [ex_norm, ← Real.log_lt_iff_lt_exp hr, div_lt_iff₀ hp, mul_comm]
    constructor
    · intro hv
      have h0 : v ≠ 0 := norm_pos_iff.1 (hr.trans hv)
      exact ⟨lo v, (h2 _).1 (by rw [ex_lo h0]; exact hv), ex_lo h0⟩
    · rintro ⟨z, hz, rfl⟩; exact (h2 z).2 hz
  rw [h1]
  exact ((convex_halfSpace_im_gt _).isPreconnected).image _ ex_diff.continuous.continuousOn

/-- the punctured disk has degree `±1` over the punctured disk -/
lemma degree {H : ℂ ≃ₜ ℂ} {π₁ π₂ h k : ℂ → ℂ} (L : HL H π₁ π₂ h k) (h0 : h 0 = 0) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ (G₀ : ℂ → ℂ) (N : ℤ), ContinuousOn G₀ (S (Real.log (1 / ρ) / (2 * π))) ∧ (∀ z ∈ S (Real.log (1 / ρ) / (2 * π)), ex (G₀ z) = h (ex (-z))) ∧ (N = 1 ∨ N = -1) ∧
      ∀ z ∈ S (Real.log (1 / ρ) / (2 * π)), G₀ (z + 1) = G₀ z + N := by
  have hp : 0 < 2 * π := by positivity
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hk0 : k 0 = 0 := by have := L.kh 0 h00; rwa [h0] at this
  have hlog : ∀ r : ℝ, 0 < r → r < 1 → 0 < Real.log (1 / r) / (2 * π) := fun r h1 h2 => div_pos (Real.log_pos (by rw [lt_div_iff₀ h1]; linarith)) hp
  set a := Real.log (1 / ρ) / (2 * π) with ha
  have hin' : ∀ z ∈ S a, ex (-z) ∈ ball (0 : ℂ) 1 ∧ h (ex (-z)) ≠ 0 := fun z hz => by
    have h2 := mem_ball_zero_iff.2 ((exn_mem hρ).2 hz).2
    exact ⟨h2, fun h3 => ex_ne (-z) (by rw [← L.kh _ h2, h3, hk0])⟩
  have hexc : Continuous fun z : ℂ => ex (-z) := ex_diff.continuous.comp continuous_neg
  have hz₀ := mid_mem (hlog ρ hρ hρ1)
  have hhc : ContinuousOn (fun z => h (ex (-z))) (S a) := L.hc.comp hexc.continuousOn fun z hz => (hin' z hz).1
  obtain ⟨G₀, g1, g2, -⟩ := ex_lift (convex_S a) hhc (fun z hz => (hin' z hz).2) hz₀ (ex_lo (hin' _ hz₀).2)
  have exn1 : ∀ z, ex (-(z + 1)) = ex (-z) := fun z => by rw [← ex_add_one (-(z + 1))]; congr 1; ring
  have per : ∀ (c : ℝ), 0 < c → ∀ F : ℂ → ℂ, ContinuousOn F (S c) → (∀ z ∈ S c, ex (F (z + 1)) = ex (F z)) → ∃ N : ℤ, ∀ z ∈ S c, F (z + 1) = F z + N := fun c hc F hF h1 => by
    obtain ⟨N, hN⟩ := int_diff (convex_S c).isPreconnected (f := fun z => F (z + 1)) (g := fun z => F z) (hF.comp (by fun_prop) fun z hz => add_one_mem hz) hF h1 ⟨_, mid_mem hc⟩
    exact ⟨N, fun z hz => hN z hz⟩
  obtain ⟨N, hN⟩ := per a (hlog ρ hρ hρ1) G₀ g1 fun z hz => by rw [g2 _ (add_one_mem hz), g2 z hz, exn1]
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ u : ℂ, ‖u‖ ≤ ρ → ‖h u‖ ≤ r := by
    have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ1
    obtain ⟨u₀, hu₀, hmax⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_isMaxOn ⟨0, mem_closedBall_self hρ.le⟩ (L.hc.mono hsub).norm
    exact ⟨max ‖h u₀‖ (1 / 2), lt_max_of_lt_right (by norm_num), max_lt (mem_ball_zero_iff.1 (L.hm (hsub hu₀))) (by norm_num), fun u hu => le_max_of_le_left (hmax (mem_closedBall_zero_iff.2 hu))⟩
  set c := Real.log (1 / r) / (2 * π) with hc
  have hkin : ∀ z ∈ S c, ex (-z) ∈ ball (0 : ℂ) 1 ∧ ρ < ‖k (ex (-z))‖ ∧ ‖k (ex (-z))‖ < 1 := fun z hz => by
    obtain ⟨h1, h2⟩ := (exn_mem hr0).2 hz
    have h3 := mem_ball_zero_iff.2 h2
    refine ⟨h3, ?_, mem_ball_zero_iff.1 (L.km h3)⟩
    by_contra! h4
    have := hr _ h4
    rw [L.hk _ h3] at this; linarith
  have hz₁ := mid_mem (hlog r hr0 hr1)
  have hkne : ∀ z ∈ S c, k (ex (-z)) ≠ 0 := fun z hz => norm_pos_iff.1 (hρ.trans (hkin z hz).2.1)
  obtain ⟨B₀, b1, b2, -⟩ := ex_lift (convex_S c) (L.kc.comp hexc.continuousOn fun z hz => (hkin z hz).1) hkne hz₁ (ex_lo (hkne _ hz₁))
  set B : ℂ → ℂ := fun z => -B₀ z with hB
  have B1 : ContinuousOn B (S c) := b1.neg
  have B2 : ∀ z ∈ S c, ex (-B z) = k (ex (-z)) := fun z hz => by simp only [hB, neg_neg]; exact b2 z hz
  have B3 : MapsTo B (S c) (S a) := fun z hz => (exn_mem hρ).1 (by rw [B2 z hz]; exact (hkin z hz).2)
  obtain ⟨N', hN'⟩ := per c (hlog r hr0 hr1) B₀ b1 fun z hz => by
    rw [b2 _ (add_one_mem hz), b2 z hz]; change k (ex (-(z + 1))) = k (ex (-z)); rw [exn1]
  have hNB : ∀ z ∈ S c, B (z + 1) = B z + (-N' : ℤ) := fun z hz => by simp only [hB]; rw [hN' z hz]; push_cast; ring
  have hNN : N * N' = 1 := by
    obtain ⟨M, hM⟩ := int_diff (convex_S c).isPreconnected (f := fun z => G₀ (B z)) (g := fun z => -z) (g1.comp B1 B3) continuousOn_neg (fun z hz => by
      rw [g2 _ (B3 hz), B2 z hz, L.hk _ (hkin z hz).1]) ⟨_, hz₁⟩
    have h1 := hM _ hz₁
    have h2 := hM _ (add_one_mem hz₁)
    beta_reduce at h1 h2
    rw [hNB _ hz₁, per_int (f := G₀) (c := N) hN (B3 hz₁), Int.cast_neg] at h2
    have h3 : ((N * N' : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by push_cast; linear_combination h1 - h2
    exact_mod_cast h3
  exact ⟨G₀, N, g1, g2, int_unit hNN, hN⟩

section Image
variable {H : ℂ ≃ₜ ℂ} {π₁ π₂ h k : ℂ → ℂ} (L : HL H π₁ π₂ h k) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
include L hρ hρ1

lemma img_sub : h '' closedBall 0 ρ ⊆ ball 0 1 := by
  rintro - ⟨u, hu, rfl⟩; exact L.hm (closedBall_subset_ball hρ1 hu)

lemma img_compact : IsCompact (h '' closedBall 0 ρ) := (isCompact_closedBall _ _).image_of_continuousOn (L.hc.mono (closedBall_subset_ball hρ1))

lemma img_conn : IsConnected (h '' closedBall 0 ρ) :=
  (((convex_closedBall (0 : ℂ) ρ).isConnected ⟨0, mem_closedBall_self hρ.le⟩)).image _ (L.hc.mono (closedBall_subset_ball hρ1))

lemma img_nontrivial : (h '' closedBall 0 ρ).Nontrivial := by
  have h1 : (0 : ℂ) ∈ closedBall (0 : ℂ) ρ := mem_closedBall_self hρ.le
  have h2 : (ρ : ℂ) ∈ closedBall (0 : ℂ) ρ := by rw [mem_closedBall_zero_iff, norm_real, Real.norm_of_nonneg hρ.le]
  refine ⟨h 0, ⟨0, h1, rfl⟩, h ρ, ⟨_, h2, rfl⟩, fun e => ?_⟩
  have := L.inj (closedBall_subset_ball hρ1 h1) (closedBall_subset_ball hρ1 h2) e
  exact hρ.ne (by exact_mod_cast this)

/-- the ring around the image -/
lemma ring_eq : (h '' closedBall 0 ρ ∪ {v : ℂ | 1 ≤ ‖v‖})ᶜ = (fun z => h (ex (-z))) '' S (Real.log (1 / ρ) / (2 * π)) := by
  ext v
  constructor
  · intro hv
    rw [mem_compl_iff, mem_union, not_or] at hv
    have h1 : v ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (not_le.1 hv.2)
    have h2 := L.km h1
    have h3 : ρ < ‖k v‖ := by
      by_contra! hc; exact hv.1 ⟨k v, mem_closedBall_zero_iff.2 hc, L.hk v h1⟩
    have h4 : ex (-(-lo (k v))) = k v := by rw [neg_neg]; exact ex_lo (norm_pos_iff.1 (hρ.trans h3))
    exact ⟨-lo (k v), (exn_mem hρ).1 (by rw [h4]; exact ⟨h3, mem_ball_zero_iff.1 h2⟩), by beta_reduce; rw [h4, L.hk v h1]⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := (exn_mem hρ).2 hz
    have h3 := mem_ball_zero_iff.2 h2
    rw [mem_compl_iff, mem_union, not_or]
    refine ⟨?_, not_le.2 (mem_ball_zero_iff.1 (L.hm h3))⟩
    rintro ⟨u, hu, e⟩
    have := L.inj (closedBall_subset_ball hρ1 hu) h3 e
    rw [mem_closedBall_zero_iff, this] at hu; linarith

lemma exn_ball {z : ℂ} (hz : z ∈ S (Real.log (1 / ρ) / (2 * π))) : ex (-z) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 ((exn_mem hρ).2 hz).2

lemma gc : ContinuousOn (fun z => h (ex (-z))) (S (Real.log (1 / ρ) / (2 * π))) :=
  L.hc.comp (ex_diff.continuous.comp continuous_neg).continuousOn fun _ hz => exn_ball L hρ hρ1 hz

lemma apos : 0 < Real.log (1 / ρ) / (2 * π) := div_pos (Real.log_pos (by rw [lt_div_iff₀ hρ]; linarith)) (by positivity)

lemma ring_conn : IsConnected (h '' closedBall 0 ρ ∪ {v : ℂ | 1 ≤ ‖v‖})ᶜ := by
  rw [ring_eq L hρ hρ1]
  exact ((convex_S _).isConnected ⟨_, mid_mem (apos L hρ hρ1)⟩).image _ (gc L hρ hρ1)

lemma img_full : IsPreconnected (h '' closedBall 0 ρ)ᶜ := by
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ u : ℂ, ‖u‖ ≤ ρ → ‖h u‖ ≤ r := by
    have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ1
    obtain ⟨u₀, hu₀, hmax⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_isMaxOn ⟨0, mem_closedBall_self hρ.le⟩ (L.hc.mono hsub).norm
    exact ⟨max ‖h u₀‖ (1 / 2), lt_max_of_lt_right (by norm_num), max_lt (mem_ball_zero_iff.1 (L.hm (hsub hu₀))) (by norm_num), fun u hu => le_max_of_le_left (hmax (mem_closedBall_zero_iff.2 hu))⟩
  have hnr : ∀ v : ℂ, r < ‖v‖ → v ∉ h '' closedBall 0 ρ := by
    rintro - hv ⟨u, hu, rfl⟩; exact absurd (hr u (mem_closedBall_zero_iff.1 hu)) (not_le.2 hv)
  have h1 : (h '' closedBall 0 ρ)ᶜ = (h '' closedBall 0 ρ ∪ {v : ℂ | 1 ≤ ‖v‖})ᶜ ∪ {v : ℂ | r < ‖v‖} := by
    ext v
    constructor
    · intro hv
      by_cases h2 : 1 ≤ ‖v‖
      · exact Or.inr (hr1.trans_le h2)
      · exact Or.inl (by rw [mem_compl_iff, mem_union, not_or]; exact ⟨hv, h2⟩)
    · rintro (hv | hv)
      · rw [mem_compl_iff, mem_union, not_or] at hv; exact hv.1
      · exact hnr v hv
  have h2 : (((1 + r) / 2 : ℝ) : ℂ) ∈ (h '' closedBall 0 ρ ∪ {v : ℂ | 1 ≤ ‖v‖})ᶜ ∩ {v : ℂ | r < ‖v‖} := by
    have hn : ‖(((1 + r) / 2 : ℝ) : ℂ)‖ = (1 + r) / 2 := by rw [norm_real, Real.norm_of_nonneg (by linarith)]
    have h3 : r < ‖(((1 + r) / 2 : ℝ) : ℂ)‖ := by rw [hn]; linarith
    refine ⟨?_, h3⟩
    rw [mem_compl_iff, mem_union, not_or]
    exact ⟨hnr _ h3, by rw [mem_setOf_eq, hn]; linarith⟩
  rw [h1]
  exact (ring_conn L hρ hρ1).isPreconnected.union _ h2.1 h2.2 (out_conn r hr0)

end Image

/-- a closed curve in a hyperbolic disk does not wind around the points outside the disk -/
lemma wind_ball {Γ : ℝ → ℂ} (hΓ : ContinuousOn Γ (Icc 0 1)) (h01 : Γ 0 = Γ 1) {c : ℂ} {r : ℝ} (hc : ‖c‖ < 1) (hr1 : r ≤ 1) (h1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖Γ t‖ < 1)
    (h2 : ∀ t ∈ Icc (0 : ℝ) 1, ‖φ c (Γ t)‖ < r) {q : ℂ} (hw : GeneralMultibrot.CanonicalWinding.wind Γ q ≠ 0) : ‖φ c q‖ < r := by
  by_contra! hq
  have hc' : ‖-c‖ < 1 := by rwa [norm_neg]
  have hsub : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball hr1
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hr0 : 0 < r := (norm_nonneg _).trans_lt (h2 0 h00)
  have hne : ∀ u ∈ ball (0 : ℂ) r, φ (-c) u - q ≠ 0 := fun u hu h => by
    rw [← sub_eq_zero.1 h, phi_neg' hc (mem_ball_zero_iff.1 (hsub hu))] at hq
    exact absurd (mem_ball_zero_iff.1 hu) (not_lt.2 hq)
  have h0m : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr0
  obtain ⟨F, f1, f2, -⟩ := ex_lift (convex_ball (0 : ℂ) r) (((φ_diff hc').continuousOn.mono hsub).sub continuousOn_const) hne h0m (ex_lo (hne 0 h0m))
  have hm : MapsTo (fun t => φ c (Γ t)) (Icc 0 1) (ball 0 r) := fun t ht => mem_ball_zero_iff.2 (h2 t ht)
  have h3 := GeneralMultibrot.CanonicalWinding.wind_eq (J := Γ) (q := q) (L := fun t => -(2 * π * I) * F (φ c (Γ t)))
    (continuousOn_const.mul (f1.comp ((φ_diff hc).continuousOn.comp hΓ fun t ht => mem_ball_zero_iff.2 (h1 t ht)) hm)) (fun t ht => by
      have := f2 _ (hm ht)
      change ex (F (φ c (Γ t))) = φ (-c) (φ c (Γ t)) - q at this
      rw [φ_neg hc (h1 t ht)] at this; exact this)
  beta_reduce at h3
  rw [h01, sub_self] at h3
  exact hw ((mul_eq_zero.1 h3.symm).resolve_left tpi)

/-- the core curve of a thick strip in the disk is short -/
lemma core_short' {f : ℂ → ℂ} {m : ℝ} (hm : 0 < m) (hf : DifferentiableOn ℂ f (S m)) (hfm : MapsTo f (S m) (ball 0 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖φ (f ((m / 2 : ℝ) * I)) (f ((m / 2 : ℝ) * I + t))‖ ≤ (Real.exp (π / m) - 1) / (Real.exp (π / m) + 1) := by
  have hz := mid_mem hm
  have hz' : ((m / 2 : ℝ) : ℂ) * I + t ∈ S m := by
    refine ⟨?_, ?_⟩ <;> simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im] <;> linarith
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have h1 := φ_le (f := fun u => f (ds m u)) (hf.comp (ds_diff m) fun u hu => ds_mem hm hu) (fun z hz => mem_ball_zero_iff.1 (hfm (ds_mem hm (mem_ball_zero_iff.2 hz))))
    (mem_ball_zero_iff.1 (cs_mem hm hz')) (mem_ball_zero_iff.1 (cs_mem hm hz))
  beta_reduce at h1
  rw [ds_cs hm hz', ds_cs hm hz] at h1
  have hI : exp (π * (((m / 2 : ℝ) : ℂ) * I) / m) = I := by
    rw [show (π * (((m / 2 : ℝ) : ℂ) * I) / m : ℂ) = π / 2 * I by push_cast; field_simp, exp_pi_div_two_mul_I]
  have e0 : cs m (((m / 2 : ℝ) : ℂ) * I) = 0 := by rw [cs, hI]; simp
  set x := Real.exp (π * t / m) with hx
  have hx1 : 1 ≤ x := Real.one_le_exp (div_nonneg (mul_nonneg Real.pi_pos.le ht.1) hm.le)
  have hx2 : x ≤ Real.exp (π / m) := Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos, ht.2]) hm.le)
  have hIt : exp (π * (((m / 2 : ℝ) : ℂ) * I + t) / m) = x * I := by
    rw [show (π * (((m / 2 : ℝ) : ℂ) * I + t) / m : ℂ) = π * (((m / 2 : ℝ) : ℂ) * I) / m + ((π * t / m : ℝ) : ℂ) by push_cast; ring, exp_add, hI, ← ofReal_exp, mul_comm]
  have e1 : ‖cs m (((m / 2 : ℝ) : ℂ) * I + t)‖ = (x - 1) / (x + 1) := by
    rw [cs, hIt, show I * (x * I - I) / (x * I + I) = I * (((x - 1) / (x + 1) : ℝ) : ℂ) by
      have : (x : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : x + 1 ≠ 0)
      have h3 : (x * I + I : ℂ) ≠ 0 := by rw [show (x * I + I : ℂ) = (x + 1) * I by ring]; exact mul_ne_zero this I_ne_zero
      push_cast; field_simp, norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith))]
  rw [e0, show ∀ w, φ 0 w = w by intro w; simp [φ], e1] at h1
  refine h1.trans ?_
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith [Real.exp_pos (π / m)]

/-- the core curve of a strip in the disk is short -/
lemma core_short {f : ℂ → ℂ} {m : ℝ} (hm : 0 < m) (hf : DifferentiableOn ℂ f (S m)) (hfm : MapsTo f (S m) (ball 0 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖φ (f ((m / 2 : ℝ) * I)) (f ((m / 2 : ℝ) * I + t))‖ < Real.exp (π / m) / (Real.exp (π / m) + 1) :=
  (core_short' hm hf hfm ht).trans_lt (div_lt_div_of_pos_right (sub_one_lt _) (by positivity))


/-- Actual continuous lifts through the entire canonical annular cover,
with the marked base value and not assuming holomorphic lifting data for E. -/
theorem ring_chart_cont_lift {U K:Set ℂ} (hU:IsOpen U) (hK:IsCompact K) (A:RingCoordinates U K)
    {a:ℝ} {E:ℂ→ℂ} (hE:ContinuousOn E (S a)) (hEm:MapsTo E (S a) (U\K))
    {w z:ℂ} (hw:w∈S a) (hz:z∈S A.h) (he:A.P z=E w):
    ∃ G,ContinuousOn G (S a)∧MapsTo G (S a) (S A.h)∧(∀x∈S a,A.P (G x)=E x)∧G w=z := by
  classical
  let B:=A.chart.af
  have D:DCov (S A.h) A.P (U\K):=⟨B.diff,B.maps,B.deriv_ne,
    fun f fd fm x hx y hy hye=>B.lift _ isOpen_ball (convex_ball _ _) f fd fm x hx y hy hye⟩
  letI:ContractibleSpace (S a):=(convex_S a).contractibleSpace ⟨w,hw⟩
  letI:LocallyPathConnectedSpace (S a):=(convex_S a).locallyPathConnectedSpace
  let E':C(S a,↥(U\K)):=⟨fun x=>⟨E x,hEm x.2⟩,(continuousOn_iff_continuous_domRestrict.mp hE).subtype_mk _⟩
  obtain ⟨L,⟨hL0,hL⟩,_⟩:=(D.isCov (isOpen_S A.h) (hU.sdiff hK.isClosed)).existsUnique_continuousMap_lifts E' ⟨w,hw⟩ ⟨z,hz⟩ (Subtype.ext he)
  let G:ℂ→ℂ:=fun x=>if hx:x∈S a then (L ⟨x,hx⟩:ℂ) else 0
  have hG (x:ℂ)(hx:x∈S a):G x=(L ⟨x,hx⟩:ℂ):=dif_pos hx
  refine ⟨G,?_,?_,?_,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict];exact (continuous_subtype_val.comp L.continuous).congr (fun x=>(hG _ x.2).symm)
  · intro x hx;rw [hG x hx];exact (L ⟨x,hx⟩).2
  · intro x hx;rw [hG x hx];exact congrArg Subtype.val (congrFun hL ⟨x,hx⟩)
  · rw [hG w hw,hL0]

/-- The true ring surrounding the image disk has at least one third of
its source round annulus modulus. Global fibers remove the former small
collar dependence in the integer degree proof. -/
theorem actual_ring_big {H : ℂ ≃ₜ ℂ} {π₁ π₂ h k : ℂ → ℂ} (L : HL H π₁ π₂ h k)
    {C:ℝ}(hC:0≤C)(hWQ:WQ H C)(hQ:An 3 H)(h0:h 0=0) {ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1)
    (R:RingCoordinates (ball (0:ℂ) 1) (h '' closedBall 0 ρ)):
    Real.log (1 / ρ) / (2 * π) ≤ 3 * R.h ∧
      ∃ (F : ℂ → ℂ) (n : ℤ), n ≠ 0 ∧ ContinuousOn F (S R.h) ∧
        (∀ z ∈ S R.h, ex (F z) = R.P z) ∧ ∀ z ∈ S R.h, F (z + 1) = F z + n := by
  let A:=R.chart.af
  obtain ⟨G₀,N,g1,g2,hN,g3⟩:=degree L h0 hρ hρ1
  let a:=Real.log (1 / ρ) / (2 * π)
  have ha0:=apos L hρ hρ1
  have mpos:=A.h_pos
  have hreq:=ring_eq L hρ hρ1
  have hcont:=gc L hρ hρ1
  have hball:=fun z hz=>exn_ball L hρ hρ1 (z:=z) hz
  have hRing:(ball (0:ℂ) 1 \ (h '' closedBall 0 ρ))=(h '' closedBall 0 ρ ∪ {v:ℂ | 1≤‖v‖})ᶜ := by
    ext z;simp [mem_ball_zero_iff];tauto
  have hgY : MapsTo (fun z=>h (ex (-z))) (S a) (ball (0:ℂ) 1 \ (h '' closedBall 0 ρ)) := fun z hz=>by
    rw [hRing,hreq];exact ⟨z,hz,rfl⟩
  have h0K:(0:ℂ)∈h '' closedBall 0 ρ:=⟨0,mem_closedBall_self hρ.le,h0⟩
  have hPne:∀z∈S R.h,R.P z≠0:=fun z hz he=>(A.maps hz).2 (by rw [he];exact h0K)
  have wz:=mid_mem mpos
  obtain ⟨F,f1,f2,_⟩:=ex_lift (convex_S R.h) A.diff.continuousOn hPne wz (ex_lo (hPne _ wz))
  obtain ⟨n,hn⟩:=int_diff (convex_S R.h).isPreconnected (f:=fun z=>F (z+1)) (g:=F)
    (f1.comp (by fun_prop) fun z hz=>add_one_mem hz) f1 (fun z hz=>by rw [f2 _ (add_one_mem hz),f2 z hz,A.period z hz]) ⟨_,wz⟩
  have hw:=mid_mem ha0
  obtain ⟨z,hz,hze⟩:=A.surj _ (hgY hw)
  obtain ⟨G,G1,G2,G3,G4⟩:=ring_chart_cont_lift isOpen_ball (img_compact L hρ hρ1) R hcont hgY hw hz hze
  have exn1 : ∀ z, ex (-(z + 1)) = ex (-z) := fun z => by rw [← ex_add_one (-(z + 1))];congr 1;ring
  obtain ⟨j,hj⟩:=R.fibers _ (G2 hw) _ (G2 (add_one_mem hw)) (by rw [G3 _ hw,G3 _ (add_one_mem hw),exn1])
  have hGj:∀z∈S a,G (z+1)=G z+j:=by
    refine A.uniq (convex_S a).isPreconnected (f:=fun z=>G (z+1)) (g:=fun z=>G z+j)
      (G1.comp (by fun_prop) fun z hz=>add_one_mem hz) (G1.add continuousOn_const)
      (fun z hz=>G2 (add_one_mem hz)) (fun z hz=>?_) hw hj
    beta_reduce
    rw [G3 _ (add_one_mem hz),exn1,←G3 _ hz,A.per (G2 hz) j]
  have hjn:j*n=N:=by
    obtain ⟨M,hM⟩:=int_diff (convex_S a).isPreconnected (f:=fun z=>F (G z)) (g:=G₀)
      (f1.comp G1 G2) g1 (fun z hz=>by rw [f2 _ (G2 hz),G3 z hz,g2 z hz]) ⟨_,hw⟩
    have e1:=hM _ hw;have e2:=hM _ (add_one_mem hw)
    beta_reduce at e1 e2
    rw [hGj _ hw,per_int (f:=F) (c:=n) hn (G2 hw),g3 _ hw] at e2
    have h3:((j*n:ℤ):ℂ)=(N:ℂ):=by push_cast;linear_combination e2-e1
    exact_mod_cast h3
  have hj1:j=1∨j= -1:=by
    rcases hN with hN|hN
    · exact int_unit (hjn.trans hN)
    · exact int_unit (n:= -n) (by rw [mul_neg,hjn,hN];rfl)
  have hj0:j≠0:=by rcases hj1 with rfl|rfl <;>norm_num
  have hn0:n≠0:=by rintro rfl;rw [mul_zero] at hjn;rcases hN with hN|hN <;>omega
  refine ⟨?_,F,n,hn0,f1,f2,hn⟩
  have Gi:InjOn G (S a):=fun z hz z' hz' h1=>by
    have h2:=congrArg R.P h1
    rw [G3 z hz,G3 z' hz'] at h2
    obtain ⟨n,hn⟩:=ex_eq.1 (L.inj (hball z hz) (hball z' hz') h2)
    have h3:z'=z+(-n:ℤ):=by push_cast;linear_combination -hn
    rw [h3,per_int (f:=G) (c:=j) hGj hz] at h1
    have h4:(((-n)*j:ℤ):ℂ)=((0:ℤ):ℂ):=by push_cast at h1 ⊢;linear_combination -h1
    have h5:(-n)*j=0:=by exact_mod_cast h4
    have h6:-n=0:=(mul_eq_zero.1 h5).resolve_right hj0
    rw [h3,h6];simp
  have hexd:Differentiable ℂ fun z:ℂ=>ex (-z):=ex_diff.comp differentiable_neg
  have hexd':∀z,deriv (fun z:ℂ=>ex (-z)) z≠0:=fun z=>by
    have :=(ex_strict (-z)).hasDerivAt.comp z (hasDerivAt_neg z)
    have e:deriv (fun z:ℂ=>ex (-z)) z=_:=this.deriv
    rw [e];exact mul_ne_zero (ex_d _) (by norm_num)
  have hPb:MapsTo R.P (S R.h) (ball 0 1):=fun z hz=>(A.maps hz).1
  exact ringS (by norm_num) hC hWQ hQ ha0 mpos (q:=fun z=>π₁ (ex (-z))) (q':=fun z=>π₂ (R.P z)) (G:=G)
    (L.d.comp hexd.differentiableOn hball) (comp_d (isOpen_S a) isOpen_ball L.d L.ne hexd.differentiableOn (fun z _=>hexd' z) hball) (fun z _=>by rw [exn1])
    (L.d'.comp A.diff hPb) (comp_d (isOpen_S R.h) isOpen_ball L.d' L.ne' A.diff A.deriv_ne hPb) (fun z hz=>by rw [A.period z hz])
    G1 Gi G2 (fun z hz=>by rw [G3 z hz,L.eq _ (hball z hz)]) hj1 hGj

end GeneralMultibrot.ActualMotionCircularStrip

/- Adapted from Kaarel Kurik, MLC/MotionFacts.lean §3, Apache-2.0, pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296. License: ported/LICENSE-Kurik-Apache-2.0. Actual sharp radial modulus for true punctured-plane disk lifts. -/
module
public import GeneralMultibrot.ActualMotionCircularStrip
public import GeneralMultibrot.UnboundedMovingActualStep
@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal ComplexConjugate
namespace GeneralMultibrot.ActualMotionCircularStrip
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S S_mono)
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
open GeneralMultibrot.ActualMotionBersDifferential (An WQ ring_lift motion_wq motion_an_three)
open GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedDiskMetric.Pick
open GeneralMultibrot.Slod
open GeneralMultibrot.UnboundedMotionLiftCompare (Based)
open GeneralMultibrot.UnboundedMovingActualStep (ActualMotionModulus)
set_option maxHeartbeats 3500000
lemma int_unit {m n : ℤ} (h : m * n = 1) : m = 1 ∨ m = -1 := Int.isUnit_iff.1 (IsUnit.of_mul_eq_one n h)

lemma exn (z : ℂ) : ‖ex (-z)‖ = Real.exp (-(2 * π * z.im)) := by rw [ex_norm]; congr 1; simp

lemma exn_mem {ρ : ℝ} (h0 : 0 < ρ) {z : ℂ} : (ρ < ‖ex (-z)‖ ∧ ‖ex (-z)‖ < 1) ↔ z ∈ S (Real.log (1 / ρ) / (2 * π)) := by
  have hp : 0 < 2 * π := by positivity
  change _ ↔ 0 < z.im ∧ z.im < _
  rw [exn, Real.exp_lt_one_iff, ← Real.log_lt_iff_lt_exp h0, lt_div_iff₀ hp, one_div, Real.log_inv]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨pos_of_mul_pos_right (by linarith) hp.le, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by have := mul_pos hp h1; linarith⟩

/-- the comparison of the rings `{ρ < |u| < 1}` and `{t < |v| < 1}` -/
theorem mod_out {H : ℂ ≃ₜ ℂ} {π₁ π₂ h k : ℂ → ℂ} (L : HL H π₁ π₂ h k) {C:ℝ} (hC:0≤C) (hWQ:WQ H C) (hQ : An 3 H) (h0 : h 0 = 0) {ρ t : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (ht : 0 < t) (ht1 : t < 1)
    (hle : ∀ u : ℂ, ‖u‖ = ρ → t ≤ ‖h u‖) : Real.log (1 / ρ) ≤ 3 * Real.log (1 / t) := by
  have hp : 0 < 2 * π := by positivity
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hk0 : k 0 = 0 := by have := L.kh 0 h00; rwa [h0] at this
  have hlog : ∀ r : ℝ, 0 < r → r < 1 → 0 < Real.log (1 / r) / (2 * π) := fun r h1 h2 => div_pos (Real.log_pos (by rw [lt_div_iff₀ h1]; linarith)) hp
  set a := Real.log (1 / ρ) / (2 * π) with ha
  set b := Real.log (1 / t) / (2 * π) with hb
  -- the ring goes into the ring
  have hin : ∀ u : ℂ, ρ < ‖u‖ → ‖u‖ < 1 → t < ‖h u‖ ∧ ‖h u‖ < 1 := fun u h1 h2 => by
    have hu : u ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 h2
    have hv := mem_ball_zero_iff.1 (L.hm hu)
    refine ⟨?_, hv⟩
    by_contra! hc
    have hsm : ∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ) * h u ∈ ball (0 : ℂ) 1 := fun s hs => by
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hs.1]; nlinarith [norm_nonneg (h u), hs.2]
    have hc1 : ContinuousOn (fun s : ℝ => ‖k (s * h u)‖) (Icc 0 1) := (L.kc.comp (by fun_prop) hsm).norm
    obtain ⟨s, hs, hsρ⟩ := intermediate_value_Icc zero_le_one hc1 (show ρ ∈ Icc _ _ from ⟨by simp only [ofReal_zero, zero_mul, hk0, norm_zero]; exact hρ.le, by simp only [ofReal_one, one_mul]; rw [L.kh u hu]; exact h1.le⟩)
    have h3 := hle _ hsρ
    rw [L.hk _ (hsm s hs), norm_mul, norm_real, Real.norm_of_nonneg hs.1] at h3
    have h4 : s ≠ 1 := by rintro rfl; simp only [ofReal_one, one_mul] at hsρ; rw [L.kh u hu] at hsρ; linarith
    have h5 : s < 1 := lt_of_le_of_ne hs.2 h4
    nlinarith [mul_le_mul_of_nonneg_left hc hs.1, mul_lt_mul_of_pos_right h5 ht]
  have hin' : ∀ z ∈ S a, ex (-z) ∈ ball (0 : ℂ) 1 ∧ h (ex (-z)) ≠ 0 ∧ t < ‖h (ex (-z))‖ ∧ ‖h (ex (-z))‖ < 1 := fun z hz => by
    obtain ⟨h1, h2⟩ := (exn_mem hρ).2 hz
    have h3 := hin _ h1 h2
    exact ⟨mem_ball_zero_iff.2 h2, norm_pos_iff.1 (ht.trans h3.1), h3⟩
  have hexc : Continuous fun z : ℂ => ex (-z) := ex_diff.continuous.comp continuous_neg
  -- the lift
  have hz₀ := mid_mem (hlog ρ hρ hρ1)
  have hhc : ContinuousOn (fun z => h (ex (-z))) (S a) := L.hc.comp hexc.continuousOn fun z hz => (hin' z hz).1
  obtain ⟨G₀, g1, g2, -⟩ := ex_lift (convex_S a) hhc (fun z hz => (hin' z hz).2.1) hz₀ (ex_lo (hin' _ hz₀).2.1)
  set G : ℂ → ℂ := fun z => -G₀ z with hG
  have G1 : ContinuousOn G (S a) := g1.neg
  have G2 : ∀ z ∈ S a, ex (-G z) = h (ex (-z)) := fun z hz => by simp only [hG, neg_neg]; exact g2 z hz
  have G3 : MapsTo G (S a) (S b) := fun z hz => (exn_mem ht).1 (by rw [G2 z hz]; exact (hin' z hz).2.2)
  have exn1 : ∀ z, ex (-(z + 1)) = ex (-z) := fun z => by rw [← ex_add_one (-(z + 1))]; congr 1; ring
  -- a general remark on lifts
  have per : ∀ (c : ℝ), 0 < c → ∀ F : ℂ → ℂ, ContinuousOn F (S c) → (∀ z ∈ S c, ex (-F (z + 1)) = ex (-F z)) → ∃ N : ℤ, ∀ z ∈ S c, F (z + 1) = F z + N := fun c hc F hF h1 => by
    obtain ⟨N, hN⟩ := int_diff (convex_S c).isPreconnected (f := fun z => -F (z + 1)) (g := fun z => -F z) (hF.comp (by fun_prop) fun z hz => add_one_mem hz).neg hF.neg h1 ⟨_, mid_mem hc⟩
    exact ⟨-N, fun z hz => by have := hN z hz; beta_reduce at this; push_cast; linear_combination -this⟩
  obtain ⟨N, hN⟩ := per a (hlog ρ hρ hρ1) G G1 fun z hz => by rw [G2 _ (add_one_mem hz), G2 z hz, exn1]
  -- the inverse near the outer circle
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
  obtain ⟨N', hN'⟩ := per c (hlog r hr0 hr1) B B1 fun z hz => by rw [B2 _ (add_one_mem hz), B2 z hz, exn1]
  have hGn : ∀ z ∈ S a, ∀ n : ℤ, G (z + n) = G z + n * N := fun z hz n => per_int (f := G) (c := N) hN hz n
  have hNN : N * N' = 1 := by
    obtain ⟨M, hM⟩ := int_diff (convex_S c).isPreconnected (f := fun z => -G (B z)) (g := fun z => -z) (G1.comp B1 B3).neg continuousOn_neg (fun z hz => by
      rw [G2 _ (B3 hz), B2 z hz, L.hk _ (hkin z hz).1]) ⟨_, hz₁⟩
    have h1 := hM _ hz₁
    have h2 := hM _ (add_one_mem hz₁)
    beta_reduce at h1 h2
    rw [hN' _ hz₁, hGn _ (B3 hz₁)] at h2
    have h3 : ((N * N' : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by push_cast; linear_combination h1 - h2
    exact_mod_cast h3
  have hN0 : N ≠ 0 := by rintro rfl; simp at hNN
  have Gi : InjOn G (S a) := fun z hz z' hz' h1 => by
    have h2 := congrArg (fun w => ex (-w)) h1
    beta_reduce at h2
    rw [G2 z hz, G2 z' hz'] at h2
    obtain ⟨n, hn⟩ := ex_eq.1 (L.inj (hin' z hz).1 (hin' z' hz').1 h2)
    have h3 : z' = z + (-n : ℤ) := by push_cast; linear_combination -hn
    rw [h3, hGn z hz] at h1
    have h4 : (((-n) * N : ℤ) : ℂ) = ((0 : ℤ) : ℂ) := by push_cast at h1 ⊢; linear_combination -h1
    have h5 : (-n) * N = 0 := by exact_mod_cast h4
    have h6 : -n = 0 := (mul_eq_zero.1 h5).resolve_right hN0
    rw [h3, h6]; simp
  have hexd : Differentiable ℂ fun z : ℂ => ex (-z) := ex_diff.comp differentiable_neg
  have hexd' : ∀ z, deriv (fun z : ℂ => ex (-z)) z ≠ 0 := fun z => by
    have := (ex_strict (-z)).hasDerivAt.comp z (hasDerivAt_neg z)
    have h2 : deriv (fun z : ℂ => ex (-z)) z = _ := this.deriv
    rw [h2]; exact mul_ne_zero (ex_d _) (by norm_num)
  have mb : ∀ z ∈ S b, ex (-z) ∈ ball (0 : ℂ) 1 := fun z hz => mem_ball_zero_iff.2 ((exn_mem ht).2 hz).2
  have ma : ∀ z ∈ S a, ex (-z) ∈ ball (0 : ℂ) 1 := fun z hz => (hin' z hz).1
  have key := ringS (by norm_num) hC hWQ hQ (hlog ρ hρ hρ1) (hlog t ht ht1) (q := fun z => π₁ (ex (-z))) (q' := fun z => π₂ (ex (-z))) (G := G)
    (L.d.comp hexd.differentiableOn ma) (comp_d (isOpen_S a) isOpen_ball L.d L.ne hexd.differentiableOn (fun z _ => hexd' z) ma) (fun z _ => by rw [exn1])
    (L.d'.comp hexd.differentiableOn mb) (comp_d (isOpen_S b) isOpen_ball L.d' L.ne' hexd.differentiableOn (fun z _ => hexd' z) mb) (fun z _ => by rw [exn1])
    G1 Gi G3 (fun z hz => by rw [G2 z hz, L.eq _ (ma z hz)]) (int_unit hNN) hN
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hp] at key
  exact key


/-- Rebase a genuine holomorphic motion so that its time s becomes the inverse time-s map. -/
theorem actual_inverse_time_motion (M:Motion) {s:ℂ} (hs:‖s‖<1):
    ∃ N:Motion,N.H s=(M.H s).symm := by
  let ψ:ℂ→ℂ := fun t => -(φ s t)
  have hψ : DifferentiableOn ℂ ψ (ball 0 1) := (φ_diff hs).neg
  have hψm : MapsTo ψ (ball 0 1) (ball 0 1) := fun t ht=>mem_ball_zero_iff.2 (by simpa [ψ] using φ_lt hs (mem_ball_zero_iff.1 ht))
  have hψ0:ψ 0=s:=by simp [ψ,φ]
  have hψs:ψ s=0:=by simp [ψ,φ]
  have hfst:MapsTo (Prod.fst : ℂ × ℂ → ℂ) (ball (0:ℂ) 1 ×ˢ (univ:Set ℂ)) (ball 0 1):=fun p hp=>hp.1
  have hcψ:ContinuousOn (fun p : ℂ × ℂ => ψ p.1) (ball (0:ℂ) 1 ×ˢ (univ:Set ℂ)) := hψ.continuousOn.comp continuous_fst.continuousOn hfst
  let H:ℂ→ℂ≃ₜℂ := fun t=>(M.H s).symm.trans (M.H (ψ t))
  refine ⟨⟨H,?_,?_,?_,?_⟩,?_⟩
  · intro z; simp [H,hψ0]
  · intro z; exact (M.hol ((M.H s).symm z)).comp hψ hψm
  · change ContinuousOn (fun p : ℂ × ℂ =>M.H (ψ p.1) ((M.H s).symm p.2)) (ball 0 1 ×ˢ univ)
    exact M.cont.comp (hcψ.prodMk ((M.H s).symm.continuous.comp continuous_snd).continuousOn) (fun p hp=>⟨hψm hp.1,trivial⟩)
  · change ContinuousOn (fun p : ℂ × ℂ =>M.H s ((M.H (ψ p.1)).symm p.2)) (ball 0 1 ×ˢ univ)
    exact (M.H s).continuous.comp_continuousOn (M.cont_symm.comp (hcψ.prodMk continuous_snd.continuousOn) (fun p hp=>⟨hψm hp.1,trivial⟩))
  · ext z; change M.H (ψ s) ((M.H s).symm z) = (M.H s).symm z
    rw [hψs,M.start]

/-- Genuine complete two-sided disk lift of the actual time-s map. -/
theorem actual_lifted_HL (M:Motion) (W:Finset ℂ) (s α α':ℂ) {P Q h:ℂ→ℂ}
    (B:Based (W:Set ℂ)ᶜ α P) (B':Based (M.H s '' (W:Set ℂ))ᶜ α' Q)
    (L:GeneralMultibrot.UnboundedMotionLiftCompare.Lift P Q (M.H s) h):
    ∃ k,HL (M.H s) P Q h k∧h 0=0 := by
  have hα : M.H s α = α' := by
    have e:=L.eq 0 (mem_ball_self one_pos)
    rw [L.zero,B.zero,B'.zero] at e
    exact e.symm
  obtain ⟨k,K,e1,e2⟩:=L.inverse B B' W.finite_toSet.isClosed.isOpen_compl
      (fun z=>by rw [mem_compl_iff,mem_compl_iff,(M.H s).injective.mem_set_image]) hα
  exact ⟨k,⟨B.diff,B'.diff,fun u hu=>B.univ.deriv_ne u hu,fun u hu=>B'.univ.deriv_ne u hu,L.cont,L.maps,K.cont,K.maps,e1,e2,L.eq⟩,L.zero⟩

/-- The precise required radial modulus estimate for every genuine marked moving cover. -/
theorem actual_motion_modulus : ActualMotionModulus := by
  intro M W s α α' P Q h hs B B' H ρ t hρ hρ1 ht ht1
  obtain ⟨k,L,h0⟩ := actual_lifted_HL M W s α α' B B' H
  obtain ⟨N,hN⟩ := actual_inverse_time_motion M (hs.trans_lt (by norm_num))
  obtain ⟨C,hC,hWQ⟩ := motion_wq M hs
  obtain ⟨C',hC',hWQ'⟩ := motion_wq N hs
  have hQ := motion_an_three M hs
  have hQ' := motion_an_three N hs
  rw [hN] at hWQ' hQ'
  refine ⟨mod_out L hC hWQ hQ h0 hρ hρ1 ht ht1, fun hle => ?_⟩
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hk0 : k 0 = 0 := by have := L.kh 0 h00; rwa [h0] at this
  refine mod_out L.symm hC' hWQ' hQ' hk0 ht ht1 hρ hρ1 fun v hv => ?_
  by_contra! hc
  have hvb : v ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by linarith)
  -- the segment from `v` outwards leaves `h (ball ρ)` at a point of modulus more than `t`
  obtain ⟨r, hr1, hr2, hr⟩ : ∃ r : ℝ, t < r ∧ r < 1 ∧ ρ ≤ ‖k ((r / t : ℝ) * v)‖ := by
    obtain ⟨r₀, h1, h2, h3⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 ∧ ∀ u : ℂ, ‖u‖ ≤ ρ → ‖h u‖ ≤ r₀ := by
      have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ1
      obtain ⟨u₀, hu₀, hmax⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_isMaxOn ⟨0, mem_closedBall_self hρ.le⟩ (L.hc.mono hsub).norm
      exact ⟨max ‖h u₀‖ (1 / 2), lt_max_of_lt_right (by norm_num), max_lt (mem_ball_zero_iff.1 (L.hm (hsub hu₀))) (by norm_num), fun u hu => le_max_of_le_left (hmax (mem_closedBall_zero_iff.2 hu))⟩
    have hm : max t r₀ < 1 := max_lt ht1 h2
    refine ⟨(max t r₀ + 1) / 2, by linarith [le_max_left t r₀], by linarith, ?_⟩
    set r := (max t r₀ + 1) / 2 with hr
    have hr0 : 0 < r := by linarith [le_max_left t r₀]
    have hn : ‖((r / t : ℝ) : ℂ) * v‖ = r := by rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity), hv]; field_simp
    by_contra! h4
    have h5 := h3 _ h4.le
    rw [L.hk _ (mem_ball_zero_iff.2 (by rw [hn, hr]; linarith)), hn] at h5
    linarith [le_max_right t r₀]
  have hsm : ∀ s ∈ Icc 1 (r / t), (s : ℂ) * v ∈ ball (0 : ℂ) 1 := fun s hs => by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg (by linarith [hs.1]), hv]
    have := hs.2
    rw [le_div_iff₀ ht] at this; linarith
  have h1rt : 1 ≤ r / t := by rw [le_div_iff₀ ht]; linarith
  obtain ⟨s, hs, hsρ⟩ := intermediate_value_Icc h1rt (f := fun s : ℝ => ‖k (s * v)‖) (L.kc.comp (by fun_prop) hsm).norm
    (show ρ ∈ Icc _ _ from ⟨by simp only [ofReal_one, one_mul]; exact hc.le, hr⟩)
  have h3 := hle _ hsρ
  rw [L.hk _ (hsm s hs), norm_mul, norm_real, Real.norm_of_nonneg (by linarith [hs.1]), hv] at h3
  have h4 : s ≠ 1 := by rintro rfl; simp only [ofReal_one, one_mul] at hsρ; linarith
  have h5 : 1 < s := lt_of_le_of_ne hs.1 h4.symm
  nlinarith



end GeneralMultibrot.ActualMotionCircularStrip

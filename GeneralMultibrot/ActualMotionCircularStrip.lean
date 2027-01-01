/- Adapted from Kaarel Kurik, MLC/CoverFacts.lean §14, Funnel.lean periodicity, MotionFacts.lean §§1–2, Apache-2.0, pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296. License: ported/LICENSE-Kurik-Apache-2.0. Actual logarithmic lifts and direct immersed strip modulus from the sharp analytic motion bound. -/
module
public import GeneralMultibrot.ActualMotionRingLift
public import GeneralMultibrot.UnboundedMotionLiftCompare
public import GeneralMultibrot.CanonicalStripAutomorphism
public import GeneralMultibrot.CanonicalStripFinite
@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function MeasureTheory TauCeti
open scoped Real ENNReal ComplexConjugate
namespace GeneralMultibrot.ActualMotionCircularStrip
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S S_mono)
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
open GeneralMultibrot.ActualMotionBersDifferential (An WQ ring_lift motion_wq motion_an_three vstrip isOpen_vstrip)
open GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedDiskMetric.Pick
open GeneralMultibrot.Slod
open GeneralMultibrot.CanonicalDeckStrip (const_of_exp_eq_one)
set_option maxHeartbeats 3500000
/-- the exponential covering `z ↦ e^{-2πiz}` -/
noncomputable def ex (z : ℂ) : ℂ := exp (-(2 * π * I) * z)

/-- a logarithm for `ex` -/
noncomputable def lo (v : ℂ) : ℂ := I * log v / (2 * π)

/-- the round annulus of modulus `H` -/
def Ra (H : ℝ) : Set ℂ := {v | 1 < ‖v‖ ∧ ‖v‖ < Real.exp (2 * π * H)}

lemma tpi : (2 * π * I : ℂ) ≠ 0 := by
  have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp [this]

lemma ex_ne (z : ℂ) : ex z ≠ 0 := exp_ne_zero _

lemma ex_norm (z : ℂ) : ‖ex z‖ = Real.exp (2 * π * z.im) := by rw [ex, norm_exp]; congr 1; simp

lemma ex_eq {z w : ℂ} : ex z = ex w ↔ ∃ n : ℤ, w = z + n := by
  unfold ex
  rw [exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, mul_left_cancel₀ tpi (by linear_combination hn)⟩
  · rintro ⟨n, rfl⟩; exact ⟨n, by ring⟩

lemma ex_add (z : ℂ) (n : ℤ) : ex (z + n) = ex z := (ex_eq.2 ⟨n, rfl⟩).symm

lemma ex_add_one (z : ℂ) : ex (z + 1) = ex z := by have := ex_add z 1; rwa [Int.cast_one] at this

lemma ex_lo {v : ℂ} (hv : v ≠ 0) : ex (lo v) = v := by
  have hpc : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have : -(2 * π * I) * (I * log v / (2 * π)) = log v := by field_simp; linear_combination (-log v) * I_sq
  rw [ex, lo, this, exp_log hv]

lemma ex_mem {H : ℝ} {z : ℂ} : ex z ∈ Ra H ↔ z ∈ S H := by
  have h2 : (0 : ℝ) < 2 * π := by positivity
  change 1 < ‖ex z‖ ∧ ‖ex z‖ < _ ↔ 0 < z.im ∧ z.im < H
  rw [ex_norm, Real.one_lt_exp_iff, Real.exp_lt_exp, mul_lt_mul_iff_right₀ h2]
  exact and_congr_left' (mul_pos_iff_of_pos_left h2)

lemma ex_strict (z : ℂ) : HasStrictDerivAt ex (ex z * -(2 * π * I)) z := by
  have := (hasStrictDerivAt_exp (-(2 * π * I) * z)).comp z ((hasStrictDerivAt_id z).const_mul (-(2 * π * I)))
  rw [mul_one] at this; exact this

lemma ex_diff : Differentiable ℂ ex := fun z => (ex_strict z).hasDerivAt.differentiableAt

lemma ex_d (z : ℂ) : ex z * -(2 * π * I) ≠ 0 := mul_ne_zero (ex_ne z) (neg_ne_zero.2 tpi)

lemma Ra_ne {H : ℝ} {v : ℂ} (hv : v ∈ Ra H) : v ≠ 0 := norm_pos_iff.1 (one_pos.trans hv.1)

lemma Ra_open (H : ℝ) : IsOpen (Ra H) := by
  have h1 : IsOpen {v : ℂ | 1 < ‖v‖} := isOpen_lt continuous_const continuous_norm
  exact h1.inter (isOpen_lt continuous_norm continuous_const)

lemma lo_mem {H : ℝ} {v : ℂ} (hv : v ∈ Ra H) : lo v ∈ S H := ex_mem.1 (by rwa [ex_lo (Ra_ne hv)])

lemma Ra_eq (H : ℝ) : Ra H = ex '' S H := by
  ext v; exact ⟨fun h => ⟨_, lo_mem h, ex_lo (Ra_ne h)⟩, by rintro ⟨z, hz, rfl⟩; exact ex_mem.2 hz⟩

/-- lifts to the logarithm on convex sets -/
lemma ex_lift {C : Set ℂ} (hC : Convex ℝ C) {g : ℂ → ℂ} (hg : ContinuousOn g C) (h0 : ∀ y ∈ C, g y ≠ 0) {y₀ a : ℂ} (hy : y₀ ∈ C) (ha : ex a = g y₀) :
    ∃ G : ℂ → ℂ, ContinuousOn G C ∧ (∀ y ∈ C, ex (G y) = g y) ∧ G y₀ = a := by
  classical
  have : ContractibleSpace C := hC.contractibleSpace ⟨_, hy⟩
  have : LocallyPathConnectedSpace C := hC.locallyPathConnectedSpace
  obtain ⟨L, ⟨h1, h2⟩, -⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts (⟨fun y : C => g y, continuousOn_iff_continuous_domRestrict.1 hg⟩ : C(C, ℂ))
    (a₀ := ⟨y₀, hy⟩) (e₀ := -(2 * π * I) * a) ha (fun y => h0 y y.2)
  have h2 : ∀ y : C, exp (L y) = g y := fun y => congrFun h2 y
  have hn := neg_ne_zero.2 tpi
  refine ⟨fun y => if h : y ∈ C then L ⟨y, h⟩ / -(2 * π * I) else 0, ?_, fun y hy => ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (C.domRestrict fun y => if h : y ∈ C then L ⟨y, h⟩ / -(2 * π * I) else 0) = fun y => L y / -(2 * π * I) := by ext y; simp [Set.domRestrict]
    rw [this]; exact L.continuous.div_const _
  · simp only [hy, dite_true]; rw [ex, mul_div_cancel₀ _ hn, h2]
  · simp only [hy, dite_true]; rw [h1, mul_div_cancel_left₀ _ hn]

lemma int_diff {C : Set ℂ} (hC : IsPreconnected C) {f g : ℂ → ℂ} (hf : ContinuousOn f C) (hg : ContinuousOn g C) (h : ∀ z ∈ C, ex (f z) = ex (g z)) (hn : C.Nonempty) :
    ∃ N : ℤ, ∀ z ∈ C, f z = g z + N := by
  obtain ⟨z₀, hz₀⟩ := hn
  obtain ⟨N, hN⟩ := ex_eq.1 (h z₀ hz₀).symm
  refine ⟨N, fun z hz => ?_⟩
  have h1 := const_of_exp_eq_one (f := fun z => -(2 * π * I) * (f z - g z)) hC (continuousOn_const.mul (hf.sub hg)) (fun s hs => by
    have := h s hs
    unfold ex at this
    rw [mul_sub, exp_sub, this, div_self (exp_ne_zero _)]) hz hz₀
  have h2 := mul_left_cancel₀ (neg_ne_zero.2 tpi) h1
  linear_combination h2 + hN

lemma per_int {f : ℂ → ℂ} {h : ℝ} {c : ℂ} (hf : ∀ z ∈ S h, f (z + 1) = f z + c) {z : ℂ} (hz : z ∈ S h)
    (n : ℤ) : f (z + n) = f z + n * c := by
  have hmem : ∀ n : ℤ, z + n ∈ S h := fun n => by simpa [S] using hz
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have := hf _ (hmem n)
    push_cast at this ih ⊢
    rw [← add_assoc, this, ih]; ring
  | pred n ih =>
    have := hf _ (hmem (-n - 1))
    push_cast at this ih ⊢
    rw [show z + (-n - 1) + 1 = z + -n by ring, ih] at this
    linear_combination -this


lemma add_int_mem {h : ℝ} {z : ℂ} (hz : z ∈ S h) (n : ℤ) : z+n ∈ S h := by simpa [S] using hz
lemma add_one_mem {h : ℝ} {z : ℂ} (hz : z ∈ S h) : z+1 ∈ S h := by simpa [S] using hz
lemma convex_S' (h : ℝ) : Convex ℝ (S h) := convex_S h
lemma mid_mem {h : ℝ} (hh:0<h) : (h/2:ℝ)*I ∈ S h := by constructor <;> simp <;> linarith
structure HL (H : ℂ ≃ₜ ℂ) (p p' h k : ℂ → ℂ) : Prop where
  d : DifferentiableOn ℂ p (ball 0 1)
  d' : DifferentiableOn ℂ p' (ball 0 1)
  ne : ∀ u ∈ ball (0 : ℂ) 1, deriv p u ≠ 0
  ne' : ∀ u ∈ ball (0 : ℂ) 1, deriv p' u ≠ 0
  hc : ContinuousOn h (ball 0 1)
  hm : MapsTo h (ball 0 1) (ball 0 1)
  kc : ContinuousOn k (ball 0 1)
  km : MapsTo k (ball 0 1) (ball 0 1)
  kh : ∀ u ∈ ball (0 : ℂ) 1, k (h u) = u
  hk : ∀ u ∈ ball (0 : ℂ) 1, h (k u) = u
  eq : ∀ u ∈ ball (0 : ℂ) 1, p' (h u) = H (p u)

lemma phi_mem {a w : ℂ} (ha : ‖a‖ < 1) (hw : w ∈ ball (0 : ℂ) 1) : φ a w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (φ_lt ha (mem_ball_zero_iff.1 hw))

lemma phi_neg' {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : φ a (φ (-a) z) = z := by
  have := φ_neg (a := -a) (by rwa [norm_neg]) hz; rwa [neg_neg] at this

lemma phi_self0 (a : ℂ) : φ (-a) 0 = a := by simp [φ]

lemma phi_d {a w : ℂ} (ha : ‖a‖ < 1) (hw : w ∈ ball (0 : ℂ) 1) : deriv (φ a) w ≠ 0 :=
  GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn isOpen_ball (φ_diff ha) (fun u hu v hv h => by
    rw [← φ_neg ha (mem_ball_zero_iff.1 hu), h, φ_neg ha (mem_ball_zero_iff.1 hv)]) hw

lemma comp_d {g ψ : ℂ → ℂ} {A B : Set ℂ} (hA : IsOpen A) (hB : IsOpen B) (hg : DifferentiableOn ℂ g B) (hg' : ∀ w ∈ B, deriv g w ≠ 0) (hψ : DifferentiableOn ℂ ψ A)
    (hψ' : ∀ w ∈ A, deriv ψ w ≠ 0) (hm : MapsTo ψ A B) : ∀ w ∈ A, deriv (fun w => g (ψ w)) w ≠ 0 := fun w hw => by
  have h1 := (hg.differentiableAt (hB.mem_nhds (hm hw))).hasDerivAt.comp w (hψ.differentiableAt (hA.mem_nhds hw)).hasDerivAt
  have h2 : deriv (fun w => g (ψ w)) w = _ := h1.deriv
  rw [h2]; exact mul_ne_zero (hg' _ (hm hw)) (hψ' w hw)

namespace HL
variable {H : ℂ ≃ₜ ℂ} {p p' h k : ℂ → ℂ} (L : HL H p p' h k)
include L

lemma symm : HL H.symm p' p k h :=
  ⟨L.d', L.d, L.ne', L.ne, L.kc, L.km, L.hc, L.hm, L.hk, L.kh, fun v hv => by rw [← L.hk v hv, L.eq _ (L.km hv), L.hk v hv, H.symm_apply_apply]⟩

lemma inj : InjOn h (ball 0 1) := fun u hu v hv e => by rw [← L.kh u hu, e, L.kh v hv]

/-- change of the base points -/
lemma rebase {a : ℂ} (ha : ‖a‖ < 1) : HL H (fun w => p (φ (-a) w)) (fun w => p' (φ (-(h a)) w)) (fun w => φ (h a) (h (φ (-a) w))) (fun w => φ a (k (φ (-(h a)) w))) := by
  have ha' : ‖-a‖ < 1 := by rwa [norm_neg]
  have hb : ‖h a‖ < 1 := mem_ball_zero_iff.1 (L.hm (mem_ball_zero_iff.2 ha))
  have hb' : ‖-h a‖ < 1 := by rwa [norm_neg]
  have m1 : MapsTo (φ (-a)) (ball 0 1) (ball 0 1) := fun w hw => phi_mem ha' hw
  have m2 : MapsTo (φ (-h a)) (ball 0 1) (ball 0 1) := fun w hw => phi_mem hb' hw
  refine ⟨L.d.comp (φ_diff ha') m1, L.d'.comp (φ_diff hb') m2, comp_d isOpen_ball isOpen_ball L.d L.ne (φ_diff ha') (fun w hw => phi_d ha' hw) m1,
    comp_d isOpen_ball isOpen_ball L.d' L.ne' (φ_diff hb') (fun w hw => phi_d hb' hw) m2,
    (φ_diff hb).continuousOn.comp (L.hc.comp (φ_diff ha').continuousOn m1) (L.hm.comp m1), fun w hw => phi_mem hb (L.hm (m1 hw)),
    (φ_diff ha).continuousOn.comp (L.kc.comp (φ_diff hb').continuousOn m2) (L.km.comp m2), fun w hw => phi_mem ha (L.km (m2 hw)), fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · have := mem_ball_zero_iff.1 (L.hm (m1 hw))
    rw [φ_neg hb this, L.kh _ (m1 hw), phi_neg' ha (mem_ball_zero_iff.1 hw)]
  · have := mem_ball_zero_iff.1 (L.km (m2 hw))
    rw [φ_neg ha this, L.hk _ (m2 hw), phi_neg' hb (mem_ball_zero_iff.1 hw)]
  · have := mem_ball_zero_iff.1 (L.hm (m1 hw))
    rw [φ_neg hb this, L.eq _ (m1 hw)]

end HL

lemma ringS {κ C : ℝ} {H : ℂ ≃ₜ ℂ} (hκ : 0 ≤ κ) (hC : 0 ≤ C) (hWQ : WQ H C) (hH : An κ H) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {q q' G : ℂ → ℂ} (h1 : DifferentiableOn ℂ q (S a))
    (h2 : ∀ z ∈ S a, deriv q z ≠ 0) (_h3 : ∀ z ∈ S a, q (z + 1) = q z) (h1' : DifferentiableOn ℂ q' (S b)) (h2' : ∀ z ∈ S b, deriv q' z ≠ 0) (_h3' : ∀ z ∈ S b, q' (z + 1) = q' z)
    (hG : ContinuousOn G (S a)) (hGi : InjOn G (S a)) (hGm : MapsTo G (S a) (S b)) (he : ∀ z ∈ S a, q' (G z) = H (q z))
    {N : ℤ} (hN : N = 1 ∨ N = -1) (hGp : ∀ z ∈ S a, G (z + 1) = G z + N) : a ≤ κ * b := by
  have hp := Real.pi_pos
  have hpc : (π : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  set l : ℂ → ℂ := fun s => I * s / (2 * π) with hl
  have l1 : ∀ s, (l s).im = s.re / (2 * π) := fun s => by
    simp only [hl]; rw [show I * s / (2 * π) = I * s / ((2 * π : ℝ) : ℂ) by push_cast; rfl, div_ofReal_im]; simp
  have l2 : ∀ m : ℝ, MapsTo l (vstrip (2 * π * m)) (S m) := fun m s hs => by
    refine ⟨?_, ?_⟩ <;> rw [l1]
    · exact div_pos hs.1 (by positivity)
    · rw [div_lt_iff₀ (by positivity)]; linarith [hs.2]
  have l3 : ∀ s, l (s + 2 * π * I) + 1 = l s := fun s => by simp only [hl]; field_simp; linear_combination I_sq * (2 * π)
  have l4 : Differentiable ℂ l := by simp only [hl]; fun_prop
  have l5 : ∀ s, deriv l s ≠ 0 := fun s => by
    have : HasDerivAt l (I * 1 / (2 * π)) s := ((hasDerivAt_id s).const_mul I).div_const _
    rw [this.deriv]; simp [hpc]
  have l6 : ∀ m : ℝ, ∀ s ∈ vstrip (2 * π * m), s + 2 * π * I ∈ vstrip (2 * π * m) := fun m s hs => by
    change (s + 2 * π * I).re ∈ Ioo _ _
    have : (s + 2 * π * I).re = s.re := by simp
    rw [this]; exact hs
  have l7 : ∀ z, l (-(2 * π * I) * z) = z := fun z => by simp only [hl]; field_simp; linear_combination (-z) * I_sq
  have l8 : ∀ z ∈ S b, -(2 * π * I) * z ∈ vstrip (2 * π * b) := fun z hz => by
    change (-(2 * π * I) * z).re ∈ Ioo _ _
    have : (-(2 * π * I) * z).re = 2 * π * z.im := by simp
    rw [this]; exact ⟨mul_pos (by positivity) hz.1, mul_lt_mul_of_pos_left hz.2 (by positivity)⟩
  have hv : ∀ m, IsOpen (vstrip m) := fun m => isOpen_vstrip
  have hGs : ∀ s ∈ vstrip (2 * π * a), G (l (s + 2 * π * I)) = G (l s) - N := fun s hs => by
    have := hGp _ (l2 a (l6 a s hs))
    rw [l3] at this; rw [this]; ring
  have := ring_lift (h := H) (q := fun s => q (l s)) (q' := fun s => q' (l s)) (G := fun s => -(2 * π * I) * G (l s)) hκ hC hWQ hH (m := 2 * π * a) (m' := 2 * π * b) (by positivity) (by positivity)
    (h1.comp l4.differentiableOn (l2 a)) (comp_d (hv _) (isOpen_S a) h1 h2 l4.differentiableOn (fun s _ => l5 s) (l2 a))
    (h1'.comp l4.differentiableOn (l2 b)) (comp_d (hv _) (isOpen_S b) h1' h2' l4.differentiableOn (fun s _ => l5 s) (l2 b))
    (continuousOn_const.mul (hG.comp l4.continuous.continuousOn (l2 a)))
    (fun s hs s' hs' h => by
      have h4 := hGi (l2 a hs) (l2 a hs') (mul_left_cancel₀ (neg_ne_zero.2 tpi) h)
      simp only [hl] at h4; field_simp at h4; exact h4)
    (fun s hs => l8 _ (hGm (l2 a hs))) (fun s hs => by rw [l7, he _ (l2 a hs)])
    (by
      rcases hN with rfl | rfl
      · left; intro s hs; rw [hGs s hs]; push_cast; ring
      · right; intro s hs; rw [hGs s hs]; push_cast; ring)
  have h5 : 2 * π * a ≤ 2 * π * (κ * b) := by linarith
  exact le_of_mul_le_mul_left h5 (by positivity)


end GeneralMultibrot.ActualMotionCircularStrip

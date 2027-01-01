module

public import GeneralMultibrot.BoettcherPulledRoots
public import GeneralMultibrot.DynamicalBoettcherGlobal
public import GeneralMultibrot.ProperExterior
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Group.FunctionSeries

@[expose] public section

/-! # Uniform high-G family chart for bounded parameter sets.

The actual principal-log chart depends continuously on both variables.
A Cauchy estimate on the reciprocal chart, uniform in bounded c, gives
injectivity on a common exterior. Proper mapping and compactness then
give inverse maps continuous in the parameter and target, not assumed.
-/

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.BoettcherNearInfinity GeneralMultibrot.BoettcherLocalExtension
open GeneralMultibrot.DynamicalBoettcherGlobal

namespace GeneralMultibrot.BoettcherUniformFamily

set_option maxHeartbeats 800000 in
/-- Joint continuity of the actual logarithmic series on its whole indicated region. -/
theorem continuousOn_boettcherLog_pair (d : ℕ) (hd : 2 ≤ d) :
    ContinuousOn (fun p : ℂ × ℂ => boettcherLog d p.1 p.2) {p | outerRegion p.1 p.2} := by
  let U : Set (ℂ × ℂ) := {p | outerRegion p.1 p.2}
  have hiter : ∀ n : ℕ, Continuous (fun p : ℂ × ℂ => (criticalIter d p.1)^[n] p.2) := by
    intro n
    induction n with
    | zero => simpa using continuous_snd
    | succ n ih =>
        simp only [Function.iterate_succ_apply', criticalIter]
        exact (ih.pow d).add continuous_fst
  change ContinuousOn (fun p : ℂ × ℂ => ∑' n : ℕ, boettcherTerm d p.1 p.2 n) U
  refine continuousOn_tsum (s := U) (f := fun (n : ℕ) (p : ℂ × ℂ) => boettcherTerm d p.1 p.2 n) ?_ summable_geometric_two ?_
  · intro n
    have hcorr : ContinuousOn (fun p : ℂ × ℂ => correction d p.1 p.2 n) U := by
      unfold correction
      exact continuous_fst.continuousOn.div ((hiter n).pow d).continuousOn (fun p hp =>
        pow_ne_zero _ (nonzero_of_outerRegion (outerRegion_iterate d hd hp n)))
    have hlog : ContinuousOn (fun p : ℂ × ℂ => Complex.log (1 + correction d p.1 p.2 n)) U := by
      apply (continuousOn_const.add hcorr).clog
      exact fun p hp => correction_slitPlane d hd hp n
    exact hlog.div_const _
  · exact fun n p hp => norm_boettcherTerm_le_geometric d hd hp n

theorem continuousOn_boettcherPhi_pair (d : ℕ) (hd : 2 ≤ d) :
    ContinuousOn (fun p : ℂ × ℂ => boettcherPhi d p.1 p.2) {p | outerRegion p.1 p.2} :=
  continuous_snd.continuousOn.mul (continuousOn_boettcherLog_pair d hd).cexp

/-- Reciprocal chart is holomorphic on the common inverse-radius disk. -/
theorem differentiableOn_reciprocal_ball (d : ℕ) (hd : 2 ≤ d) {c : ℂ} {R : ℝ}
    (hR : max 2 ‖c‖ ≤ R) :
    DifferentiableOn ℂ (reciprocalChart (boettcherPhi d c)) (ball 0 R⁻¹) := by
  have hR0 : 0 < R := zero_lt_two.trans_le ((le_max_left 2 ‖c‖).trans hR)
  intro w hw
  by_cases hw0 : w = 0
  · subst w
    exact (reciprocalChart_hasDerivAt_zero (tendsto_boettcherPhi_at_infty d hd c)).differentiableAt.differentiableWithinAt
  · have hsmall : ‖w‖ < R⁻¹ := mem_ball_zero_iff.1 hw
    have hwpos := norm_pos_iff.mpr hw0
    have hbig : R < ‖w⁻¹‖ := by
      rw [norm_inv]
      have h := (inv_lt_inv₀ (inv_pos.mpr hR0) hwpos).2 hsmall
      simpa only [inv_inv] using h
    have houter : max 2 ‖c‖ < ‖w⁻¹‖ := hR.trans_lt hbig
    have hreg : outerRegion c w⁻¹ :=
      ⟨(le_max_left 2 ‖c‖).trans_lt houter, (le_max_right 2 ‖c‖).trans houter.le⟩
    have hf := (differentiableOn_boettcherPhi_fixed_parameter d hd c).differentiableAt
      ((isOpen_lt continuous_const continuous_norm).mem_nhds houter)
    have hcomp : DifferentiableAt ℂ (fun t : ℂ => (boettcherPhi d c t⁻¹)⁻¹) w :=
      (hf.comp w (hasDerivAt_inv hw0).differentiableAt).inv (boettcherPhi_ne_zero d hreg)
    apply DifferentiableAt.differentiableWithinAt (hcomp.congr_of_eventuallyEq ?_)
    filter_upwards [eventually_ne_nhds hw0] with t ht
    simp [reciprocalChart, ht]

/-- The quantitative normalization controls the reciprocal error uniformly. -/
theorem reciprocal_difference_bound (d : ℕ) (hd : 2 ≤ d) {c w : ℂ} {R : ℝ}
    (hR : max 2 ‖c‖ ≤ R) (h100 : 100 ≤ R) (hw : w ∈ ball 0 R⁻¹) :
    ‖reciprocalChart (boettcherPhi d c) w - w‖ ≤ 3 * ‖w‖ ^ 2 := by
  by_cases hw0 : w = 0
  · simp [hw0]
  have hR0 : 0 < R := by linarith
  have hsmall : ‖w‖ < R⁻¹ := mem_ball_zero_iff.1 hw
  have hwpos := norm_pos_iff.mpr hw0
  have hbig : R < ‖w⁻¹‖ := by
    rw [norm_inv]
    have h := (inv_lt_inv₀ (inv_pos.mpr hR0) hwpos).2 hsmall
    simpa only [inv_inv] using h
  have ho : max 2 ‖c‖ < ‖w⁻¹‖ := hR.trans_lt hbig
  have hreg : outerRegion c w⁻¹ := ⟨(le_max_left 2 ‖c‖).trans_lt ho, (le_max_right 2 ‖c‖).trans ho.le⟩
  have hL : ‖boettcherLog d c w⁻¹‖ ≤ (3 / 2 : ℝ) * ‖w‖ := by
    simpa [norm_inv, div_eq_mul_inv] using norm_boettcherLog_le_radius d hd hreg
  have hsmall' : ‖w‖ < 1 / 100 := hsmall.trans_le (by
    rw [one_div]; exact inv_anti₀ (by norm_num) h100)
  have hL1 : ‖-boettcherLog d c w⁻¹‖ ≤ 1 := by rw [norm_neg]; linarith
  have heq : reciprocalChart (boettcherPhi d c) w = w * Complex.exp (-boettcherLog d c w⁻¹) := by
    simp [reciprocalChart, hw0, boettcherPhi, Complex.exp_neg, mul_comm]
  have hsub : reciprocalChart (boettcherPhi d c) w - w =
      w * (Complex.exp (-boettcherLog d c w⁻¹) - 1) := by rw [heq]; ring
  rw [hsub, norm_mul]
  have he := Complex.norm_exp_sub_one_le hL1
  rw [norm_neg] at he
  calc
    _ ≤ ‖w‖ * (2 * ‖boettcherLog d c w⁻¹‖) := mul_le_mul_of_nonneg_left he (norm_nonneg _)
    _ ≤ ‖w‖ * (2 * ((3 / 2 : ℝ) * ‖w‖)) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 800000 in
/-- Cauchy's estimate makes the reciprocal error a strict contraction on the half disk;
    the actual Böttcher map is therefore injective outside the common radius 2R. -/
theorem boettcher_injOn_uniform_exterior (d : ℕ) (hd : 2 ≤ d) {c : ℂ} {R : ℝ}
    (hR : max 2 ‖c‖ ≤ R) (h100 : 100 ≤ R) :
    Set.InjOn (boettcherPhi d c) {z : ℂ | 2 * R < ‖z‖} := by
  let r : ℝ := R⁻¹
  have hR0 : 0 < R := by linarith
  have hr : 0 < r := inv_pos.mpr hR0
  have hr100 : r ≤ (1 : ℝ) / 100 := by dsimp [r]; rw [one_div]; exact inv_anti₀ (by norm_num) h100
  let E : ℂ → ℂ := fun w => reciprocalChart (boettcherPhi d c) w - w
  have hE : DifferentiableOn ℂ E (ball 0 r) :=
    (differentiableOn_reciprocal_ball d hd hR).sub differentiableOn_id
  have herr : ∀ w ∈ ball (0 : ℂ) r, ‖E w‖ ≤ 3 * r ^ 2 := by
    intro w hw
    have h := reciprocal_difference_bound d hd hR h100 hw
    have hn : ‖w‖ < r := mem_ball_zero_iff.1 hw
    exact h.trans (by gcongr)
  have hder : ∀ w ∈ ball (0 : ℂ) (r/2), ‖deriv E w‖ ≤ 1/2 := by
    intro w hw
    have hsub : closedBall w (r/2) ⊆ ball 0 r := by
      intro t ht
      have h1 : dist t w ≤ r/2 := ht
      have h2 : dist w 0 < r/2 := hw
      have h3 := dist_triangle t w 0
      show dist t 0 < r
      linarith
    have hdiff := hE.diffContOnCl_ball hsub
    have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith : 0 < r/2)
      hdiff (fun t ht => herr t (hsub (sphere_subset_closedBall ht)))
    apply hC.trans
    apply (div_le_iff₀ (by linarith : 0 < r/2)).2
    nlinarith [mul_le_mul_of_nonneg_right hr100 hr.le]
  have hψinj : Set.InjOn (reciprocalChart (boettcherPhi d c)) (ball 0 (r/2)) := by
    intro x hx y hy heq
    have hsub : ball (0 : ℂ) (r/2) ⊆ ball (0 : ℂ) r := ball_subset_ball (by linarith)
    have hdiff : ∀ t ∈ ball (0 : ℂ) (r/2), DifferentiableAt ℂ E t := fun t ht =>
      hE.differentiableAt (isOpen_ball.mem_nhds (hsub ht))
    have hLip := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hder (convex_ball (0 : ℂ) (r/2)) hx hy
    have hEq : E y - E x = x - y := by dsimp [E]; rw [heq]; ring
    rw [hEq, norm_sub_rev] at hLip
    have : ‖y-x‖ = 0 := by nlinarith [norm_nonneg (y-x)]
    exact sub_eq_zero.mp (norm_eq_zero.mp this) |>.symm
  intro z hz w hw heq
  have hz' : 2 * R < ‖z‖ := hz
  have hw' : 2 * R < ‖w‖ := hw
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hw0 : w ≠ 0 := norm_pos_iff.mp (by linarith)
  have hzsmall : z⁻¹ ∈ ball (0 : ℂ) (r/2) := by
    rw [mem_ball_zero_iff, norm_inv, show r / 2 = (2 * R)⁻¹ by dsimp [r]; field_simp]
    exact (inv_lt_inv₀ (norm_pos_iff.mpr hz0) (by positivity)).2 hz'
  have hwsmall : w⁻¹ ∈ ball (0 : ℂ) (r/2) := by
    rw [mem_ball_zero_iff, norm_inv, show r / 2 = (2 * R)⁻¹ by dsimp [r]; field_simp]
    exact (inv_lt_inv₀ (norm_pos_iff.mpr hw0) (by positivity)).2 hw'
  apply inv_injective
  apply hψinj hzsmall hwsmall
  simp [reciprocalChart, inv_ne_zero hz0, inv_ne_zero hw0, heq]

/-- If the Green height is large compared with the uniform bound on c, the
    actual point belongs to the common exterior disk. -/
theorem norm_gt_of_high_green (d : ℕ) (hd : 2 ≤ d) {B R S : ℝ} (hR : 1 ≤ R)
    (hS : Real.log R + Real.log (1+B) < S) {c z : ℂ} (hc : ‖c‖ ≤ B)
    (hz : S < greenPotential d c z) : R < ‖z‖ := by
  have hC : Real.log (1+‖c‖) ≤ Real.log (1+B) := Real.log_le_log (by positivity) (by linarith)
  have herr := greenPotential_error d hd c z
  have hlog : Real.log R < logPlus z := by linarith [neg_abs_le (logPlus z - greenPotential d c z)]
  unfold logPlus at hlog
  have hmax := (Real.log_lt_log_iff (by linarith : 0 < R)
    (lt_of_lt_of_le one_pos (le_max_left 1 ‖z‖))).1 hlog
  rcases max_cases 1 ‖z‖ with ⟨h1, _⟩ | ⟨h2, _⟩
  · rw [h1] at hmax; linarith
  · rwa [h2] at hmax

set_option maxHeartbeats 1000000 in
/-- Uniform high-G fiber bijection of the actual logarithmic chart. -/
theorem high_green_fiber_bij (d : ℕ) (hd : 2 ≤ d) {B R S : ℝ} (h100 : 100 ≤ R)
    (hBR : B ≤ R) (hS : Real.log (2*R) + Real.log (1+B) < S)
    {c : ℂ} (hc : ‖c‖ ≤ B) :
    Set.BijOn (boettcherPhi d c) {z : ℂ | S < greenPotential d c z}
      {w : ℂ | Real.exp S < ‖w‖} := by
  let U : Set ℂ := {z | S < greenPotential d c z}
  let W : Set ℂ := {w | Real.exp S < ‖w‖}
  let κ : ℂ := (Real.exp (-S) : ℂ)
  let F : ℂ → ℂ := fun z => κ * boettcherPhi d c z
  have hR : max 2 ‖c‖ ≤ R := max_le (by linarith) (hc.trans hBR)
  have hUout : ∀ z ∈ U, 2*R < ‖z‖ := fun z hz => norm_gt_of_high_green d hd (by linarith) hS hc hz
  have hreg : ∀ z ∈ U, outerRegion c z := fun z hz =>
    ⟨(le_max_left 2 ‖c‖).trans_lt (hR.trans_lt (by linarith [hUout z hz])),
      (le_max_right 2 ‖c‖).trans (hR.trans (by linarith [hUout z hz]))⟩
  have hmod : ∀ z ∈ U, ‖boettcherPhi d c z‖ = Real.exp (greenPotential d c z) := by
    intro z hz
    rw [← log_norm_boettcherPhi_eq_greenPotential d hd (hreg z hz),
      Real.exp_log (norm_pos_iff.mpr (boettcherPhi_ne_zero d (hreg z hz)))]
  have hκnorm : ‖κ‖ = Real.exp (-S) := Complex.norm_of_nonneg (Real.exp_pos _).le
  have hκnz : κ ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hmod' : ∀ z ∈ U, ‖F z‖ = Real.exp (greenPotential d c z - S) := by
    intro z hz
    change ‖κ * boettcherPhi d c z‖ = _
    rw [norm_mul, hκnorm, hmod z hz, ← Real.exp_add]
    congr 1; ring
  have hU : IsOpen U := by
    have hpair : Continuous (fun z : ℂ => (c,z)) := continuous_const.prodMk continuous_id
    have hG : Continuous (fun z : ℂ => greenPotential d c z) := by
      change Continuous ((fun p : ℂ × ℂ => greenPotential d p.1 p.2) ∘ (fun z : ℂ => (c,z)))
      exact (continuous_greenPotential d hd).comp hpair
    exact isOpen_lt continuous_const hG
  have hhol : DifferentiableOn ℂ (boettcherPhi d c) U :=
    (differentiableOn_boettcherPhi_fixed_parameter d hd c).mono (fun z hz =>
      hR.trans_lt (by linarith [hUout z hz]))
  have hF : DifferentiableOn ℂ F U := (differentiableOn_const κ).mul hhol
  have hinj : Set.InjOn (boettcherPhi d c) U :=
    (boettcher_injOn_uniform_exterior d hd hR h100).mono (fun z hz => hUout z hz)
  have hinjF : Set.InjOn F U := fun z hz w hw he =>
    hinj hz hw (mul_left_cancel₀ hκnz he)
  have hm : Set.MapsTo F U {w : ℂ | 1 < ‖w‖} := by
    intro z hz
    change 1 < ‖F z‖
    rw [hmod' z hz, Real.one_lt_exp_iff]
    exact sub_pos.mpr hz
  have hK : ∀ a b : ℝ, 1 < a → IsCompact (U ∩ {z | a ≤ ‖F z‖ ∧ ‖F z‖ ≤ b}) := by
    intro a b ha
    by_cases hb : 0 < b
    · have heq : U ∩ {z | a ≤ ‖F z‖ ∧ ‖F z‖ ≤ b} =
          GeneralMultibrot.ExteriorCovering.greenSet d c (Icc (S + Real.log a) (S + Real.log b)) := by
        ext z
        constructor
        · rintro ⟨hz,haz,hbz⟩
          change a ≤ ‖F z‖ at haz
          change ‖F z‖ ≤ b at hbz
          rw [hmod' z hz] at haz hbz
          have hA := (Real.log_le_iff_le_exp (by linarith : 0 < a)).2 haz
          have hB := (Real.le_log_iff_exp_le hb).2 hbz
          change S + Real.log a ≤ greenPotential d c z ∧ greenPotential d c z ≤ S + Real.log b
          exact ⟨by linarith, by linarith⟩
        · intro hz
          change S + Real.log a ≤ greenPotential d c z ∧ greenPotential d c z ≤ S + Real.log b at hz
          have hlog := Real.log_pos ha
          have hzu : z ∈ U := by change S < greenPotential d c z; linarith [hz.1]
          refine ⟨hzu,?_⟩
          change a ≤ ‖F z‖ ∧ ‖F z‖ ≤ b
          rw [hmod' z hzu]
          exact ⟨(Real.log_le_iff_le_exp (by linarith : 0 < a)).1 (by linarith [hz.1]),
            (Real.le_log_iff_exp_le hb).1 (by linarith [hz.2])⟩
      rw [heq]
      exact GeneralMultibrot.ExteriorCovering.isCompact_greenSet hd c isCompact_Icc
    · have heq : U ∩ {z | a ≤ ‖F z‖ ∧ ‖F z‖ ≤ b} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        rintro z ⟨_,hz⟩
        change a ≤ ‖F z‖ ∧ ‖F z‖ ≤ b at hz
        linarith [hz.1,hz.2]
      rw [heq]; exact isCompact_empty
  have hnon : U.Nonempty := GeneralMultibrot.ExteriorCovering.greenSuperlevel_nonempty hd c S
  have hbijScaled := GeneralMultibrot.ProperExterior.bijOn_of_proper hU hF hm hK hnon
    ⟨0, hinjF.mono inter_subset_left⟩
  refine ⟨?_, hinj, ?_⟩
  · intro z hz
    change z ∈ U at hz
    change Real.exp S < ‖boettcherPhi d c z‖
    rw [hmod z hz]
    exact Real.exp_lt_exp.mpr hz
  · intro w hw
    have hw' : Real.exp S < ‖w‖ := hw
    have hscaled : κ * w ∈ {w : ℂ | 1 < ‖w‖} := by
      change 1 < ‖κ*w‖
      rw [norm_mul, hκnorm]
      calc
        1 = Real.exp (-S) * Real.exp S := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        _ < _ := mul_lt_mul_of_pos_left hw' (Real.exp_pos _)
    obtain ⟨z,hz,heq⟩ := hbijScaled.surjOn hscaled
    exact ⟨z,hz,mul_left_cancel₀ hκnz heq⟩

set_option maxHeartbeats 1000000 in
/-- High-G family chart over an arbitrary bounded parameter set P. The inverse
    is jointly continuous: boundedness of inverse images follows from the actual
    Green error and every cluster point is forced by fiberwise injectivity. -/
theorem familyChart_of_large_height (d : ℕ) (hd : 2 ≤ d) (P : Set ℂ) {B R S : ℝ}
    (hP : ∀ c ∈ P, ‖c‖ ≤ B) (h100 : 100 ≤ R) (hBR : B ≤ R)
    (hS : Real.log (2*R) + Real.log (1+B) < S) :
    ∃ χ : ℂ × ℂ → ℂ, FamilyChart d P S (fun p => boettcherPhi d p.1 p.2) χ := by
  classical
  let U := greenDomain d P S
  let W := roundDomain P S
  let φ : ℂ × ℂ → ℂ := fun p => boettcherPhi d p.1 p.2
  have hbij : ∀ c ∈ P, Set.BijOn (boettcherPhi d c) {z : ℂ | S < greenPotential d c z}
      {w : ℂ | Real.exp S < ‖w‖} := fun c hc => high_green_fiber_bij d hd h100 hBR hS (hP c hc)
  have hsub : U ⊆ {p : ℂ × ℂ | outerRegion p.1 p.2} := by
    intro p hp
    have hc := hP p.1 hp.1
    have hz := norm_gt_of_high_green d hd (by linarith : 1 ≤ 2*R) hS hc hp.2
    exact ⟨by linarith, by linarith⟩
  have hφcont : ContinuousOn φ U := (continuousOn_boettcherPhi_pair d hd).mono hsub
  have hmod : ∀ p ∈ U, ‖φ p‖ = Real.exp (greenPotential d p.1 p.2) := by
    intro p hp
    change ‖boettcherPhi d p.1 p.2‖ = _
    rw [← log_norm_boettcherPhi_eq_greenPotential d hd (hsub hp),
      Real.exp_log (norm_pos_iff.mpr (boettcherPhi_ne_zero d (hsub hp)))]
  let χ : ℂ × ℂ → ℂ := fun q => if h : q ∈ W then
    Classical.choose ((hbij q.1 h.1).surjOn h.2) else 0
  have hχ : ∀ q ∈ W, (q.1,χ q) ∈ U ∧ φ (q.1,χ q) = q.2 := by
    intro q hq
    have h := Classical.choose_spec ((hbij q.1 hq.1).surjOn hq.2)
    simp only [χ,dite_eq_left hq]
    exact ⟨⟨hq.1,h.1⟩,h.2⟩
  have hχφ : ∀ p ∈ U, χ (p.1,φ p) = p.2 := by
    intro p hp
    have hw : (p.1,φ p) ∈ W := ⟨hp.1,by rw [hmod p hp]; exact Real.exp_lt_exp.mpr hp.2⟩
    have h := hχ (p.1,φ p) hw
    exact (hbij p.1 hp.1).injOn h.1.2 hp.2 h.2
  have hχcont : ContinuousOn χ W := by
    intro q hq
    let l := 𝓝[W] q
    change Tendsto χ l (𝓝 (χ q))
    let M := ‖q.2‖ + 1
    let C := Real.log (1+B)
    let K := closedBall (0 : ℂ) (Real.exp (Real.log M + C))
    have hM : 0 < M := by dsimp [M]; positivity
    have hq2M : ‖q.2‖ < M := by dsimp [M]; linarith
    have hnear : ∀ᶠ p in l, p ∈ W := self_mem_nhdsWithin
    have hnorm : Tendsto (fun p : ℂ × ℂ => ‖p.2‖) l (𝓝 ‖q.2‖) :=
      continuous_snd.norm.continuousAt.continuousWithinAt
    have hnormM : ∀ᶠ p in l, ‖p.2‖ < M := hnorm.eventually (Iio_mem_nhds hq2M)
    have hbound : ∀ᶠ p in l, χ p ∈ K := by
      filter_upwards [hnear,hnormM] with p hp hpm
      have hmodp := hmod (p.1,χ p) (hχ p hp).1
      rw [(hχ p hp).2] at hmodp
      have hG := (Real.le_log_iff_exp_le hM).2 (hmodp.symm.trans_le hpm.le)
      have hc := hP p.1 hp.1
      have hC : Real.log (1 + ‖p.1‖) ≤ C := Real.log_le_log (by positivity) (by linarith)
      have herr := greenPotential_error d hd p.1 (χ p)
      have hℓ : logPlus (χ p) ≤ Real.log M + C := by
        linarith [le_abs_self (logPlus (χ p) - greenPotential d p.1 (χ p))]
      unfold logPlus at hℓ
      change χ p ∈ closedBall 0 (Real.exp (Real.log M + C))
      rw [mem_closedBall_zero_iff]
      exact (le_max_right 1 ‖χ p‖).trans ((Real.log_le_iff_le_exp
        (lt_of_lt_of_le one_pos (le_max_left 1 ‖χ p‖))).1 hℓ)
    refine (isCompact_closedBall (0 : ℂ) (Real.exp (Real.log M + C))).tendsto_nhds_of_unique_mapClusterPt hbound ?_
    intro x hx hcluster
    let l' := Filter.comap χ (𝓝 x) ⊓ l
    have : NeBot l' := neBot_inf_comap_iff_map'.2 hcluster
    have hle : l' ≤ 𝓝 q := inf_le_right.trans nhdsWithin_le_nhds
    have ht1 : Tendsto (fun p : ℂ × ℂ => p.1) l' (𝓝 q.1) :=
      continuous_fst.continuousAt.tendsto.mono_left hle
    have htx : Tendsto χ l' (𝓝 x) := tendsto_iff_comap.2 inf_le_left
    have hpair : Tendsto (fun p : ℂ × ℂ => (p.1,χ p)) l' (𝓝 (q.1,x)) := ht1.prodMk_nhds htx
    have hnear' : ∀ᶠ p in l', p ∈ W := hnear.filter_mono inf_le_right
    have hGlim : Tendsto (fun p : ℂ × ℂ => Real.exp (greenPotential d p.1 (χ p))) l'
        (𝓝 (Real.exp (greenPotential d q.1 x))) := by
      exact ((Real.continuous_exp.comp (continuous_greenPotential d hd)).continuousAt.tendsto.comp hpair).congr (fun _ => rfl)
    have hnorm' : Tendsto (fun p : ℂ × ℂ => ‖p.2‖) l' (𝓝 ‖q.2‖) := hnorm.mono_left inf_le_right
    have heq : (fun p : ℂ × ℂ => Real.exp (greenPotential d p.1 (χ p))) =ᶠ[l'] (fun p => ‖p.2‖) := by
      filter_upwards [hnear'] with p hp
      calc
        Real.exp (greenPotential d p.1 (χ p)) = ‖φ (p.1,χ p)‖ := (hmod (p.1,χ p) (hχ p hp).1).symm
        _ = ‖p.2‖ := congrArg norm (hχ p hp).2
    have hval := tendsto_nhds_unique_of_eventuallyEq hGlim hnorm' heq
    have hqx : (q.1,x) ∈ U := ⟨hq.1, Real.exp_lt_exp.mp (by rw [hval]; exact hq.2)⟩
    have hpairU : Tendsto (fun p : ℂ × ℂ => (p.1,χ p)) l' (𝓝[U] (q.1,x)) :=
      tendsto_nhdsWithin_iff.2 ⟨hpair,hnear'.mono fun p hp => (hχ p hp).1⟩
    have hΦlim : Tendsto (fun p : ℂ × ℂ => φ (p.1,χ p)) l' (𝓝 (φ (q.1,x))) :=
      ((hφcont (q.1,x) hqx).tendsto.comp hpairU).congr (fun _ => rfl)
    have ht2 : Tendsto (fun p : ℂ × ℂ => p.2) l' (𝓝 q.2) :=
      continuous_snd.continuousAt.tendsto.mono_left hle
    have hval' := tendsto_nhds_unique_of_eventuallyEq hΦlim ht2 (hnear'.mono fun p hp => (hχ p hp).2)
    exact (hbij q.1 hq.1).injOn hqx.2 (hχ q hq).1.2 (hval'.trans (hχ q hq).2.symm)
  refine ⟨χ, ⟨hφcont,hχcont,hmod,fun q hq => (hχ q hq).1,fun q hq => (hχ q hq).2,hχφ,?_,?_⟩⟩
  · exact fun p hp => boettcherPhi_step d hd (hsub hp)
  · intro V hV c z hc hz hmap
    exact differentiableOn_boettcherPhi_composed d hd hV hc hz (fun w hw => hsub (hmap w hw))

/-- An actual uniform outer family chart exists over every bounded parameter set. -/
theorem exists_high_familyChart_bounded (d : ℕ) (hd : 2 ≤ d) (P : Set ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hP : ∀ c ∈ P, ‖c‖ ≤ B) :
    ∃ S : ℝ, 0 < S ∧ ∃ χ : ℂ × ℂ → ℂ,
      FamilyChart d P S (fun p => boettcherPhi d p.1 p.2) χ := by
  let R := max 100 B
  let S := Real.log (2*R) + Real.log (1+B) + 1
  have hR : 100 ≤ R := le_max_left _ _
  have hlogR : 0 ≤ Real.log (2*R) := Real.log_nonneg (by linarith)
  have hlogB : 0 ≤ Real.log (1+B) := Real.log_nonneg (by linarith)
  refine ⟨S, by dsimp [S]; linarith, ?_⟩
  exact familyChart_of_large_height d hd P hP hR (le_max_right _ _) (by dsimp [S]; linarith)

end GeneralMultibrot.BoettcherUniformFamily

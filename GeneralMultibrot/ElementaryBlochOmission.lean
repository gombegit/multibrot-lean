/-
An elementary quantitative Bloch estimate from Cauchy's inequality and
local control of the nonzero derivative. No plane uniformization is used.
-/
module
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.NormalFamilies
public import Mathlib.Analysis.Complex.OpenMapping

@[expose] public section
noncomputable section
open Filter Topology Set Metric Complex
namespace GeneralMultibrot.ElementaryBlochOmission
set_option maxHeartbeats 1200000

/-- If the image of the unit disk omits a point in every radius-16 disk,
then the derivative is uniformly bounded on the closed half disk. -/
theorem derivative_bound {f : ℂ→ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (homit : ∀ z : ℂ,∃ w∈ball z 16,w∉f '' ball 0 1) :
    ∀ z∈closedBall (0:ℂ) (1/2),‖deriv f z‖≤4096 := by
  let R : ℝ := 3/4
  have hR : 0<R ∧ R<1 := by dsimp [R];norm_num
  let E : ℂ → ℝ := fun z=>(R-‖z‖)*‖deriv f z‖
  have hBig : closedBall (0:ℂ) R⊆ball 0 1 := closedBall_subset_ball hR.2
  have hD : DifferentiableOn ℂ (deriv f) (ball 0 1) := hf.deriv isOpen_ball
  have hEc : ContinuousOn E (closedBall 0 R) :=
    (continuous_const.sub continuous_norm).continuousOn.mul
      (continuous_norm.comp_continuousOn (hD.continuousOn.mono hBig))
  obtain ⟨q,hq,hmax⟩ := (isCompact_closedBall (0:ℂ) R).exists_isMaxOn
    ⟨0,mem_closedBall_self hR.1.le⟩ hEc
  have hqR : ‖q‖≤R := mem_closedBall_zero_iff.1 hq
  let a : ℝ := ‖deriv f q‖
  let M : ℝ := (R-‖q‖)*a
  have ha : 0≤a := norm_nonneg _
  have hM : 0≤M := mul_nonneg (sub_nonneg.2 hqR) ha
  have hmax' (z : ℂ) (hz : ‖z‖≤R) : (R-‖z‖)*‖deriv f z‖≤M :=
    hmax (mem_closedBall_zero_iff.2 hz)
  have hMb : M≤1024 := by
    by_contra! hBad
    have hMp : 0<M := by linarith
    have hmargin : 0<R-‖q‖ := by
      by_contra! hle
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hle ha)) hMp
    have ha0 : 0<a := by
      by_contra! hle
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hmargin.le hle)) hMp
    let r : ℝ := (R-‖q‖)/2
    have hr : 0<r := half_pos hmargin
    let s : ℝ := r/8
    have hs : 0<s := by dsimp [s];positivity
    have hsle : s≤r/2 := by dsimp [s];linarith
    have hQbig : closedBall q r⊆closedBall (0:ℂ) R := by
      apply closedBall_subset_closedBall'
      rw [dist_zero_right]
      change (R-‖q‖)/2 + ‖q‖ ≤ R
      calc (R-‖q‖)/2 + ‖q‖ ≤ (R-‖q‖)+‖q‖ := add_le_add_left (half_le_self hmargin.le) _
        _ = R := sub_add_cancel _ _
    have hQsub := hQbig.trans hBig
    have hDbd (z : ℂ) (hz : z∈closedBall q r) : ‖deriv f z‖≤2*a := by
      have hzR := mem_closedBall_zero_iff.1 (hQbig hz)
      have h1 : ‖z‖≤‖q‖+r := by
        have h := mem_closedBall_iff_norm.1 hz
        have h' := norm_add_le (z-q) q
        rw [sub_add_cancel] at h'
        linarith
      have h2 : r≤R-‖z‖ := by dsimp [r] at *;linarith
      have hh := hmax' z hzR
      have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (deriv f z))
      change _≤(R-‖q‖)*a at hh
      have he : (R-‖q‖)*a=r*(2*a) := by dsimp [r];ring
      rw [he] at hh
      exact le_of_mul_le_mul_left (h3.trans hh) hr
    have hSsub : closedBall q s⊆ball (0:ℂ) 1 :=
      (closedBall_subset_closedBall (by linarith : s≤r)).trans hQsub
    have hDdiff (z : ℂ) (hz : z∈closedBall q s) : DifferentiableAt ℂ (deriv f) z :=
      (hD z (hSsub hz)).differentiableAt (isOpen_ball.mem_nhds (hSsub hz))
    have hDDbd (z : ℂ) (hz : z∈closedBall q s) : ‖deriv (deriv f) z‖≤4*a/r := by
      have hh : closedBall z (r/2)⊆closedBall q r := by
        apply closedBall_subset_closedBall'
        have := mem_closedBall.1 hz
        linarith only [this,hsle]
      have hC := TauCeti.norm_deriv_le_of_forall_mem_closedBall_norm_le hD
        (half_pos hr) (hh.trans hQsub) (fun v hv=>hDbd v (hh hv))
      calc ‖deriv (deriv f) z‖≤2*a/(r/2) := hC
        _ = 4*a/r := by ring
    have hClose (z : ℂ) (hz : z∈closedBall q s) : ‖deriv f z-deriv f q‖≤a/2 := by
      have h := (convex_closedBall q s).norm_image_sub_le_of_norm_deriv_le hDdiff hDDbd
        (mem_closedBall_self hs.le) hz
      have hz' := mem_closedBall_iff_norm.1 hz
      calc ‖deriv f z-deriv f q‖≤(4*a/r)*‖z-q‖ := h
        _≤(4*a/r)*s := mul_le_mul_of_nonneg_left hz' (by positivity)
        _=a/2 := by dsimp [s];field_simp;ring
    let H : ℂ→ℂ := fun z=>f z-f q-deriv f q*(z-q)
    have hHd (z : ℂ) (hz : z∈closedBall q s) : HasDerivAt H (deriv f z-deriv f q) z := by
      have h := (hf z (hSsub hz)).differentiableAt (isOpen_ball.mem_nhds (hSsub hz))
      have hEq := (h.hasDerivAt.sub_const (f q)).fun_sub
        (((hasDerivAt_id z).sub_const q).const_mul (deriv f q))
      simpa only [H,mul_one,id_eq] using hEq
    have hHbd (z : ℂ) (hz : z∈closedBall q s) : ‖H z‖≤(a/2)*‖z-q‖ := by
      have h := (convex_closedBall q s).norm_image_sub_le_of_norm_deriv_le
        (fun v hv=>(hHd v hv).differentiableAt) (fun v hv=>by rw [(hHd v hv).deriv]; exact hClose v hv)
        (mem_closedBall_self hs.le) hz
      simpa [H] using h
    have hLow (z : ℂ) (hz : z∈sphere q s) : a*s/2≤‖f z-f q‖ := by
      have hz' := mem_sphere_iff_norm.1 hz
      have h := norm_sub_le (f z-f q) (H z)
      have he : f z-f q-H z=deriv f q*(z-q) := by dsimp [H];ring
      rw [he,norm_mul,hz'] at h
      have h' := hHbd z (sphere_subset_closedBall hz)
      rw [hz'] at h'
      change a*s≤_ at h
      linarith
    have hDiffCl : DiffContOnCl ℂ f (ball q s) := hf.diffContOnCl_ball hSsub
    have hFreq : ∃ᶠ z in 𝓝 q,f z≠f q := by
      by_contra! he
      have hE : f=ᶠ[𝓝 q] (fun _=>f q) := he
      have hder := hE.deriv_eq
      simp at hder
      exact (ne_of_gt ha0) (by dsimp [a];rw [hder,norm_zero])
    have hImg : ball (f q) (a*s/4)⊆f '' closedBall q s := by
      convert hDiffCl.ball_subset_image_closedBall hs hLow hFreq using 1 <;> ring
    obtain ⟨w,hw,hom⟩ := homit (f q)
    have hMs : a*s/4=M/64 := by dsimp [M,s,r];ring
    have hw' : w∈ball (f q) (a*s/4) := by
      rw [hMs]
      exact ball_subset_ball (by linarith) hw
    exact hom ((image_mono hSsub) (hImg hw'))
  intro z hz
  have hz' := mem_closedBall_zero_iff.1 hz
  have h1 : (1/4:ℝ)≤R-‖z‖ := by dsimp [R];linarith
  have hzR : ‖z‖≤R := by dsimp [R];linarith
  have h := mul_le_mul_of_nonneg_right h1 (norm_nonneg (deriv f z))
  linarith [h.trans (hmax' z hzR)]

/-- Corresponding oscillation bound on the half disk. -/
theorem oscillation_bound {f : ℂ→ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (homit : ∀ z : ℂ,∃ w∈ball z 16,w∉f '' ball 0 1) :
    ∀ z : ℂ,‖z‖≤1/2→‖f z-f 0‖≤2048 := by
  intro z hz
  have hz' : z∈closedBall (0:ℂ) (1/2) := mem_closedBall_zero_iff.2 hz
  have hSub : closedBall (0:ℂ) (1/2)⊆ball 0 1 := closedBall_subset_ball (by norm_num)
  have hD (w : ℂ) (hw : w∈closedBall (0:ℂ) (1/2)) : DifferentiableAt ℂ f w :=
    (hf w (hSub hw)).differentiableAt (isOpen_ball.mem_nhds (hSub hw))
  have h := (convex_closedBall (0:ℂ) (1/2)).norm_image_sub_le_of_norm_deriv_le
    hD (derivative_bound hf homit) (mem_closedBall_self (by norm_num)) hz'
  simp only [sub_zero] at h
  linarith
end GeneralMultibrot.ElementaryBlochOmission

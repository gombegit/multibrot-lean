module

public import GeneralMultibrot.RigidityBeltrami
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Group.Bounded

@[expose] public section

open Set Filter Topology Complex Function
open scoped NNReal

namespace GeneralMultibrot.SmoothLocalPatch

/-- A C¹ perturbation of the identity with uniformly small real derivative is
    an actual global homeomorphism (the inverse is a contraction fixed point). -/
theorem smallPerturbation_isHomeomorph {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g)
    (hsmall : ∀ z, ‖fderiv ℝ g z‖ ≤ 1/4) :
    IsHomeomorph (fun z : ℂ => z + g z) := by
  have hgdiff := hg.differentiable (by norm_num)
  have hl : LipschitzWith (1/4 : ℝ≥0) g :=
    lipschitzWith_of_nnNorm_fderiv_le hgdiff (fun z => by exact_mod_cast hsmall z)
  have hL : ∀ x y : ℂ, ‖g x-g y‖ ≤ (1/4 : ℝ)*‖x-y‖ := by
    intro x y
    have hh := hl.dist_le_mul x y
    simpa [dist_eq_norm] using hh
  have ha : AntilipschitzWith 2 (fun z : ℂ => z + g z) := by
    refine AntilipschitzWith.of_le_mul_dist ?_
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    push_cast
    have htri : ‖x-y‖ ≤ ‖x+g x-(y+g y)‖+‖g x-g y‖ := by
      calc
        ‖x-y‖ = ‖(x+g x-(y+g y))-(g x-g y)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    linarith [hL x y,norm_nonneg (x-y)]
  refine isHomeomorph_iff_isEmbedding_surjective.mpr ⟨ha.isEmbedding (continuous_id.add hg.continuous),?_⟩
  intro y
  let T : ℂ → ℂ := fun z => y-g z
  have hT : LipschitzWith (1/4 : ℝ≥0) T := by simpa [T] using (LipschitzWith.const y).sub hl
  have hcontract : ContractingWith (1/4 : ℝ≥0) T := ⟨by norm_num,hT⟩
  let z := hcontract.fixedPoint T
  have hz := hcontract.fixedPoint_isFixedPt (f := T)
  change y-g z = z at hz
  exact ⟨z, by linear_combination -hz⟩

/-- A compactly supported C¹ patch of a germ with zero derivative at the
    center. Rescaling makes its global derivative as small as desired.
    It agrees with the rescaled germ on the unit disk. -/
theorem exists_rescaled_small_extension {g : ℂ → ℂ}
    (hg : ContDiff ℝ 1 g) (hg0 : g 0 = 0) (hg' : fderiv ℝ g 0 = 0) :
    ∃ (r : ℝ) (h : ℂ → ℂ), 0 < r ∧ ContDiff ℝ 1 h ∧
      (∀ z, ‖z‖ ≤ 1 → h z = r⁻¹ • g (r • z)) ∧
      (∀ z, ‖fderiv ℝ h z‖ ≤ 1/4) := by
  let χ : ContDiffBump (0 : ℂ) := ⟨1,2,by norm_num,by norm_num⟩
  have hχ : ContDiff ℝ 1 χ := χ.contDiff
  have hχD : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by norm_num)
  obtain ⟨C,hC⟩ := hχD.bounded_above_of_compact_support (χ.hasCompactSupport.fderiv ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  let δ : ℝ := (1/4)/(1+2*C)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hD : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
  have hevent : ∀ᶠ w in nhds (0 : ℂ), ‖fderiv ℝ g w‖ < δ := by
    have h := hD.norm.continuousAt.eventually (gt_mem_nhds (show ‖fderiv ℝ g 0‖ < δ by rwa [hg',norm_zero]))
    exact h
  obtain ⟨ρ,hρ,hρb⟩ := Metric.mem_nhds_iff.mp hevent
  let r : ℝ := ρ/4
  have hr : 0 < r := by dsimp [r]; linarith
  have hDsmall : ∀ w : ℂ, ‖w‖ ≤ 2*r → ‖fderiv ℝ g w‖ ≤ δ := by
    intro w hw
    have hw' : w ∈ Metric.ball (0 : ℂ) ρ := by
      rw [Metric.mem_ball, dist_zero_right]
      dsimp [r] at hw
      linarith
    exact (hρb hw').le
  have hgsmall : ∀ w : ℂ, ‖w‖ ≤ 2*r → ‖g w‖ ≤ δ*‖w‖ := by
    intro w hw
    have hB := convex_closedBall (0 : ℂ) (2*r)
    have h := hB.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hg.differentiable (by norm_num) z)
      (fun z hz => hDsmall z (by simpa using hz))
      (show (0 : ℂ) ∈ Metric.closedBall 0 (2*r) from Metric.mem_closedBall_self (by positivity))
      (show w ∈ Metric.closedBall 0 (2*r) by simpa using hw)
    simpa [hg0] using h
  let G : ℂ → ℂ := fun z => r⁻¹ • g (r • z)
  have hG : ContDiff ℝ 1 G := by
    dsimp [G]
    fun_prop
  have hGsmall : ∀ z : ℂ, ‖z‖ ≤ 2 → ‖G z‖ ≤ δ*‖z‖ := by
    intro z hz
    have hw : ‖r • z‖ ≤ 2*r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      nlinarith
    have h := hgsmall (r • z) hw
    change ‖r⁻¹ • g (r • z)‖ ≤ δ*‖z‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    calc
      r⁻¹*‖g (r • z)‖ ≤ r⁻¹*(δ*‖r • z‖) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hr.le)
      _ = δ*‖z‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        field_simp
  have hGd : ∀ z : ℂ, ‖z‖ ≤ 2 → ‖fderiv ℝ G z‖ ≤ δ := by
    intro z hz
    have hw : ‖r • z‖ ≤ 2*r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      nlinarith
    have h := hDsmall (r • z) hw
    have he : fderiv ℝ G z = fderiv ℝ g (r • z) := by
      have h₁ := (hg.differentiable (by norm_num) (r • z)).hasFDerivAt
      have h₂ := (hasFDerivAt_id (𝕜 := ℝ) z).const_smul r
      have h₃ := (h₁.comp z h₂).const_smul r⁻¹
      have hh := h₃.fderiv
      change fderiv ℝ (r⁻¹ • g ∘ HSMul.hSMul r) z = _
      rw [hh]
      ext v
      simp [hr.ne', inv_smul_smul₀]
    rwa [he]
  let h : ℂ → ℂ := fun z => χ z • G z
  have hh : ContDiff ℝ 1 h := hχ.smul hG
  refine ⟨r,h,hr,hh,?_,?_⟩
  · intro z hz
    have hχz : χ z = 1 := χ.one_of_mem_closedBall (by simpa [χ] using hz)
    simp [h,hχz,G]
  · intro z
    by_cases hz : ‖z‖ ≤ 2
    · have hdf : fderiv ℝ h z = χ z • fderiv ℝ G z +
          (fderiv ℝ χ z).smulRight (G z) := by
        exact ((hχ.differentiable (by norm_num) z).hasFDerivAt.smul
          (hG.differentiable (by norm_num) z).hasFDerivAt).fderiv
      rw [hdf]
      have hχbound : ‖χ z‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_nonneg χ.nonneg]; exact χ.le_one
      calc
        ‖χ z • fderiv ℝ G z + (fderiv ℝ χ z).smulRight (G z)‖
            ≤ ‖χ z • fderiv ℝ G z‖ + ‖(fderiv ℝ χ z).smulRight (G z)‖ := norm_add_le _ _
        _ ≤ δ + C*(δ*2) := by
          rw [norm_smul,ContinuousLinearMap.norm_smulRight_apply]
          refine add_le_add ?_ ?_
          · calc
              ‖χ z‖ * ‖fderiv ℝ G z‖ ≤ 1*‖fderiv ℝ G z‖ := mul_le_mul_of_nonneg_right hχbound (norm_nonneg _)
              _ ≤ δ := by simpa using hGd z hz
          · exact mul_le_mul (hC z) ((hGsmall z hz).trans (mul_le_mul_of_nonneg_left hz hδ.le)) (norm_nonneg _) hC0
        _ = 1/4 := by dsimp [δ]; field_simp
    · have hχz : z ∉ tsupport χ := by
        rw [χ.tsupport_eq]
        simp [χ,Metric.mem_closedBall,dist_zero_right,hz]
      have hfz : fderiv ℝ h z = 0 := by
        refine fderiv_of_notMem_tsupport ℝ ?_
        exact fun hmem => hχz (tsupport_smul_subset_left (⇑χ) G hmem)
      rw [hfz,norm_zero]
      norm_num

/-- For a noncritical holomorphic germ at p, the explicit global extension
    is an affine normalization of id + h with ||Dh|| ≤ 1/4. -/
theorem exists_holomorphic_germ_patch {f : ℂ → ℂ} {p : ℂ}
    (hf : ContDiff ℂ 1 f) (ha : deriv f p ≠ 0) :
    ∃ (r : ℝ) (h : ℂ → ℂ), 0 < r ∧ ContDiff ℝ 1 h ∧
      (∀ z, ‖fderiv ℝ h z‖ ≤ 1/4) ∧
      (∀ z : ℂ, ‖z-p‖ ≤ r →
        f p + (deriv f p * (r : ℂ)) *
          (((z-p)/(r : ℂ)) + h ((z-p)/(r : ℂ))) = f z) := by
  let a := deriv f p
  let g : ℂ → ℂ := fun w => (f (p+w)-f p)/a-w
  have hgc : ContDiff ℂ 1 g := by
    dsimp [g]
    fun_prop
  have hg := hgc.restrict_scalars ℝ
  have hg0 : g 0 = 0 := by simp [g]
  have hfd := hf.differentiable (by norm_num) p
  have hzg : HasDerivAt g 0 0 := by
    have hp : HasDerivAt f a (p + id (0 : ℂ)) := by simpa [a] using hfd.hasDerivAt
    have hh := (((hp.comp 0 ((hasDerivAt_id 0).const_add p)).sub_const (f p)).div_const a).sub (hasDerivAt_id 0)
    convert hh using 1
    · ext w; rfl
    · dsimp [a]
      rw [mul_one,div_self ha,sub_self]
  have hg' : fderiv ℝ g 0 = 0 := by
    rw [(hzg.hasFDerivAt.restrictScalars ℝ).fderiv]
    ext w
    simp
  obtain ⟨r,h,hr,hh,hEq,hD⟩ := exists_rescaled_small_extension hg hg0 hg'
  refine ⟨r,h,hr,hh,hD,?_⟩
  intro z hz
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  let w := (z-p)/(r : ℂ)
  have hw : ‖w‖ ≤ 1 := by
    dsimp [w]
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,div_le_iff₀ hr]
    simpa using hz
  have hPw : r • w = z-p := by
    change (r : ℂ)*((z-p)/(r : ℂ)) = _
    field_simp
  change f p + (a*(r : ℂ))*(w+h w) = f z
  rw [hEq w hw, hPw]
  change f p + (a*(r : ℂ))*(w+ (↑r⁻¹ : ℂ)*g (z-p)) = f z
  have he : f (p+(z-p)) = f z := by congr 1; ring
  dsimp [g,w]
  rw [he]
  push_cast
  field_simp [show a ≠ 0 from ha]
  <;> ring

end GeneralMultibrot.SmoothLocalPatch

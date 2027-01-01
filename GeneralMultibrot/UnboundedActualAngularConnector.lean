/-
Private GeneralMultibrot research development.
The actual parameter Böttcher equipotential connector: angular-gap
versus height estimate, uniform in degree. No ray landing continuity
or dynamical passage estimate is assumed.
-/
module
public import GeneralMultibrot.UnboundedChartDistortion
public import GeneralMultibrot.ActualParameterRaySectors
public import GeneralMultibrot.ActualCutPointShortSemicircle
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Inverse.Function

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualAngularConnector
open UnboundedChartDistortion GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.ActualCutPointShortSemicircle GeneralMultibrot.RationalRayLanding
set_option maxHeartbeats 1200000

/-- Quantitative linear small secant upper bound for arbitrary
actual schlicht maps on the central half disk, proved by the
existing upper growth bound, Cauchy's estimate and integration. -/
theorem schlicht_linear_difference_upper :
    ∃ A : ℝ,0<A ∧ ∀ f : ℂ→ℂ,
      AnalyticOnNhd ℂ f (ball (0:ℂ) 1)→InjOn f (ball (0:ℂ) 1)→
      ∀ w∈closedBall (0:ℂ) (1/2),‖f w-f 0‖≤A*‖deriv f 0‖*‖w‖ := by
  let B := Real.exp (((1+(3/4:ℝ))/(1-(3/4:ℝ)))*(1-Real.log (1/4:ℝ)))
  have hB : 0<B := Real.exp_pos _
  let A := 8*B
  have hA : 0<A := by dsimp [A];positivity
  refine ⟨A,hA,?_⟩
  intro f hf hi w hw
  let D := deriv f 0
  have hUpper : ∀ v∈closedBall (0:ℂ) (3/4),‖f v-f 0‖≤B*‖D‖ := by
    intro v hv
    exact (schlicht_difference_upper hf hi (by norm_num : (0:ℝ)≤3/4) (by norm_num) (mem_closedBall_zero_iff.1 hv)).trans_eq (by dsimp [B,D];ring)
  have hDer : ∀ v∈closedBall (0:ℂ) (1/2),‖deriv f v‖≤A*‖D‖ := by
    intro v hv
    have hsub : ball v (1/4)⊆closedBall (0:ℂ) (3/4) := by
      intro z hz
      have hh := norm_add_le (z-v) v
      rw [sub_add_cancel] at hh
      exact mem_closedBall_zero_iff.2 (by linarith [mem_ball_iff_norm.1 hz,mem_closedBall_zero_iff.1 hv])
    have hMap : MapsTo f (ball v (1/4)) (closedBall (f v) (2*B*‖D‖)) := by
      intro z hz
      have hh := norm_sub_le (f z-f 0) (f v-f 0)
      rw [show f z-f 0-(f v-f 0)=f z-f v by ring] at hh
      exact mem_closedBall_iff_norm.2 (by linarith [hUpper z (hsub hz),hUpper v (closedBall_subset_closedBall (by norm_num) hv)])
    exact (Complex.norm_deriv_le_div_of_mapsTo_ball
      (hf.differentiableOn.mono (hsub.trans (closedBall_subset_ball (by norm_num)))) hMap
      (by norm_num : 0<(1/4:ℝ))).trans_eq (by dsimp [A];ring)
  have hDiff : ∀ v∈closedBall (0:ℂ) (1/2),DifferentiableAt ℂ f v := fun v hv=>
    (hf v (closedBall_subset_ball (by norm_num) hv)).differentiableAt
  simpa only [sub_zero] using (convex_closedBall (0:ℂ) (1/2)).norm_image_sub_le_of_norm_deriv_le
    hDiff hDer (mem_closedBall_self (by norm_num)) hw

/-- The actual degree-d parameter equivariant external chart has a
uniform angular-gap/height secant estimate, with distance controlled
by ANY actual point b of M_d. This is the analytic connector
estimate before transfer back to the true multiplier coordinate. -/
theorem actual_parameter_equipotential_connector :
    ∃ C : ℝ,0<C ∧ ∀ (d : ℕ) (hd : 2≤d) (E : ExteriorData d),
      (∀ c,E.chart c=parameterPhi d hd c) →
      ∀ (G θ γ : ℝ),0<G→G≤1→2*Real.pi*|γ-θ|≤G/2→
      ∀ b∈multibrotSet d,
        ‖parameterStrip E (G,γ)-parameterStrip E (G,θ)‖≤
           C*‖parameterStrip E (G,θ)-b‖*|γ-θ|/G := by
  obtain ⟨A,hA,hLin⟩ := schlicht_linear_difference_upper
  let C := 8*Real.pi*A
  have hC : 0<C := by dsimp [C];positivity
  refine ⟨C,hC,?_⟩
  intro d hd E hE G θ γ hG hG1 hgap b hb
  have hExteriorDiff : DifferentiableOn ℂ E.chart E.chart.source := by
    rw [E.source_eq]
    exact (differentiableOn_parameterPhi d hd).congr (fun c _=>hE c)
  have hInvDiff : DifferentiableOn ℂ E.chart.symm E.chart.target :=
    TauCeti.OpenPartialHomeomorph.differentiableOn_symm hExteriorDiff
  let z0 := stripComplex (G,θ)
  let f := fun w : ℂ=>E.chart.symm (Complex.exp (z0+(G:ℂ)*w))
  have hGne : (G:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hG.ne'
  have hExpTarget : ∀ w∈ball (0:ℂ) 1,Complex.exp (z0+(G:ℂ)*w)∈E.chart.target := by
    intro w hw
    rw [E.target_eq,mem_setOf_eq,Complex.norm_exp,Real.one_lt_exp_iff]
    have hre : (z0+(G:ℂ)*w).re=G+G*w.re := by
      rw [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      rfl
    rw [hre]
    have hwRe : -1<w.re := by
      have h := Complex.abs_re_le_norm w
      linarith [neg_le_abs w.re,mem_ball_zero_iff.1 hw]
    nlinarith [mul_pos hG (by linarith : 0<1+w.re)]
  have hfDiff : DifferentiableOn ℂ f (ball (0:ℂ) 1) :=
    hInvDiff.comp (by fun_prop) hExpTarget
  have hf : AnalyticOnNhd ℂ f (ball (0:ℂ) 1) := hfDiff.analyticOnNhd isOpen_ball
  have hfInj : InjOn f (ball (0:ℂ) 1) := by
    intro u hu v hv he
    have hE' : Complex.exp (z0+(G:ℂ)*u)=Complex.exp (z0+(G:ℂ)*v) :=
      E.chart.symm.injOn (hExpTarget u hu) (hExpTarget v hv) he
    rw [Complex.exp_add,Complex.exp_add] at hE'
    have he' := mul_left_cancel₀ (Complex.exp_ne_zero z0) hE'
    have hStrip : ∀ w∈ball (0:ℂ) 1,(G:ℂ)*w∈logStrip := by
      intro w hw
      change |((G:ℂ)*w).im|<Real.pi/2
      rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,abs_mul,abs_of_pos hG]
      have h := (Complex.abs_im_le_norm w).trans_lt (mem_ball_zero_iff.1 hw)
      have hh := mul_lt_mul_of_pos_left h hG
      linarith [Real.pi_gt_three]
    exact mul_left_cancel₀ hGne (exp_injectiveOn_logStrip (hStrip u hu) (hStrip v hv) he')
  have hOutside : ∀ w∈ball (0:ℂ) 1,f w∉multibrotSet d := by
    intro w hw
    have h := E.chart.map_target (hExpTarget w hw)
    rwa [E.source_eq] at h
  have hf0 : f 0=parameterStrip E (G,θ) := by dsimp [f,z0,parameterStrip,stripExp];rw [mul_zero,add_zero]
  have hKoebe := KoebeQuarter.quarter hfDiff hfInj
  have hD : ‖deriv f 0‖≤4*‖f 0-b‖ := by
    by_contra! h
    have hb' : b∈ball (f 0) (‖deriv f 0‖/4) := mem_ball_iff_norm.2 (by rw [norm_sub_rev];linarith)
    obtain ⟨w,hw,he⟩ := hKoebe hb'
    exact hOutside w hw (he.symm ▸ hb)
  let u : ℂ := ((2*Real.pi*(γ-θ)/G:ℝ):ℂ)*Complex.I
  have huN : ‖u‖=2*Real.pi*|γ-θ|/G := by
    dsimp [u]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hG,abs_mul,abs_of_pos (by positivity : 0<2*Real.pi),norm_I,mul_one]
  have hu : u∈closedBall (0:ℂ) (1/2) := mem_closedBall_zero_iff.2 (by rw [huN];apply (div_le_iff₀ hG).2;linarith)
  have hfu : f u=parameterStrip E (G,γ) := by
    unfold f parameterStrip stripExp
    congr 2
    apply Complex.ext
    · dsimp [z0,stripComplex,u]
      simp [Complex.mul_re]
    · dsimp [z0,stripComplex,u]
      simp [Complex.mul_im]
      field_simp
      ring
  have h := hLin f hf hfInj u hu
  rw [hfu,hf0] at h
  rw [← hf0]
  calc
    _≤A*‖deriv f 0‖*‖u‖ := by rw [hf0];exact h
    _≤A*(4*‖f 0-b‖)*‖u‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD hA.le) (norm_nonneg _)
    _=C*‖f 0-b‖*|γ-θ|/G := by rw [huN];dsimp [C];ring

end GeneralMultibrot.UnboundedActualAngularConnector

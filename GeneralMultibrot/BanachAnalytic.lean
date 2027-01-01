/- The radius estimate uses the argument of ActualPrimitiveBanachAnalyticLimit
   adapted from the pinned Kurik development. See SOURCES.md. -/
module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

/-!
# From complex Fréchet differentiability to local power series

We use complex Banach spaces as targets, including spaces of tangent vectors. A one-variable theorem only applies
after restriction to a line. Two applications of Schwarz give operator-norm
continuity of the derivative. Cauchy's formula on a line then allows
differentiation in the base point, so a fixed directional derivative is
again complex differentiable. We iterate this construction and use bounds
on smaller balls to obtain a convergent multilinear series. Equality with
the function follows by restricting this series to each complex line.
-/

noncomputable section
open Set Filter Topology Metric
open scoped Nat
namespace GeneralMultibrot.BanachAnalytic
set_option maxHeartbeats 3200000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Schwarz on a small translated ball controls f(y+h)−f(y). Applying it
again to the difference itself gives continuity in operator norm. -/
theorem fd_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    (hU : IsOpen U) {f : E → F} (hf : DifferentiableOn ℂ f U) :
    ContinuousOn (fderiv ℂ f) U := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  have hN : U ∩ (f ⁻¹' ball (f x) 1) ∈ 𝓝 x :=
    inter_mem (hU.mem_nhds hx)
      ((hf.continuousOn.continuousAt (hU.mem_nhds hx)).preimage_mem_nhds (ball_mem_nhds _ one_pos))
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp hN
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hsmall : ∀ y ∈ ball x r, ∀ z ∈ ball y r, z ∈ U ∧ dist (f z) (f x) < 1 := by
    intro y hy z hz
    apply hball
    rw [mem_ball] at hy hz ⊢
    dsimp [r] at hy hz
    linarith [dist_triangle z y x]
  have hsub (y) (hy : y ∈ ball x r) : ball y r ⊆ U := fun z hz => (hsmall y hy z hz).1
  have hx' := mem_ball_self (x:=x) hr
  have hshift (b : E) (hb : b ∈ ball x r) (y) (hy : y ∈ ball x r) :
      dist (f (y + (b-x))) (f y) ≤ 2 / r * dist b x := by
    have hbound : MapsTo f (ball y r) (closedBall (f y) 2) := by
      intro z hz
      rw [mem_closedBall]
      linarith [dist_triangle (f z) (f x) (f y), (hsmall y hy z hz).2,
        (hsmall x hx' y hy).2, dist_comm (f x) (f y)]
    have he : dist (y + (b-x)) y = dist b x := by rw [dist_eq_norm,add_sub_cancel_left,dist_eq_norm]
    exact (Complex.dist_le_div_mul_dist_of_mapsTo_ball (hf.mono (hsub y hy)) hbound
      (show y + (b-x) ∈ ball y r from mem_ball.mpr (he.trans_lt hb))).trans_eq (by rw [he])
  change Tendsto (fderiv ℂ f) (𝓝 x) (𝓝 (fderiv ℂ f x))
  rw [tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun b => (2 * (2 / r * dist b x)) / r) (𝓝 x) (𝓝 0) := by
    simpa using (((continuous_const.mul (continuous_id.dist (continuous_const (y:=x)))).const_mul 2).div_const r).tendsto x
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [ball_mem_nhds x hr] with b hb
  let g : E → F := fun y => f (y + (b-x)) - f y
  have hgd (y) (hy : y ∈ ball x r) :
      HasFDerivAt g (fderiv ℂ f (y + (b-x)) - fderiv ℂ f y) y := by
    have hby : y + (b-x) ∈ ball y r := by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,←dist_eq_norm]; exact hb
    have h1 := (hf.differentiableAt (hU.mem_nhds (hsub y hy hby))).hasFDerivAt
    have h2 := (hf.differentiableAt (hU.mem_nhds (hsub x hx' hy))).hasFDerivAt
    exact (h1.comp y ((hasFDerivAt_id (𝕜:=ℂ) y).add_const (b-x))).sub h2
  have hgd' : DifferentiableOn ℂ g (ball x r) := fun y hy => (hgd y hy).differentiableAt.differentiableWithinAt
  have hg1 (y) (hy : y ∈ ball x r) : ‖g y‖ ≤ 2 / r * dist b x := by
    rw [show g y = f (y + (b-x)) - f y from rfl, ←dist_eq_norm]
    exact hshift b hb y hy
  have hgB : MapsTo g (ball x r) (closedBall (g x) (2 * (2/r*dist b x))) := by
    intro y hy
    rw [mem_closedBall,dist_eq_norm]
    linarith [norm_sub_le (g y) (g x),hg1 y hy,hg1 x hx']
  have h := Complex.norm_fderiv_le_div_of_mapsTo_ball hgd' hgB hr
  rw [(hgd x hx').fderiv,add_sub_cancel] at h
  rw [dist_eq_norm]
  exact h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [CompleteSpace F]

section
open MeasureTheory
open scoped Interval Real

/-- Differentiate a fixed directional derivative via a local Cauchy integral. -/
theorem dir_diff {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : DifferentiableOn ℂ f U) (v : E) :
    DifferentiableOn ℂ (fun x => fderiv ℂ f x v) U := by
  intro x hx
  -- A single contour works for every base point near x, even when v = 0.
  have hshift : Continuous (fun p : E × ℂ => p.1 + p.2 • v) := by fun_prop
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.mp
    (hshift.continuousAt.preimage_mem_nhds
      (hU.mem_nhds (show x + (0 : ℂ) • v ∈ U by simpa using hx)))
  obtain ⟨r, hr, hrW⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hW
  have hmem (y : E) (hy : y ∈ V) (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) :
      y + z • v ∈ U := hVW (a := (y,z)) ⟨hy, hrW hz⟩
  let C := circleMap 0 r
  let k (t : ℝ) := deriv C t * (1 / (C t - 0)^2)
  let G (y : E) (t : ℝ) := k t • f (y + C t • v)
  have hc : Continuous C := continuous_circleMap _ _
  have hk : Continuous k := by
    have hi : Continuous (fun t => (C t - 0)⁻¹) :=
      continuous_circleMap_inv (mem_ball_self hr)
    simp only [k, C, deriv_circleMap, one_div, ← inv_pow]
    exact (hc.mul continuous_const).mul (hi.pow 2)
  have hC (t : ℝ) : C t ∈ closedBall (0 : ℂ) r :=
    sphere_subset_closedBall (circleMap_mem_sphere 0 hr.le t)
  -- The Cauchy formula for the one-variable slice through y.
  have hrep (y : E) (hy : y ∈ V) :
      (∫ t in (0 : ℝ)..2 * π, G y t) = (2 * (π : ℂ) * Complex.I) • fderiv ℂ f y v := by
    let L (z : ℂ) := y + z • v
    have hL (z : ℂ) : HasDerivAt L v z := by
      simpa only [one_smul] using ((hasDerivAt_id' z).smul_const v).const_add y
    have hline : DifferentiableOn ℂ (f ∘ L) (closedBall (0 : ℂ) r) :=
      hf.comp (fun z _ => (hL z).differentiableAt.differentiableWithinAt) (hmem y hy)
    have hyU : y ∈ U := by simpa using hmem y hy 0 (mem_closedBall_self hr.le)
    have hderiv : deriv (f ∘ L) 0 = fderiv ℂ f y v :=
      ((hf.differentiableAt (hU.mem_nhds hyU)).hasFDerivAt.comp_hasDerivAt_of_eq
        0 (hL 0) (by simp [L])).deriv
    simpa only [circleIntegral, Function.comp_apply, hderiv, smul_smul, G, k, C, L] using
      hline.deriv_eq_smul_circleIntegral hr
  -- The partial derivative in the base point is continuous on V times the contour.
  let P (p : E × ℝ) := p.1 + C p.2 • v
  let T : Set ℝ := [[0, 2 * π]]
  have hP : Continuous P := continuous_fst.add ((hc.comp continuous_snd).smul continuous_const)
  have hPU : MapsTo P (V ×ˢ T) U := fun p hp => hmem _ hp.1 _ (hC p.2)
  have hG : ContinuousOn (Function.uncurry G) (V ×ˢ T) :=
    (hk.comp continuous_snd).continuousOn.smul (hf.continuousOn.comp hP.continuousOn hPU)
  have hGd (t : ℝ) (y : E) (hy : y ∈ V) :
      HasFDerivAt (fun w => G w t) (k t • fderiv ℂ f (y + C t • v)) y := by
    have htr : HasFDerivAt (fun w => w + C t • v) (ContinuousLinearMap.id ℂ E) y :=
      (hasFDerivAt_id y).add_const _
    have h₁ := (hf.differentiableAt (hU.mem_nhds (hmem y hy _ (hC t)))).hasFDerivAt
    have hcomp : HasFDerivAt (fun w => f (w + C t • v)) (fderiv ℂ f (y + C t • v)) y := by
      simpa only [ContinuousLinearMap.comp_id, Function.comp_def] using h₁.comp y htr
    exact hcomp.const_smul (k t)
  have hGdC : ContinuousOn
      (fun p : E × ℝ => fderiv ℂ (fun y => G y p.2) p.1) (V ×ˢ T) := by
    refine ((hk.comp continuous_snd).continuousOn.smul
      ((fd_cont hU hf).comp hP.continuousOn hPU)).congr ?_
    exact fun p hp => (hGd p.2 p.1 hp.1).fderiv
  have hI := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (μ := volume) (𝕜 := ℂ) (f := G) (a := 0) (b := 2 * π) hV hG
    (fun t _ y hy => (hGd t y hy).differentiableAt.differentiableWithinAt) hGdC
  have hne : 2 * (π : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  apply DifferentiableAt.differentiableWithinAt
  refine (hI.differentiableAt.const_smul (2 * (π : ℂ) * Complex.I)⁻¹).congr_of_eventuallyEq ?_
  filter_upwards [hV] with y hy
  simp only [Pi.smul_apply, hrep y hy, inv_smul_smul₀ hne]

end

/-- Successively differentiate in the given ordered directions. -/
def directional : (n : ℕ) → (E → F) → E → (Fin n → E) → F
  | 0, f, x, _ => f x
  | n+1, f, x, m => directional n (fun y => fderiv ℂ f y (m 0)) x (Fin.tail m)

/-- Local linearity in the differentiated function, in additive form. -/
theorem directional_eq_add {U : Set E} (hU : IsOpen U) {f g h : E → F}
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (he : EqOn h (f + g) U) {x : E} (hx : x ∈ U) (n : ℕ) (m : Fin n → E) :
    directional n h x m = directional n f x m + directional n g x m := by
  induction n generalizing h f g with
  | zero => exact he hx
  | succ n ih =>
    simp only [directional]
    refine ih (dir_diff hU hf (m 0)) (dir_diff hU hg (m 0)) ?_ _
    intro z hz
    have hN := hU.mem_nhds hz
    have e : fderiv ℂ h z = fderiv ℂ (f + g) z := (he.eventuallyEq_of_mem hN).fderiv_eq
    rw [fderiv_add (hf.differentiableAt hN) (hg.differentiableAt hN)] at e
    exact congrArg (fun T : E →L[ℂ] F => T (m 0)) e

/-- Local linearity in the differentiated function, in scalar form. -/
theorem directional_eq_smul {U : Set E} (hU : IsOpen U) {f h : E → F}
    (hf : DifferentiableOn ℂ f U) (a : ℂ)
    (he : EqOn h (a • f) U) {x : E} (hx : x ∈ U) (n : ℕ) (m : Fin n → E) :
    directional n h x m = a • directional n f x m := by
  induction n generalizing h f with
  | zero => exact he hx
  | succ n ih =>
    simp only [directional]
    refine ih (dir_diff hU hf (m 0)) ?_ _
    intro z hz
    have hN := hU.mem_nhds hz
    have e : fderiv ℂ h z = fderiv ℂ (a • f) z := (he.eventuallyEq_of_mem hN).fderiv_eq
    rw [fderiv_const_smul (hf.differentiableAt hN)] at e
    exact congrArg (fun T : E →L[ℂ] F => T (m 0)) e

/-- Iterated directional derivatives are continuous multilinear maps with a
Cauchy bound, losing radius ε for each differentiation. -/
theorem dir_multilinear {y : E} {δ C : ℝ} {f : E → F}
    (hf : DifferentiableOn ℂ f (ball y δ)) (hC : ∀ z ∈ ball y δ, ‖f z‖ ≤ C)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ) (x : E) (hx : dist x y + k * ε < δ) :
    ∃ p : E [×k]→L[ℂ] F, (∀ m, p m = directional k f x m) ∧ ‖p‖ ≤ C * (2 / ε) ^ k := by
  induction k generalizing δ C f with
  | zero =>
    refine ⟨ContinuousMultilinearMap.uncurry0 ℂ E (f x), fun _ => rfl, ?_⟩
    rw [ContinuousMultilinearMap.uncurry0_norm, pow_zero, mul_one]
    exact hC x (mem_ball.mpr (by simpa using hx))
  | succ k ih =>
    push_cast at hx
    have hx' : dist x y + k * ε < δ - ε := by linarith
    have hxU : x ∈ ball y δ := by
      rw [mem_ball]
      have : 0 ≤ (k : ℝ) * ε := by positivity
      linarith
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x hxU)
    let g : E → E → F := fun v z => fderiv ℂ f z v
    have gd (v : E) : DifferentiableOn ℂ (g v) (ball y δ) := dir_diff isOpen_ball hf v
    have hsub (z : E) (hz : z ∈ ball y (δ - ε)) : ball z ε ⊆ ball y δ := by
      intro w hw
      rw [mem_ball] at hz hw ⊢
      linarith [dist_triangle w z y]
    have hsmall : ball y (δ - ε) ⊆ ball y δ := ball_subset_ball (by linarith)
    have gb (v : E) (z : E) (hz : z ∈ ball y (δ - ε)) :
        ‖g v z‖ ≤ 2 * C / ε * ‖v‖ := by
      have hb := Complex.norm_fderiv_le_div_of_mapsTo_ball (R₂ := 2 * C)
        (hf.mono (hsub z hz)) (fun w hw => by
          rw [mem_closedBall, dist_eq_norm]
          linarith [norm_sub_le (f w) (f z), hC w (hsub z hz hw), hC z (hsmall hz)]) hε
      exact ((fderiv ℂ f z).le_opNorm v).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg v))
    choose p hp hpB using fun v => ih ((gd v).mono hsmall) (gb v) hx'
    let L : E →ₗ[ℂ] (E [×k]→L[ℂ] F) :=
      { toFun := p
        map_add' := by
          intro v w
          ext m
          rw [add_apply, hp, hp, hp]
          refine directional_eq_add isOpen_ball (gd v) (gd w) ?_ hxU k m
          intro z _
          exact map_add (fderiv ℂ f z) v w
        map_smul' := by
          intro a v
          ext m
          rw [smul_apply, hp, hp]
          refine directional_eq_smul isOpen_ball (gd v) a ?_ hxU k m
          intro z _
          exact map_smul (fderiv ℂ f z) a v }
    have hL (v : E) : ‖L v‖ ≤ C * (2 / ε) ^ (k + 1) * ‖v‖ := by
      refine (hpB v).trans_eq ?_
      rw [pow_succ]
      ring
    let T := L.mkContinuous _ hL
    refine ⟨T.uncurryLeft (Ei := fun _ : Fin (k + 1) => E), ?_, ?_⟩
    · intro m
      exact hp (m 0) (Fin.tail m)
    · rw [ContinuousLinearMap.uncurryLeft_norm]
      exact L.mkContinuous_norm_le (by positivity) hL

theorem dir_diagonal {y : E} {δ : ℝ} {f : E → F}
    (hf : DifferentiableOn ℂ f (ball y δ)) (hδ : 0 < δ) (h : E) (k : ℕ) :
    iteratedDeriv k (fun z : ℂ => f (y + z • h)) 0 =
      directional k f y (fun _ => h) := by
  induction k generalizing f with
  | zero => simp [directional]
  | succ k ih =>
    let L : ℂ → E := fun z => y + z • h
    have hL (z : ℂ) : HasDerivAt L h z := by
      simpa only [L, id_eq, one_smul] using ((hasDerivAt_id z).smul_const h).const_add y
    have hMem : ∀ᶠ z in 𝓝 (0 : ℂ), L z ∈ ball y δ :=
      (hL 0).continuousAt.tendsto.eventually_mem
        (isOpen_ball.mem_nhds (by simpa [L] using mem_ball_self (x := y) hδ))
    have hD : deriv (fun z : ℂ => f (y + z • h)) =ᶠ[𝓝 0]
        (fun z : ℂ => fderiv ℂ f (y + z • h) h) := by
      filter_upwards [hMem] with z hz
      exact ((hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasFDerivAt.comp_hasDerivAt
        z (hL z)).deriv
    rw [iteratedDeriv_succ', (hD.iteratedDeriv k).self_of_nhds, directional]
    exact ih (dir_diff isOpen_ball hf h)

theorem dir_hasSum {y : E} {δ : ℝ} {f : E → F}
    (hf : DifferentiableOn ℂ f (ball y δ)) {h : E} (hh : ‖h‖ < δ) :
    HasSum (fun k : ℕ => ((k ! : ℂ)⁻¹) • directional k f y (fun _ => h)) (f (y + h)) := by
  have hδ := (norm_nonneg h).trans_lt hh
  obtain ⟨r, hr, hrh⟩ : ∃ r : ℝ, 1 < r ∧ r * ‖h‖ < δ := by
    by_cases h0 : h = 0
    · exact ⟨2, by norm_num, by simpa [h0] using hδ⟩
    have hh0 := norm_pos_iff.mpr h0
    obtain ⟨r, hr, hr'⟩ := exists_between ((one_lt_div hh0).mpr hh)
    exact ⟨r, hr, (lt_div_iff₀ hh0).mp hr'⟩
  have hLine : DifferentiableOn ℂ (fun z : ℂ => f (y + z • h)) (ball 0 r) := by
    apply hf.comp (f := fun z : ℂ => y + z • h) (by fun_prop)
    intro z hz
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    exact (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hz).le (norm_nonneg h)).trans_lt hrh
  have h1 : (1 : ℂ) ∈ ball 0 r := mem_ball_zero_iff.mpr (by simpa using hr)
  simpa only [sub_zero, one_pow, one_smul, smul_eq_mul, one_mul, dir_diagonal hf hδ h] using
    Complex.hasSum_taylorSeries_on_ball hLine h1

/-- A Banach-space-valued Fréchet differentiable function on an open set admits a
convergent series of continuous multilinear maps locally. The coefficient and
radius estimates adapt the ones from ActualPrimitiveBanachAnalyticLimit. -/
theorem analytic_of_diff {U : Set E} (hU : IsOpen U) {f : E → F} (hf : DifferentiableOn ℂ f U) :
    AnalyticOnNhd ℂ f U := by
  intro y hy
  obtain ⟨δ,hδ,hB⟩ := Metric.mem_nhds_iff.mp <| inter_mem (hU.mem_nhds hy)
    ((hf.continuousOn.continuousAt (hU.mem_nhds hy)).preimage_mem_nhds (ball_mem_nhds _ (by norm_num : (0:ℝ) < 1)))
  let C := ‖f y‖ + 1
  have hC0 : 0 ≤ C := by unfold C; positivity
  have hC : ∀ z ∈ ball y δ, ‖f z‖ ≤ C := by
    intro z hz
    have h : ‖f z - f y‖ < 1 := by rw [←dist_eq_norm]; exact (hB hz).2
    unfold C
    linarith [norm_le_norm_sub_add (f z) (f y)]
  have hD : DifferentiableOn ℂ f (ball y δ) := hf.mono (fun _ h => (hB h).1)
  let K := 4 * Real.exp 1 / δ
  have hK : 0 < K := by unfold K; positivity
  have hKδ : K⁻¹ ≤ δ := by
    rw [show K = 4 * Real.exp 1 / δ from rfl, inv_div, div_le_iff₀ (by positivity)]
    nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have hcoef (k : ℕ) : ∃ p : E [×k]→L[ℂ] F,
      (∀ m, p m = ((k ! : ℂ)⁻¹) • directional k f y m) ∧ ‖p‖ ≤ C * K ^ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain ⟨p,hp,hb⟩ := dir_multilinear hD hC hδ 0 y (by simpa)
      exact ⟨p,fun m => by simpa using hp m, by simpa using hb⟩
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    obtain ⟨p,hp,hb⟩ := dir_multilinear hD hC (ε := δ / (2 * k)) (by positivity) k y (by
      rw [dist_self,zero_add,show (k : ℝ) * (δ / (2 * k)) = δ / 2 by field_simp]
      linarith)
    refine ⟨(k ! : ℂ)⁻¹ • p, fun m => by rw [smul_apply, hp], ?_⟩
    have he := Real.pow_div_factorial_le_exp (k : ℝ) hk'.le k
    have hkf : 0 < (k ! : ℝ) := by exact_mod_cast k.factorial_pos
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    calc
      _ ≤ (k ! : ℝ)⁻¹ * (C * (2 / (δ / (2 * k))) ^ k) := by gcongr
      _ = C * (4 / δ) ^ k * ((k : ℝ) ^ k / k !) := by
        rw [show (2 : ℝ) / (δ / (2 * k)) = 4 / δ * k by field_simp; ring, mul_pow]; ring
      _ ≤ C * (4 / δ) ^ k * Real.exp k := by gcongr
      _ = C * K ^ k := by
        unfold K
        rw [show 4 * Real.exp 1 / δ = 4 / δ * Real.exp 1 by ring, mul_pow, ← Real.exp_natCast_mul, mul_one]; ring
  choose p hval hnorm using hcoef
  let ρ : NNReal := ⟨K⁻¹, (inv_pos.mpr hK).le⟩
  have hρ : (ρ:ℝ) = K⁻¹ := rfl
  have hρ0 : 0 < ρ := by rw [← NNReal.coe_pos,hρ]; exact inv_pos.mpr hK
  have hrad : (ρ : ENNReal) ≤ FormalMultilinearSeries.radius p := by
    refine FormalMultilinearSeries.le_radius_of_bound p C fun k => ?_
    have h1 := mul_le_mul_of_nonneg_right (hnorm k) (show (0 : ℝ) ≤ K⁻¹ ^ k by positivity)
    rw [hρ]; rwa [mul_assoc, ← mul_pow, mul_inv_cancel₀ hK.ne', one_pow, mul_one] at h1
  refine ⟨p, _, hrad, ENNReal.coe_pos.2 hρ0, fun {h} hh => ?_⟩
  rw [mem_eball_zero_iff, eNorm_eq_nnNorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, hρ] at hh
  have hh' : ‖h‖ < δ := lt_of_lt_of_le hh hKδ
  simpa only [hval] using dir_hasSum hD hh'

end GeneralMultibrot.BanachAnalytic

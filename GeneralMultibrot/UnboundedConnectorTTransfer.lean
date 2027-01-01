/-
Private GeneralMultibrot research development.
Transfer of the actual Böttcher angular connector to the true
root-near reciprocal logarithm coordinate, with the full q²
cancellation proved.
-/
module
public import GeneralMultibrot.UnboundedActualAngularConnector
public import GeneralMultibrot.UnboundedHardStripCrossing

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedConnectorTTransfer
open UnboundedParameterChart UnboundedHardStripCrossing UnboundedActualAngularConnector
set_option maxHeartbeats 1600000

/-- Lipschitz principal logarithm on the central closed half disk. -/
theorem log_halfDisk_lipschitz {x y : ℂ}
    (hx : x∈closedBall (1:ℂ) (1/2)) (hy : y∈closedBall (1:ℂ) (1/2)) :
    ‖Complex.log x-Complex.log y‖≤2*‖x-y‖ := by
  have hreg : ∀ w∈closedBall (1:ℂ) (1/2),w∈Complex.slitPlane :=
    fun w hw=>(log_regular_about_one le_rfl hw).1
  have hDiff : ∀ w∈closedBall (1:ℂ) (1/2),DifferentiableAt ℂ Complex.log w :=
    fun w hw=>(Complex.hasDerivAt_log (hreg w hw)).differentiableAt
  have hDer : ∀ w∈closedBall (1:ℂ) (1/2),‖deriv Complex.log w‖≤2 := by
    intro w hw
    rw [(Complex.hasDerivAt_log (hreg w hw)).deriv,norm_inv]
    have h := norm_sub_norm_le (1:ℂ) w
    rw [norm_one,norm_sub_rev] at h
    have hw1 : (1/2:ℝ)≤‖w‖ := by linarith [mem_closedBall_iff_norm.1 hw]
    exact (inv_anti₀ (by norm_num : 0<(1/2:ℝ)) hw1).trans_eq (by norm_num)
  exact (convex_closedBall (1:ℂ) (1/2)).norm_image_sub_le_of_norm_deriv_le
    hDiff hDer hy hx

/-- The difference of two reciprocal logarithm coordinates. -/
theorem norm_T_sub {u v : ℂ} (hu : u≠0) (hv : v≠0) :
    ‖T u-T v‖=2*Real.pi*‖u-v‖/(‖u‖*‖v‖) := by
  have he : T u-T v= -(2*(Real.pi:ℂ)*Complex.I)*(u-v)/(u*v) := by
    unfold T
    field_simp
    ring
  rw [he,norm_div,norm_mul,norm_neg,norm_mul,norm_mul,norm_mul,
    Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,norm_I,mul_one]

/-- Uniform true-multiplier transfer of a nearby physical parameter.
A physical O(S Δ/q²) difference at |T₀|≈q causes O(Δ) difference
in reciprocal-log coordinate. This constructs the genuine branch
using Koebe at μ₀ and quantitative inverse distortion; no
continuation of a root of a resultant is substituted. -/
theorem true_chart_connector_transfer {l t A : ℝ}
    (hl : 0<l) (ht : 0<t) (htHalf : t≤1/2) (hA : 0<A) :
    ∃ K B : ℝ,0<K ∧ 0<B ∧
      ∀ (q : ℕ),K<(q:ℝ)→∀ S : ℝ,0<S→∀ P : ℂ→ℂ,
      AnalyticOnNhd ℂ P (ball (1:ℂ) t) →
      InjOn P (closedBall (1:ℂ) t) →
      (∀ w∈closedBall (1:ℂ) t,‖deriv P w‖≥l*S) →
      (∀ x∈closedBall (1:ℂ) t,∀ y∈closedBall (1:ℂ) t,
        l*S*‖x-y‖≤‖P x-P y‖) →
      ∀ T₀ : ℂ,(q:ℝ)/2≤‖T₀‖→‖T₀‖≤2*(q:ℝ)→
      ∀ a : ℂ,∀ δ : ℝ,0≤δ→δ≤1→
        ‖a-P (Complex.exp (T T₀))‖≤A*S*δ/(q:ℝ)^2 →
      ∃ T₁ : ℂ,T₁≠0 ∧ a=P (Complex.exp (T T₁)) ∧ ‖T₁-T₀‖≤B*δ := by
  let K := 32*Real.pi/t+16*Real.pi+8*A/(l*t)+4*A/(l*Real.pi)+2
  let B := 8*A/(l*Real.pi)
  have hK : 0<K := by dsimp [K];positivity
  have hB : 0<B := by dsimp [B];positivity
  refine ⟨K,B,hK,hB,?_⟩
  intro q hq S hS P hP hInj hD hSec T₀ hTlow hTup a δ hδ hδ1 ha
  have hqR : 0<(q:ℝ) := hK.trans hq
  have hKT : 0<32*Real.pi/t := by positivity
  have hKA : 0<8*A/(l*t) := by positivity
  have hKL : 0<4*A/(l*Real.pi) := by positivity
  have hqT : 32*Real.pi/t<(q:ℝ) := by dsimp [K] at hq;linarith [Real.pi_pos]
  have hqπ : 16*Real.pi<(q:ℝ) := by dsimp [K] at hq;linarith
  have hqA : 8*A/(l*t)<(q:ℝ) := by dsimp [K] at hq;linarith [Real.pi_pos]
  have hqL : 4*A/(l*Real.pi)<(q:ℝ) := by dsimp [K] at hq;linarith [Real.pi_pos]
  have hq1 : 1≤(q:ℝ) := by dsimp [K] at hq;linarith [Real.pi_pos]
  have hq2 : (q:ℝ)≤(q:ℝ)^2 := by nlinarith
  have hTn : 0<‖T₀‖ := (by positivity : 0<(q:ℝ)/2).trans_le hTlow
  have hTne : T₀≠0 := norm_pos_iff.1 hTn
  let v₀ := T T₀
  let μ₀ := Complex.exp v₀
  have hvN : ‖v₀‖=2*Real.pi/‖T₀‖ := T_norm
  have hvLow : Real.pi/(q:ℝ)≤‖v₀‖ := by
    rw [hvN]
    exact (show Real.pi/(q:ℝ)=2*Real.pi/(2*(q:ℝ)) by ring) ▸
      div_le_div_of_nonneg_left (by positivity) hTn hTup
  have hvUp : ‖v₀‖≤4*Real.pi/(q:ℝ) := by
    rw [hvN]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity : 0<(q:ℝ)/2) hTlow).trans_eq (by ring)
  have hvT : ‖v₀‖<t/8 := hvUp.trans_lt ((div_lt_iff₀ hqR).2 (by
    have h := (div_lt_iff₀ ht).1 hqT
    nlinarith only [h]))
  have hv1 : ‖v₀‖<1/4 := hvUp.trans_lt ((div_lt_iff₀ hqR).2 (by linarith))
  have hμ₀ : ‖μ₀-1‖<t/4 :=
    (Complex.norm_exp_sub_one_le (hv1.le.trans (by norm_num))).trans_lt (by linarith)
  have hμ₀t : μ₀∈closedBall (1:ℂ) t := mem_closedBall_iff_norm.2 (by linarith)
  have hsmallDisk : ball μ₀ (t/2)⊆ball (1:ℂ) t := by
    intro w hw
    have h := norm_add_le (w-μ₀) (μ₀-1)
    rw [sub_add_sub_cancel] at h
    exact mem_ball_iff_norm.2 (by linarith [mem_ball_iff_norm.1 hw])
  have hquarter := KoebeQuarter.quarter' (half_pos ht) (hP.differentiableOn.mono hsmallDisk)
    (hInj.mono (hsmallDisk.trans ball_subset_closedBall))
  have haNear : a∈ball (P μ₀) ((t/2)*‖deriv P μ₀‖/4) := by
    apply mem_ball_iff_norm.2
    have hScale : 8*A<(q:ℝ)*(l*t) := (div_lt_iff₀ (mul_pos hl ht)).1 hqA
    calc
      _≤A*S*δ/(q:ℝ)^2 := ha
      _≤A*S/(q:ℝ)^2 := div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) hδ1) (sq_nonneg _)
      _≤A*S/(q:ℝ) := div_le_div_of_nonneg_left (by positivity) hqR hq2
      _<(t/2)*(l*S)/4 := by
        apply (div_lt_iff₀ hqR).2
        nlinarith [mul_pos hS (sub_pos.2 hScale)]
      _≤_ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hD μ₀ hμ₀t) (half_pos ht).le) (by norm_num)
  obtain ⟨μ₁,hμ₁,hμ₁a⟩ := hquarter haNear
  have hμ₁t : μ₁∈closedBall (1:ℂ) t := ball_subset_closedBall (hsmallDisk hμ₁)
  have hLSec := hSec μ₁ hμ₁t μ₀ hμ₀t
  rw [hμ₁a] at hLSec
  have hμDist : ‖μ₁-μ₀‖≤(A/l)*δ/(q:ℝ)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hqR)).2
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hl).2
    have h := (le_div_iff₀ (sq_pos_of_pos hqR)).1 (hLSec.trans ha)
    refine le_of_mul_le_mul_right ?_ hS
    convert h using 1 <;> ring
  have hμ₀half : μ₀∈closedBall (1:ℂ) (1/2) := closedBall_subset_closedBall htHalf hμ₀t
  have hμ₁half : μ₁∈closedBall (1:ℂ) (1/2) := closedBall_subset_closedBall htHalf hμ₁t
  have hlog0 : Complex.log μ₀=v₀ := Complex.log_exp
    (by have h := Complex.abs_im_le_norm v₀; linarith [Real.pi_gt_three,neg_le_abs v₀.im])
    (by have h := Complex.abs_im_le_norm v₀;linarith [Real.pi_gt_three,le_abs_self v₀.im])
  let v₁ := Complex.log μ₁
  have hvDist : ‖v₁-v₀‖≤2*(A/l)*δ/(q:ℝ)^2 := by
    have h := log_halfDisk_lipschitz hμ₁half hμ₀half
    rw [hlog0] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hμDist (by norm_num)).trans_eq (by ring))
  have hvOne : Real.pi/(2*(q:ℝ))≤‖v₁‖ := by
    have hh := norm_sub_norm_le v₀ v₁
    rw [norm_sub_rev] at hh
    have hDsmall : 2*(A/l)*δ/(q:ℝ)^2≤Real.pi/(2*(q:ℝ)) := by
      have h := (div_lt_iff₀ (mul_pos hl Real.pi_pos)).1 hqL
      have hdA : 2*(A/l)*δ≤2*(A/l) := mul_le_of_le_one_right (by positivity) hδ1
      have h' : 2*(A/l)≤Real.pi*(q:ℝ)/2 := by
        rw [show 2*(A/l)=2*A/l by ring]
        apply (div_le_iff₀ hl).2
        nlinarith only [h]
      calc
        _≤2*(A/l)/(q:ℝ)^2 := div_le_div_of_nonneg_right hdA (sq_nonneg _)
        _≤(Real.pi*(q:ℝ)/2)/(q:ℝ)^2 := div_le_div_of_nonneg_right h' (sq_nonneg _)
        _=Real.pi/(2*(q:ℝ)) := by field_simp <;> ring
    have h := hvDist.trans hDsmall
    have hEq : Real.pi/(q:ℝ)=2*(Real.pi/(2*(q:ℝ))) := by ring
    rw [hEq] at hvLow
    linarith only [hh,h,hvLow]
  have hv₁pos : 0<‖v₁‖ := (by positivity : 0<Real.pi/(2*(q:ℝ))).trans_le hvOne
  have hv₁ne : v₁≠0 := norm_pos_iff.1 hv₁pos
  have hv₀ne : v₀≠0 := norm_pos_iff.1 ((by positivity : 0<Real.pi/(q:ℝ)).trans_le hvLow)
  let T₁ := T v₁
  have hT₁ : T₁≠0 := by
    unfold T₁ T
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero) hv₁ne
  have he : a=P (Complex.exp (T T₁)) := by
    unfold T₁
    rw [T_twice hv₁ne,show v₁=Complex.log μ₁ from rfl,Complex.exp_log (log_regular_about_one le_rfl hμ₁half).2.1,hμ₁a]
  refine ⟨T₁,hT₁,he,?_⟩
  have hden : Real.pi/(2*(q:ℝ))*(Real.pi/(q:ℝ))≤‖v₁‖*‖v₀‖ :=
    mul_le_mul hvOne hvLow (by positivity) hv₁pos.le
  unfold T₁
  rw [← T_twice hTne,norm_T_sub hv₁ne hv₀ne]
  calc
    _≤2*Real.pi*(2*(A/l)*δ/(q:ℝ)^2)/(‖v₁‖*‖v₀‖) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvDist (by positivity)) (by positivity)
    _≤2*Real.pi*(2*(A/l)*δ/(q:ℝ)^2)/(Real.pi/(2*(q:ℝ))*(Real.pi/(q:ℝ))) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _=B*δ := by dsimp [B];field_simp <;> ring

end GeneralMultibrot.UnboundedConnectorTTransfer

/-
Private GeneralMultibrot research development.
Adapted from Kaarel Kurik MLC/Center.lean height/cusp portion,
pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296 (Apache-2.0).
Exact degree-d cusp rescaling; τ(0)=d/(d−1) h₁(0), not 2 h₁(0).
-/
module
public import GeneralMultibrot.UnboundedCenterGeometry

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
namespace GeneralMultibrot.UnboundedCenterGeometry
open UnboundedCenterPick
open UnboundedCuspTheory (CuspDegree)
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Deg : CuspDegree]

/-- Exact analytic physical cusp-lift data for the based-disk model. -/
structure CuspData {C : ℝ} (D : Data C) where
  h₁ : ℤ→ℂ→ℂ
  h₁_diff : ∀ i,DifferentiableOn ℂ (h₁ i) (ball 0 1)
  h₁_im : ∀ i z,‖z‖<1→0≤(h₁ i z).im
  I_cay : ∀ i z,0<z.im→D.I i (D.k*D.nm) (cay (D.η i) (D.y i) z)=
    cay (D.η i) (D.y i) (z/(Deg.d:ℂ)+h₁ i (Complex.exp (((2*Real.pi/(Deg.d:ℝ)):ℂ)*Complex.I*z)))
  τ : ℤ→ℂ→ℂ
  τ_diff : ∀ i,DifferentiableOn ℂ (τ i) (ball 0 1)
  τ_im : ∀ i z,‖z‖<1→0≤(τ i z).im
  τ_step : ∀ i s,0<s→τ i (Complex.exp (-((2*Real.pi/(Deg.d:ℝ))*s:ℝ)))=
    τ i (Complex.exp (-(2*Real.pi*s:ℝ)))/(Deg.d:ℂ)+
      h₁ i (Complex.exp (((2*Real.pi/(Deg.d:ℝ)):ℂ)*Complex.I*(Complex.I*s+τ i (Complex.exp (-(2*Real.pi*s:ℝ))))))
  x_eq : ∀ i,D.x i*(Complex.I*(Real.log 2/(2*Real.pi):ℝ)+τ i (1/2)+Complex.I*D.y i)=
    D.η i*(Complex.I*(Real.log 2/(2*Real.pi):ℝ)+τ i (1/2)-Complex.I*D.y i)

namespace CuspData
variable {C : ℝ} {D : Data C} (H : CuspData D)

lemma s₀_bounds : 1 / 10 ≤ Real.log 2 / (2 * π) ∧ Real.log 2 / (2 * π) ≤ 1 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have h3 := Real.pi_lt_d2
  have h4 := Real.pi_gt_three
  constructor
  · rw [le_div_iff₀ (by positivity)]; linarith
  · rw [div_le_one (by positivity)]; linarith

/-- the half-plane coordinate of `x i` -/
noncomputable def Z (i : ℤ) : ℂ := Complex.I * (Real.log 2 / (2 * π) : ℝ) + H.τ i (1 / 2)

lemma Z_im (i : ℤ) : 1 / 10 ≤ (H.Z i).im := by
  have h1 := H.τ_im i (1 / 2) (by norm_num)
  have h2 := s₀_bounds.1
  simp only [Z, add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]; linarith

lemma Zy_im (i : ℤ) : 1 / 10 ≤ ‖H.Z i + Complex.I * D.y i‖ := by
  refine le_trans ?_ ((le_abs_self _).trans (abs_im_le_norm _))
  simp only [add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]; linarith [H.Z_im i, D.y_pos i]

lemma dist_x (i : ℤ) : ‖D.η i - D.x i‖ * ‖H.Z i + Complex.I * D.y i‖ = 2 * D.y i := by
  have h := H.x_eq i
  rw [← norm_mul]
  have : (D.η i - D.x i) * (H.Z i + Complex.I * D.y i) = D.η i * (2 * Complex.I * D.y i) := by
    rw [Z]; linear_combination -h
  rw [this, norm_mul, D.norm_η, norm_mul, norm_mul, norm_I, norm_real, Real.norm_of_nonneg (D.y_pos i).le, Complex.norm_two]; ring

lemma deficit_x (i : ℤ) : (1 - ‖D.x i‖ ^ 2) * ‖H.Z i + Complex.I * D.y i‖ ^ 2 = 4 * D.y i * (H.Z i).im := by
  have h : ‖D.x i‖ ^ 2 * ‖H.Z i + Complex.I * D.y i‖ ^ 2 = ‖H.Z i - Complex.I * D.y i‖ ^ 2 := by
    rw [← mul_pow, ← norm_mul]
    have : D.x i * (H.Z i + Complex.I * D.y i) = D.η i * (H.Z i - Complex.I * D.y i) := H.x_eq i
    rw [this, norm_mul, D.norm_η, one_mul]
  rw [sub_mul, h, one_mul]
  simp only [Complex.sq_norm, normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]; ring

include H in
/-- the cusp height of the origin, from the height at internal modulus `1/2` (proof of Lemma 6.1(d)) -/
lemma height (i : ℤ) : 1 / (20 * UnboundedCenterPick.E (D.x i)) ≤ D.y i := by
  have h1 := H.dist_x i
  have h2 := H.Zy_im i
  have h3 : 1 - ‖D.x i‖ ≤ ‖D.η i - D.x i‖ := by have := norm_sub_norm_le (D.η i) (D.x i); rwa [D.norm_η] at this
  have h4 := D.norm_x i
  have h5 : ‖D.η i - D.x i‖ ≤ 20 * D.y i := by nlinarith [norm_nonneg (D.η i - D.x i)]
  have h6 : 1 ≤ UnboundedCenterPick.E (D.x i) * (1 - ‖D.x i‖) := by
    rw [UnboundedCenterPick.E, div_mul_cancel₀ _ (by linarith)]; linarith [norm_nonneg (D.x i)]
  have h7 := UnboundedCenterPick.E_pos h4
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Harnack for functions with nonnegative imaginary part -/
lemma harnack_im {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (hi : ∀ z : ℂ, ‖z‖ < 1 → 0 ≤ (f z).im) {δ : ℝ} (hδ : 0 < δ)
    {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) : ‖f u‖ ≤ (‖f v‖ + δ) * (2 / (1 - ‖φ v u‖)) + δ := by
  have h := (UnboundedCenterPick.harnack (h := fun z => -Complex.I * f z + δ) ((hf.const_mul _).add_const _) (fun z hz => by
    have := hi z hz
    simp only [add_re, mul_re, neg_re, neg_im, I_re, I_im, ofReal_re]; linarith) hu hv).2
  have h1 : ‖f u‖ ≤ ‖-Complex.I * f u + δ‖ + δ := by
    have e : -Complex.I * f u = (-Complex.I * f u + δ) - δ := by ring
    calc ‖f u‖ = ‖-Complex.I * f u‖ := by rw [norm_mul, norm_neg, norm_I, one_mul]
      _ ≤ _ := by rw [e]; refine (norm_sub_le _ _).trans ?_; rw [norm_real, Real.norm_of_nonneg hδ.le]; simp
  have h2 : ‖-Complex.I * f v + δ‖ ≤ ‖f v‖ + δ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_neg, norm_I, one_mul, norm_real, Real.norm_of_nonneg hδ.le]
  have h3 := φ_lt hv hu
  have h4 : 0 ≤ 2 / (1 - ‖φ v u‖) := div_nonneg two_pos.le (by linarith)
  linarith [mul_le_mul_of_nonneg_right h2 h4]


lemma h₁_fix (i : ℤ) :
    H.h₁ i (Complex.exp (-((2*Real.pi/(Deg.d:ℝ))*D.y i:ℝ)))=
      Complex.I*D.y i*(1-1/(Deg.d:ℂ)) := by
  have hy := D.y_pos i
  have h1 := H.I_cay i (Complex.I*D.y i) (by simpa using hy)
  have hη : D.η i≠0 := norm_ne_zero_iff.1 (by rw [D.norm_η];norm_num)
  have h2 : cay (D.η i) (D.y i) (Complex.I*D.y i)=0 := by simp [cay]
  rw [h2,D.zero,cay] at h1
  have e : Complex.exp (((2*Real.pi/(Deg.d:ℝ)):ℂ)*Complex.I*(Complex.I*D.y i))=
      Complex.exp (-((2*Real.pi/(Deg.d:ℝ))*D.y i:ℝ)) := by
    congr 1
    push_cast
    linear_combination ((2*Real.pi/(Deg.d:ℝ))*D.y i:ℂ)*I_sq
  rw [e] at h1
  let q : ℝ := 2*Real.pi/(Deg.d:ℝ)
  have hq : 0<q := div_pos (by positivity) (Nat.cast_pos.2 (by have := Deg.hd;omega))
  have h3 : ‖Complex.exp (-(q*D.y i:ℝ))‖<1 := by rw [norm_exp];simpa using mul_pos hq hy
  have h4 := H.h₁_im i _ h3
  rcases mul_eq_zero.1 h1.symm with h|h
  · exact False.elim (hη h)
  · rcases div_eq_zero_iff.1 h with h|h
    · linear_combination h
    · exfalso
      have he := congrArg im h
      simp only [add_im,mul_im,I_re,I_im,ofReal_re,ofReal_im,zero_im,Complex.div_natCast_im] at he
      change 0≤(H.h₁ i (Complex.exp (-((2*Real.pi/(Deg.d:ℝ))*D.y i:ℝ)))).im at h4
      simp only [zero_mul,one_mul,zero_add] at he
      linarith only [he,h4,hy,show 0≤D.y i/(Deg.d:ℝ) by positivity]

lemma tau_zero (i : ℤ) :
    H.τ i 0=H.τ i 0/(Deg.d:ℂ)+H.h₁ i 0 := by
  have hτ : ContinuousAt (H.τ i) 0 := ((H.τ_diff i).differentiableAt (ball_mem_nhds _ one_pos)).continuousAt
  have hh : ContinuousAt (H.h₁ i) 0 := ((H.h₁_diff i).differentiableAt (ball_mem_nhds _ one_pos)).continuousAt
  have h0 : ∀ a : ℝ,0<a→Tendsto (fun s : ℝ=>Complex.exp (-(a*s:ℝ))) atTop (𝓝 0) := fun a ha=>by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have ht : Tendsto (fun s : ℝ=>Real.exp (-(a*s))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)
    refine ht.congr fun s=>?_
    rw [norm_exp];simp
  let q : ℝ := 2*Real.pi/(Deg.d:ℝ)
  have hq : 0<q := div_pos (by positivity) (Nat.cast_pos.2 (by have := Deg.hd;omega))
  have h1 := hτ.tendsto.comp (h0 q hq)
  have h2 := hτ.tendsto.comp (h0 (2*Real.pi) (by positivity))
  have h3 : Tendsto (fun s : ℝ=>Complex.exp ((q:ℂ)*Complex.I*(Complex.I*s+H.τ i (Complex.exp (-(2*Real.pi*s:ℝ)))))) atTop (𝓝 0) := by
    have h4 : Tendsto (fun s : ℝ=>Complex.exp (-(q*s:ℝ))*Complex.exp ((q:ℂ)*Complex.I*H.τ i (Complex.exp (-(2*Real.pi*s:ℝ))))) atTop
      (𝓝 (0*Complex.exp ((q:ℂ)*Complex.I*H.τ i 0))) :=
      (h0 q hq).mul ((continuous_exp.tendsto _).comp (h2.const_mul _))
    rw [zero_mul] at h4
    refine h4.congr fun s=>?_
    rw [←Complex.exp_add]
    congr 1
    push_cast
    linear_combination -(q*s:ℂ)*I_sq
  have h5 := (h2.div_const (Deg.d:ℂ)).add (hh.tendsto.comp h3)
  exact tendsto_nhds_unique (h1.congr' (by
    filter_upwards [eventually_gt_atTop 0] with s hs
    simpa [q,Function.comp_apply,ofReal_div,ofReal_mul] using H.τ_step i s hs)) h5

lemma tau_zero_norm (i : ℤ) : ‖H.τ i 0‖≤2*‖H.h₁ i 0‖ := by
  have hdN : 2≤Deg.d := Deg.hd
  have hd : 2≤(Deg.d:ℝ) := by exact_mod_cast hdN
  have he : (1-1/(Deg.d:ℂ))*H.τ i 0=H.h₁ i 0 := by
    have h := H.tau_zero i
    linear_combination h
  have ht := congrArg norm he
  rw [norm_mul,←ofReal_natCast,←ofReal_one,←ofReal_div,←ofReal_sub,norm_real,Real.norm_of_nonneg (by rw [sub_nonneg,div_le_one (by positivity)];linarith)] at ht
  have hp : 1/2≤1-1/(Deg.d:ℝ) := by have h := one_div_le_one_div_of_le (by norm_num) hd;linarith
  nlinarith only [ht,mul_le_mul_of_nonneg_right hp (norm_nonneg (H.τ i 0))]

/-- The center arm at internal modulus 1/2 has uniformly bounded
half-plane coordinate once its cusp height has a uniform upper bound.
The constant depends only on d. -/
lemma Z_bound (i : ℤ) {Y : ℝ} (hY : D.y i≤Y) : ‖H.Z i‖≤(256*(Deg.d:ℝ))*(1+Y) := by
  have hy := D.y_pos i
  have hY0 : 0<Y := hy.trans_le hY
  have hd : 2≤(Deg.d:ℝ) := by exact_mod_cast Deg.hd
  let q : ℝ := 2*Real.pi/(Deg.d:ℝ)
  have hq : 0<q := div_pos (by positivity) (Nat.cast_pos.2 (by have := Deg.hd;omega))
  let v : ℂ := Complex.exp (-(q*D.y i:ℝ))
  have hvn : ‖v‖=Real.exp (-(q*D.y i)) := by unfold v;rw [norm_exp];simp
  have hv1 : ‖v‖<1 := by rw [hvn];exact Real.exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos hq hy))
  have h1 := harnack_im (H.h₁_diff i) (H.h₁_im i) hy (u:=0) (v:=v) (by simp) hv1
  have h2 : ‖φ v 0‖=‖v‖ := by simp [φ]
  have h3 : ‖H.h₁ i v‖≤D.y i := by
    unfold v q
    rw [H.h₁_fix,norm_mul,norm_mul,norm_I,one_mul,norm_real,Real.norm_of_nonneg hy.le,
      ←ofReal_natCast,←ofReal_one,←ofReal_div,←ofReal_sub,norm_real,Real.norm_of_nonneg (by rw [sub_nonneg,div_le_one (by positivity)];linarith)]
    exact mul_le_of_le_one_right hy.le (by linarith [show 0≤1/(Deg.d:ℝ) by positivity])
  have hqlo : 1/(Deg.d:ℝ)≤q := by unfold q;gcongr;linarith [Real.pi_gt_three]
  have hqhi : q≤7 := by unfold q;rw [div_le_iff₀ (by positivity)];nlinarith [Real.pi_lt_four]
  have hden : D.y i/((Deg.d:ℝ)*(1+7*Y))≤1-‖v‖ := by
    have hExp : ‖v‖≤1/(1+q*D.y i) := by
      rw [hvn,Real.exp_neg,←one_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp (q*D.y i)])
    have hSmall : D.y i/((Deg.d:ℝ)*(1+7*Y))≤q*D.y i/(1+q*D.y i) := by
      rw [show D.y i/((Deg.d:ℝ)*(1+7*Y))=(1/(Deg.d:ℝ)*D.y i)/(1+7*Y) by field_simp]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hqlo hy.le) (by positivity)
        (by have h := mul_le_mul hqhi hY hy.le (by positivity : 0≤(7:ℝ));linarith)
    have he : 1-1/(1+q*D.y i)=q*D.y i/(1+q*D.y i) := by field_simp;ring
    linarith
  rw [h2] at h1
  have hB : ‖H.h₁ i 0‖≤4*(Deg.d:ℝ)*(1+7*Y)+Y := by
    refine h1.trans ?_
    have hp : 0<D.y i/((Deg.d:ℝ)*(1+7*Y)) := by positivity
    have hf : 2/(1-‖v‖)≤2/(D.y i/((Deg.d:ℝ)*(1+7*Y))) :=
      div_le_div_of_nonneg_left two_pos.le hp hden
    have h' := mul_le_mul (show ‖H.h₁ i v‖+D.y i≤2*D.y i by linarith) hf
      (by positivity) (by positivity)
    have he : (2*D.y i)*(2/(D.y i/((Deg.d:ℝ)*(1+7*Y))))=4*(Deg.d:ℝ)*(1+7*Y) := by field_simp;ring
    rw [he] at h'
    linarith
  have h8 := harnack_im (H.τ_diff i) (H.τ_im i) one_pos (u:=1/2) (v:=0) (by norm_num) (by simp)
  have h9 : ‖φ 0 (1/2)‖=1/2 := by simp [φ]
  rw [h9,show (2:ℝ)/(1-1/2)=4 by norm_num] at h8
  have h10 : ‖H.Z i‖≤1+‖H.τ i (1/2)‖ := by
    refine (norm_add_le _ _).trans ?_
    have hh := s₀_bounds
    rw [norm_mul,norm_I,one_mul,norm_real,Real.norm_of_nonneg (by linarith [hh.1])]
    linarith [hh.2]
  nlinarith only [h10,h8,H.tau_zero_norm i,hB,hd,hY0,mul_nonneg (show (0:ℝ)≤Deg.d by positivity) hY0.le]

end CuspData
end GeneralMultibrot.UnboundedCenterGeometry

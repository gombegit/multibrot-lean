/- General-degree Section 9 numerical setup. The dyadic small
parameters are conservative, valid uniformly for every degree d≥2.
Degree-neutral number selection from Kaarel Kurik (Apache-2.0),
MLC/Shorten.lean, pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296. -/
module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section
noncomputable section
open Set Filter Real
namespace GeneralMultibrot.UnboundedShorten
set_option maxHeartbeats 1200000
lemma numbers (C₀ C₈ : ℝ) (hC₈ : 0 < C₈) : ∃ B₀ : ℝ, 2 ≤ B₀ ∧ ∀ (L K : ℝ) (τ : ℕ), 0 < L → 1 ≤ Real.log L → 2 ≤ K →
    B₀ * (Real.log (2 * K) + Real.log L) ≤ τ → ∃ b B : ℝ, 100000 ≤ b ∧ 2 * C₀ ≤ b ∧ b ^ 2 * b ^ 2 ≤ B ∧ (2 : ℝ) ^ τ = B ^ 4 ∧ (2 : ℝ) ^ (-(3 * τ / 4 : ℝ)) = (B ^ 3)⁻¹ ∧
      L ^ C₈ ≤ b ∧ 2 * K ≤ b ∧ (τ : ℝ) ≤ 120 * b ∧ 1 ≤ τ ∧ C₈ * Real.log L ≤ 3 * τ / 4 := by
  have hl2 := Real.log_pos one_lt_two
  have hl2' := Real.log_two_gt_d9
  obtain ⟨b₀, hb₀, hb₁⟩ : ∃ b₀ : ℝ, 100000 ≤ b₀ ∧ 2 * C₀ ≤ b₀ := ⟨max 100000 (2 * C₀), le_max_left _ _, le_max_right _ _⟩
  have hlb : 0 ≤ Real.log b₀ := Real.log_nonneg (by linarith)
  refine ⟨80 / Real.log 2 * (1 + C₈ + Real.log b₀) + 2 * C₈ + 2, by nlinarith [show 0 ≤ 80 / Real.log 2 * (1 + C₈ + Real.log b₀) by positivity], ?_⟩
  intro L K τ hL hlL hK hτ
  have hlK : 0 ≤ Real.log (2 * K) := Real.log_nonneg (by linarith)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Real.log (2 * K) + Real.log L := ⟨_, rfl⟩
  rw [← hQ] at hτ
  have hQ1 : 1 ≤ Q := by linarith
  -- `log b`
  obtain ⟨y, hy⟩ : ∃ y, y = τ / 80 * Real.log 2 := ⟨_, rfl⟩
  have h1 : (1 + C₈ + Real.log b₀) * Q ≤ y := by
    have h2 : 80 / Real.log 2 * (1 + C₈ + Real.log b₀) * Q ≤ τ := by nlinarith
    have h3 : 80 / Real.log 2 * (1 + C₈ + Real.log b₀) * Q = (1 + C₈ + Real.log b₀) * Q / (Real.log 2 / 80) := by field_simp
    rw [h3, div_le_iff₀ (by positivity)] at h2
    rw [hy]; linarith
  have h4 : Q ≤ y := by nlinarith [mul_nonneg hC₈.le (by linarith : 0 ≤ Q), mul_nonneg hlb (by linarith : 0 ≤ Q)]
  have h5 : C₈ * Q ≤ y := by nlinarith [mul_nonneg hlb (by linarith : 0 ≤ Q)]
  have h6 : Real.log b₀ ≤ y := by nlinarith [mul_nonneg hC₈.le (by linarith : 0 ≤ Q), mul_nonneg hlb (by linarith : 0 ≤ Q - 1)]
  have hτ1 : (1 : ℝ) ≤ τ := by nlinarith [show 0 ≤ 80 / Real.log 2 * (1 + C₈ + Real.log b₀) by positivity]
  have hexp : ∀ x : ℝ, (2 : ℝ) ^ x = Real.exp (x * Real.log 2) := fun x => by rw [Real.rpow_def_of_pos two_pos, mul_comm]
  have hpow : ∀ m : ℕ, Real.exp y ^ m = Real.exp (m * y) := fun m => (Real.exp_natCast_mul m y).symm
  have hb0 : 0 < b₀ := by linarith
  have hby : b₀ ≤ Real.exp y := by rw [← Real.log_le_iff_le_exp hb0]; exact h6
  refine ⟨Real.exp y, Real.exp (20 * y), hb₀.trans hby, hb₁.trans hby, ?_, ?_, ?_, ?_, ?_, ?_, by exact_mod_cast hτ1, ?_⟩
  · rw [hpow, ← Real.exp_add, Real.exp_le_exp]; push_cast; linarith [show 0 ≤ y by linarith]
  · rw [← Real.rpow_natCast 2 τ, hexp, ← Real.exp_natCast_mul, hy]; congr 1; push_cast; ring
  · rw [hexp, ← Real.exp_natCast_mul, hy, ← Real.exp_neg]; congr 1; push_cast; ring
  · rw [Real.rpow_def_of_pos hL, Real.exp_le_exp]; nlinarith
  · rw [← Real.log_le_iff_le_exp (by linarith)]; linarith
  · have := Real.add_one_le_exp y
    have h7 : (τ : ℝ) * 0.6931471803 ≤ 80 * y := by rw [hy]; nlinarith
    nlinarith
  · nlinarith [show 0 ≤ 80 / Real.log 2 * (1 + C₈ + Real.log b₀) by positivity, mul_nonneg hC₈.le hlK]

/-- Numerical conditions used by genuine GMap setup. The physical
equipotential is d^(-s), not 2^(-s); all degree-d Green and internal
radius inequalities retain their true degree. -/
theorem general_degree_setup_numbers (C₀ C₈:ℝ)(hC₀:1≤C₀)(hC₈:0<C₈) :
    ∃ B₀:ℝ,2≤B₀ ∧ ∀ (d n:ℕ),2≤d→0<n→∀ (L K:ℝ)(τ:ℕ),
      0<L→1≤Real.log L→2≤K→B₀*(Real.log (2*K)+Real.log L)≤τ→
      ∃ s δ ε₁ ε₂:ℝ,1≤τ ∧ s=((3*τ/4:ℝ)*(n:ℝ)) ∧
      C₈*Real.log L≤s/n ∧ δ=L^C₈*(d:ℝ)^(-s/n) ∧
      0<ε₁ ∧ ε₁≤ε₂ ∧ ε₂≤1/8 ∧ δ≤ε₁^2/4 ∧
      C₀/(d:ℝ)^((τ-1)*n)<(d:ℝ)^(-s) ∧
      C₀/(d:ℝ)^(τ-1)≤2*ε₁ ∧
      96*ε₁*(8*K+4*τ+30)+8*ε₁≤ε₂ ∧
      96*ε₂*(4*τ+14)≤1/2 := by
  obtain ⟨B₀,hB₀,hnum⟩:=numbers C₀ C₈ hC₈
  refine ⟨B₀,hB₀,?_⟩
  intro d n hd hn L K τ hL0 hL1 hK hτ
  obtain ⟨b,B,hb,hbC,hbB,h2τ,h34,hLb,hKb,hτb,hτ1,h8⟩:=hnum L K τ hL0 hL1 hK hτ
  have hn':(0:ℝ)<n:=by exact_mod_cast hn
  have hb0:0<b:=by linarith
  have hb2:100000*b≤b^2:=by rw [sq];exact mul_le_mul_of_nonneg_right hb hb0.le
  have hb3:b^2≤B:=by nlinarith
  have hB1:1≤B:=by linarith
  have hB0:0<B:=by linarith
  let s:ℝ:=3*τ/4*n
  have hsn:s/n=3*τ/4:=by dsimp [s];field_simp
  have hD:(2:ℝ)≤d:=by exact_mod_cast hd
  have hDpos:0<(d:ℝ):=by linarith
  have hpow:(2:ℝ)^(τ-1)=B^4/2:=by
    rw [←h2τ,eq_div_iff two_ne_zero,←pow_succ];congr 1;omega
  have hB20:2*C₀<B:=by nlinarith
  have hτ4:4≤τ:=by
    by_contra! ht
    have he:=pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) (show τ≤4 by omega)
    rw [h2τ] at he
    have hh:=pow_le_pow_left₀ (show (0:ℝ)≤8 by norm_num) (show 8≤B by linarith) 4
    norm_num at he hh
    linarith
  have hsNonneg:0≤s:=by dsimp [s];positivity
  have hExpNonneg:0≤(((τ-1)*n:ℕ):ℝ)-s:=by
    have hτr:(4:ℝ)≤τ:=by exact_mod_cast hτ4
    have ht:((τ-1:ℕ):ℝ)=(τ:ℝ)-1:=by rw [Nat.cast_sub (by omega : 1≤τ),Nat.cast_one]
    push_cast
    rw [ht]
    dsimp [s]
    nlinarith
  have hGreen2:C₀/(2:ℝ)^((τ-1)*n)<(2:ℝ)^(-s):=by
    have e1:(2:ℝ)^(-s)=((B^3)^n)⁻¹:=by
      rw [show -s= -(3*τ/4)*(n:ℝ) by dsimp [s];ring,Real.rpow_mul two_pos.le,h34,Real.rpow_natCast,inv_pow]
    rw [e1,pow_mul,hpow,div_lt_iff₀ (by positivity),←div_eq_inv_mul,lt_div_iff₀ (by positivity)]
    have e2:(B^4/2)^n=(B/2)^n*(B^3)^n:=by rw [←mul_pow];congr 1;ring
    rw [e2]
    refine mul_lt_mul_of_pos_right ?_ (by positivity)
    calc C₀<B/2:=by linarith
      _≤_:=le_self_pow₀ (by linarith) hn.ne'
  have hGreenD:C₀/(d:ℝ)^((τ-1)*n)<(d:ℝ)^(-s):=by
    let u:ℝ:=((τ-1)*n:ℕ)
    have hEq2:(2:ℝ)^(-s)*(2:ℝ)^((τ-1)*n)=(2:ℝ)^(u-s):=by
      rw [←Real.rpow_natCast,←Real.rpow_add two_pos]
      congr 1;dsimp [u];ring
    have hEqD:(d:ℝ)^(-s)*(d:ℝ)^((τ-1)*n)=(d:ℝ)^(u-s):=by
      rw [←Real.rpow_natCast,←Real.rpow_add hDpos]
      congr 1;dsimp [u];ring
    rw [div_lt_iff₀ (by positivity),hEq2] at hGreen2
    rw [div_lt_iff₀ (by positivity),hEqD]
    exact hGreen2.trans_le (Real.rpow_le_rpow (by norm_num) hD hExpNonneg)
  have hExpD:(d:ℝ)^(-s/n)≤(B^3)⁻¹:=by
    rw [neg_div,hsn,←h34]
    exact Real.rpow_le_rpow_of_nonpos two_pos hD (by linarith)
  refine ⟨s,L^C₈*(d:ℝ)^(-s/n),B⁻¹,(b^2)⁻¹,hτ1,rfl,by rwa [hsn],rfl,by positivity,?_,?_,?_,hGreenD,?_,?_,?_⟩
  · exact inv_anti₀ (by positivity) hb3
  · rw [one_div];exact inv_anti₀ (by norm_num) (by linarith)
  · refine ((mul_le_mul_of_nonneg_left hExpD (Real.rpow_nonneg hL0.le _)).trans
      (mul_le_mul_of_nonneg_right hLb (by positivity))).trans ?_
    have e:(B⁻¹)^2/4=B/4*(B^3)⁻¹:=by field_simp
    rw [e];exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have h2d:(2:ℝ)^(τ-1)≤(d:ℝ)^(τ-1):=pow_le_pow_left₀ (by norm_num) hD _
    refine (div_le_div_of_nonneg_left (by linarith) (by positivity) h2d).trans ?_
    rw [hpow,div_le_iff₀ (by positivity)]
    have e:2*B⁻¹*(B^4/2)=B^3:=by field_simp
    rw [e]
    have :=le_self_pow₀ hB1 (n:=3) (by norm_num)
    linarith
  · have h9:96*(8*K+4*τ+30)+8≤b^2:=by nlinarith
    have e:(b^2)⁻¹=b^2*(b^2*b^2)⁻¹:=by field_simp
    calc _ = (96*(8*K+4*τ+30)+8)*B⁻¹:=by ring
      _≤b^2*B⁻¹:=mul_le_mul_of_nonneg_right h9 (by positivity)
      _≤b^2*(b^2*b^2)⁻¹:=mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hbB) (by positivity)
      _=_:=e.symm
  · rw [mul_right_comm,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
    nlinarith

end GeneralMultibrot.UnboundedShorten


-- NOTICE OF MODIFICATION: Revised for Lean 4.37.1 in this Multibrot formalization. See ported/CHANGES.md.

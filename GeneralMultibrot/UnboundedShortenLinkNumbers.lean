/- Exact positive link heights and degree-dependent logarithmic lengths
for the physical Section 9 argument. -/
module
public import GeneralMultibrot.UnboundedActualShortenStrongSetup
public import GeneralMultibrot.UnboundedCenterAreaDegree
public import GeneralMultibrot.UnboundedCenterHeightCusp
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.CenterPhaseDynamics
namespace GeneralMultibrot.UnboundedShorten
set_option maxHeartbeats 1600000

def sh:ℝ:=Real.log 2/(2*π)
lemma sh_pos:0<sh:=by unfold sh;positivity
lemma sh_small:sh≤1/8:=by
  unfold sh
  rw [div_le_iff₀ (by positivity)]
  linarith [Real.log_two_lt_d9,Real.pi_gt_three]
lemma sh_big:1/10≤sh:=by
  unfold sh
  rw [le_div_iff₀ (by positivity)]
  linarith [Real.log_two_gt_d9,Real.pi_lt_d2]

/-- The exact two radii and reference modulus are compatible for
every d. All logarithmic length budgets retain an explicit d. -/
theorem actual_link_height_numbers {d n:ℕ}(hd:2≤d){c:ℂ}
    {G:MarkedPhaseFamily d n c}{τ:ℕ}{K C₀ s δ ε₁ ε₂:ℝ}{g:ℕ→ℂ→ℂ}
    (H:PhysicalSetup d n c G τ K C₀ s δ ε₁ ε₂ g):
    let r:=sh/(d:ℝ)^τ
    let r':=(d:ℝ)*r
    let y:=-Real.log (1-2*ε₁)/(2*π)
    0<r ∧ r≤r' ∧ r'≤y ∧ y≤1 ∧ r'≤ε₂/4 ∧
      Real.exp (-(2*π*y))=1-2*ε₁ ∧
      -Real.log r≤(d:ℝ)*τ+3 ∧ -Real.log r'≤(d:ℝ)*τ+3 :=by
  intro r r' y
  have hdR:(2:ℝ)≤d:=by exact_mod_cast hd
  have hd0:0<(d:ℝ):=by linarith
  have hr:0<r:=div_pos sh_pos (by positivity)
  have hrr:r≤r':=by dsimp [r'];nlinarith
  have hr' : 0<r':=hr.trans_le hrr
  have hτ:0<τ:=H.hτ
  have hrEq:r'=sh/(d:ℝ)^(τ-1):=by
    dsimp [r',r]
    have hpow:(d:ℝ)^τ=(d:ℝ)^(τ-1)*(d:ℝ):=by
      nth_rw 1 [show τ=(τ-1)+1 by omega]
      rw [pow_succ]
    rw [hpow]
    field_simp <;> ring
  have hSmall:r'≤ε₁/4:=by
    have hh:1/(d:ℝ)^(τ-1)≤2*ε₁:=
      (div_le_div_of_nonneg_right H.hC (by positivity)).trans H.hb
    rw [hrEq]
    calc _≤(1/8:ℝ)/(d:ℝ)^(τ-1):=div_le_div_of_nonneg_right sh_small (by positivity)
      _=1/8*(1/(d:ℝ)^(τ-1)):=by ring
      _≤ε₁/4:=by linarith
  have hε:0<1-2*ε₁:=by linarith [H.e12,H.e2]
  have hY:Real.exp (-(2*π*y))=1-2*ε₁:=by
    dsimp [y]
    rw [show -(2*π*(-Real.log (1-2*ε₁)/(2*π)))=Real.log (1-2*ε₁) by field_simp <;> ring,Real.exp_log hε]
  have hYge:ε₁/4≤y:=by
    dsimp [y]
    rw [le_div_iff₀ (by positivity)]
    have hlog:=Real.log_le_sub_one_of_pos hε
    nlinarith [mul_le_mul_of_nonneg_left Real.pi_le_four H.e1.le]
  have hYle:y≤1:=by
    dsimp [y]
    rw [div_le_iff₀ (by positivity)]
    have hlog:=Real.log_le_log (by norm_num:0<(1/2:ℝ)) (show 1/2≤1-2*ε₁ by linarith [H.e12,H.e2])
    rw [one_div,Real.log_inv] at hlog
    linarith [Real.log_two_lt_d9,Real.pi_gt_three]
  have hLogSh:-Real.log sh≤3:=by
    have h1:=Real.log_le_log (by norm_num : 0<(1/10:ℝ)) sh_big
    rw [one_div,Real.log_inv] at h1
    have h10:Real.log 10≤4*Real.log 2:=by
      rw [show (4:ℝ)*Real.log 2=Real.log (2^4) by rw [Real.log_pow];norm_num]
      exact Real.log_le_log (by norm_num) (by norm_num)
    linarith [Real.log_two_lt_d9]
  have hLogD:Real.log (d:ℝ)≤d:=by linarith [Real.log_le_sub_one_of_pos hd0]
  have hLogR:-Real.log r≤(d:ℝ)*τ+3:=by
    dsimp [r]
    rw [Real.log_div sh_pos.ne' (by positivity),Real.log_pow]
    linarith [mul_le_mul_of_nonneg_left hLogD (Nat.cast_nonneg (α:=ℝ) τ)]
  have hLogR':-Real.log r'≤(d:ℝ)*τ+3:=by
    linarith [Real.log_le_log hr hrr]
  exact ⟨hr,hrr,hSmall.trans hYge,hYle,hSmall.trans (by linarith [H.e12]),hY,hLogR,hLogR'⟩

end GeneralMultibrot.UnboundedShorten

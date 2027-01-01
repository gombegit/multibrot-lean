/- Actual later sibling neighboring-ray estimate for degree d, based on the exact predecessor arithmetic and genuine Koebe growth. -/
module
public import GeneralMultibrot.UnboundedSiblingNearPoints
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.SibP
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.ParamRays (Bot dp dp_re dp_mul dp_add_int dp_cont)
open GeneralMultibrot.UnboundedSiblingAnglesGeneral
variable [Deg : CuspDegree]
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
lemma Rec.ze_w {R : Rec} {v : ℂ} (T : Bot (R.c v) (R.Bo v) (R.G v)) (hn : 2 ≤ R.n) (hAB : R.A < R.B)
    (hB : (R.B:ℝ)-R.A < (Deg.d:ℝ)^R.n-1) (hq : 2 ≤ R.q) {j : ℕ} (h1 : 1 ≤ j) (hj : j < R.q) {s : ℝ} (hs : s ≤ -4)
    (hd : 0 ≤ (j : ℝ) + s) {P : ℂ}
    (h0 : R.G v 0 ≤ (Deg.d:ℝ) ^ (-(R.n * ((j : ℝ) + s) + 1)))
    (hP : R.G v P ≤ (Deg.d:ℝ) ^ (-(R.n * ((j : ℝ) + s) + 1))) :
    ‖R.ze v j s - R.w v ((j : ℝ) + s)‖ ≤ 32 * ‖R.w v ((j : ℝ) + s) - P‖ * (4 * (Deg.d:ℝ) ^ (R.n * (1 + s))) := by
  have hn1 : 1 ≤ R.n := by omega
  have hn' : (2 : ℝ) ≤ R.n := by exact_mod_cast hn
  have hd1 : (1:ℝ)<Deg.d := by exact_mod_cast (show 1<Deg.d by have:=Deg.hd;omega)
  have hd0 := zero_lt_one.trans hd1
  have hd2 : (2:ℝ)≤Deg.d := by exact_mod_cast Deg.hd
  set d := (R.n : ℝ) * ((j : ℝ) + s) with hd'
  have hDepth : 0 ≤ d := by positivity
  have hG : R.G v 0 < (Deg.d:ℝ) ^ (-d) :=
    h0.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hd1 (by linarith))
  obtain ⟨m, hm⟩ := gam_predecessor Deg.hd (by omega : 0<R.n) R.A R.B hj
  obtain ⟨g1, g2, -⟩ := gam_bounds Deg.hd (by omega : 0<R.n) hAB hB hq h1 hj.le
  set x := (Deg.d:ℝ) ^ (R.n - 1) * R.th0 with hx
  set x' := x + (R.ga j - R.th0) /(Deg.d:ℝ) with hx'
  have e1 : R.ze v j s = R.Bo v (dp x' d) := by
    rw [ze]
    refine Bo_congr T rfl (by simpa [hd'] using hG) ⟨m, ?_⟩
    rw [ga, hm, hx', hx, th0, ga]
  have hγ0 : 0 < R.ga j - R.th0 := by rw [ga, th0]; exact g1
  have hγ1 : R.ga j - R.th0 ≤ (Deg.d:ℝ) ^ (-(R.n * ((j : ℝ) - 1))) := by
    rw [ga, th0]
    refine g2.le.trans (le_of_eq ?_)
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg hd0.le, Nat.cast_mul, Nat.cast_sub (by omega)]; simp
  have hgap : 2 * π * |x' - x| * (Deg.d:ℝ) ^ d ≤ 4 * (Deg.d:ℝ) ^ (R.n * (1 + s)) := by
    have h1 : |x' - x| = (R.ga j - R.th0) /(Deg.d:ℝ) := by
      rw [hx', add_sub_cancel_left, abs_of_pos (div_pos hγ0 hd0)]
    rw [h1]
    have h2 : (Deg.d:ℝ) ^ (-(R.n * ((j : ℝ) - 1))) * (Deg.d:ℝ) ^ d = (Deg.d:ℝ) ^ (R.n * (1 + s)) := by
      rw [← Real.rpow_add hd0]; congr 1; rw [hd']; ring
    have h3 : 0 < (Deg.d:ℝ) ^ d := by positivity
    have hle : 2*(R.ga j-R.th0)/(Deg.d:ℝ)≤R.ga j-R.th0 := by
      apply (div_le_iff₀ hd0).2
      nlinarith [mul_nonneg (sub_nonneg.2 hd2) hγ0.le]
    calc 2*π*((R.ga j-R.th0)/(Deg.d:ℝ))*(Deg.d:ℝ)^d = π*((2*(R.ga j-R.th0)/(Deg.d:ℝ))*(Deg.d:ℝ)^d) := by ring
      _ ≤ π*((R.ga j-R.th0)*(Deg.d:ℝ)^d) := by gcongr
      _ ≤ 4 * ((Deg.d:ℝ) ^ (-(R.n * ((j : ℝ) - 1))) * (Deg.d:ℝ) ^ d) := by
          refine mul_le_mul Real.pi_le_four (by gcongr) (by positivity) (by norm_num)
      _ = _ := by rw [h2]
  have h16 : 4 * (Deg.d:ℝ) ^ (R.n * (1 + s)) ≤ 1 / 4 := by
    have : (Deg.d:ℝ) ^ (R.n * (1 + s)) ≤ (Deg.d:ℝ) ^ (-4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hd1.le (by nlinarith)
    have h4 : (Deg.d:ℝ)^(-4:ℝ)≤1/16 := by
      rw [Real.rpow_neg hd0.le,show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      rw [←show (16:ℝ)⁻¹=1/16 by norm_num]
      apply (inv_le_inv₀ (by positivity) (by norm_num)).2
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hd2 4
      norm_num at hh ⊢
      exact hh
    linarith
  have := near_pt T (x := x) (x' := x') (d := d) (by linarith) h0 hP (hgap.trans h16)
  rw [e1]
  have ew : R.w v ((j : ℝ) + s) = R.Bo v (dp x d) := rfl
  rw [ew]
  refine this.trans ?_
  gcongr

end GeneralMultibrot.SibP

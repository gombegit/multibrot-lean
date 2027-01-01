/- Genuine nonbinary first predecessor estimate. Actual rotation of the physical
log-Böttcher inverse replaces the quadratic reflection. -/
module
public import GeneralMultibrot.UnboundedSiblingNearPoints
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.SibP
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.ParamRays (Bot dp dp_re dp_add_int)
open GeneralMultibrot.UnboundedSiblingAnglesGeneral
open GeneralMultibrot.UnboundedActualSiblingRotation
open GeneralMultibrot.ActualDynamicalRayOrder (phaseAngle norm_phaseAngle)
open GeneralMultibrot.ActualCoLandingPeriod (phaseAngle_eq_iff)
variable [Deg : CuspDegree]
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
namespace Rec
variable {R : Rec} {v : ℂ}

def res (R : Rec) : ℤ := (R.B-R.A)%(Deg.d:ℤ)
def rot (R : Rec) : ℂ := phaseAngle ((R.res:ℝ)/Deg.d)
def opp (R : Rec) (z : ℂ) : ℂ := R.rot⁻¹*z
lemma rot_norm (R : Rec) : ‖R.rot‖=1 := norm_phaseAngle _
lemma rot_ne_zero (R : Rec) : R.rot≠0 := norm_ne_zero_iff.1 (by rw [R.rot_norm];norm_num)
lemma rot_pow (R : Rec) : R.rot^Deg.d=1 := phaseAngle_div_pow (by have:=Deg.hd;omega) _
lemma rot_nonidentity (hn : ¬(Deg.d:ℤ)∣R.B-R.A) : R.rot≠1 := by
  have hh := nonzero_residue_range Deg.hd hn
  have hr : 0<(R.res:ℝ)/Deg.d := div_pos (by exact_mod_cast hh.1) (by exact_mod_cast (show 0<Deg.d by have:=Deg.hd;omega))
  have hr1 : (R.res:ℝ)/Deg.d<1 := (div_lt_one (by exact_mod_cast (show 0<Deg.d by have:=Deg.hd;omega))).2 (by exact_mod_cast hh.2.1)
  intro he
  have he' : R.rot=phaseAngle 0 := by simpa [phaseAngle] using he
  obtain ⟨m,hm⟩ := phaseAngle_eq_iff.1 he'
  simp only [zero_add] at hm
  have mh₀ : (0:ℤ)<m := by exact_mod_cast (show (0:ℝ)<m by linarith)
  have mh₁ : m<1 := by exact_mod_cast (show (m:ℝ)<1 by linarith)
  omega
lemma norm_opp_sub (R : Rec) (z w : ℂ) : ‖R.opp z-w‖=‖z-R.rot*w‖ := by
  rw [opp,show R.rot⁻¹*z-w=R.rot⁻¹*(z-R.rot*w) by field_simp [R.rot_ne_zero],norm_mul,norm_inv,R.rot_norm,inv_one,one_mul]
lemma F_rot (hn : 1≤R.n) (z : ℂ) : R.F v (R.rot*z)=R.F v z := positive_return_rotate (by omega) _ _ R.rot_pow
lemma F_opp (hn : 1≤R.n) (z : ℂ) : R.F v (R.opp z)=R.F v z :=
  positive_return_rotate (by omega) _ _ (by rw [inv_pow,R.rot_pow,inv_one])
lemma dF_rot (hn : 1≤R.n) (z : ℂ) : R.rot*deriv (R.F v) (R.rot*z)=deriv (R.F v) z := return_derivative_rotate (by omega) _ _ R.rot_pow
lemma dF_opp (hn : 1≤R.n) (z : ℂ) : deriv (R.F v) (R.opp z)=R.rot*deriv (R.F v) z := by
  have h := return_derivative_rotate (d:=Deg.d) (n:=R.n) (ω:=R.rot⁻¹) (by omega) (R.c v) z (by rw [inv_pow,R.rot_pow,inv_one])
  change R.rot⁻¹*deriv (R.F v) (R.opp z)=deriv (R.F v) z at h
  have hh := congrArg (fun w : ℂ=>R.rot*w) h
  simpa [←mul_assoc,R.rot_ne_zero] using hh

/-- Fixed degree provides a uniform positive gap even when the sibling residues vary. -/
theorem uniform_rot_gap : ∃ g : ℝ, 0 < g ∧ ∀ R : Rec, (¬(Deg.d:ℤ)∣R.B-R.A) → g ≤ ‖R.rot-1‖ := by
  obtain ⟨g,hg,H⟩ := actual_root_rotation_gap Deg.d Deg.hd
  exact ⟨g,hg,fun R h=>H _ R.rot_pow (R.rot_nonidentity h)⟩
lemma ze_zero (T : Bot (R.c v) (R.Bo v) (R.G v)) (hn : 1 ≤ R.n) (hAB : R.A < R.B) (hB : (R.B:ℝ)-R.A < (Deg.d:ℝ)^R.n-1)
    (hodd : ¬(Deg.d:ℤ)∣R.B-R.A)
    (hBo : R.Bo v=ActualLogRayDepth.logRay Deg.d Deg.hd (R.c v))
    (hGreen : R.G v=greenPotential Deg.d (R.c v)) (hq : 2 ≤ R.q) {s : ℝ} (hs : 0 ≤ s) {P : ℂ}
    (h0 : R.G v 0 ≤ (Deg.d:ℝ) ^ (-(R.n * s + 1))) (hP : R.G v P ≤ (Deg.d:ℝ) ^ (-(R.n * s + 1)))
    (hsq : 4 ≤ (R.q : ℝ) - 1 - s) :
    ‖R.ze v 0 s - R.rot*R.w v s‖ ≤ 32 * ‖R.w v s - P‖ * (4 * (Deg.d:ℝ) ^ (-((R.q : ℝ) - 1 - s))) := by
  have hn' : (1 : ℝ) ≤ R.n := by exact_mod_cast hn
  have hd1 : (1:ℝ)<Deg.d := by exact_mod_cast (show 1<Deg.d by have:=Deg.hd;omega)
  have hd0 := zero_lt_one.trans hd1
  have hd2 : (2:ℝ)≤Deg.d := by exact_mod_cast Deg.hd
  set d := (R.n : ℝ) * s with hd
  have hG : R.G v 0 < (Deg.d:ℝ) ^ (-d) :=
    h0.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hd1 (by linarith))
  obtain ⟨_,_,hr⟩ := nonzero_residue_range Deg.hd hodd
  obtain ⟨m,hm⟩ := gam_predecessor_zero Deg.hd (by omega : 0<R.n) (by omega : 0<R.q) R.A R.B R.res hr
  obtain ⟨g1,g2,-⟩:=gam_bounds Deg.hd (by omega : 0<R.n) hAB hB hq (show 1≤R.q by omega) le_rfl
  set x := (Deg.d:ℝ)^(R.n-1)*R.th0 with hx
  set x' := x+(R.ga R.q-R.th0)/(Deg.d:ℝ) with hx'
  have e1 : R.ze v 0 s = R.rot*R.Bo v (dp x' d) := by
    rw [ze]
    have hz : R.G v 0<(dp x' d).re := by rwa [dp_re]
    have h1 : dp (x'+(R.res:ℝ)/Deg.d) d=dp x' d+2*π*I*((R.res:ℝ)/Deg.d) := by rw [dp,dp];push_cast;ring
    have h2 : R.Bo v (dp (x'+(R.res:ℝ)/Deg.d) d)=R.rot*R.Bo v (dp x' d) := by
      rw [h1,hBo,rot]
      apply actual_logRay_angle_rotation
      rwa [hGreen] at hz
    rw [←h2]
    refine Bo_congr T (by simp [hd]) (by simpa [hd] using hG) ⟨m,?_⟩
    rw [Nat.sub_zero,ga,hm,hx',hx,th0,ga]
    ring
  have hγ0 : 0 < R.ga R.q - R.th0 := by rw [ga, th0]; exact g1
  have hγ1 : R.ga R.q - R.th0 ≤ (Deg.d:ℝ) ^ (-(R.n * ((R.q : ℝ) - 1))) := by
    rw [ga, th0]
    refine g2.le.trans (le_of_eq ?_)
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg hd0.le, Nat.cast_mul, Nat.cast_sub (by omega)]; simp
  have hgap : 2 * π * |x' - x| * (Deg.d:ℝ) ^ d ≤ 4 * (Deg.d:ℝ) ^ (-((R.q : ℝ) - 1 - s)) := by
    have h1 : |x' - x| = (R.ga R.q - R.th0) /(Deg.d:ℝ) := by
      rw [hx', add_sub_cancel_left, abs_of_pos (div_pos hγ0 hd0)]
    rw [h1]
    have h2 : (Deg.d:ℝ) ^ (-(R.n * ((R.q : ℝ) - 1))) * (Deg.d:ℝ) ^ d ≤ (Deg.d:ℝ) ^ (-((R.q : ℝ) - 1 - s)) := by
      rw [← Real.rpow_add hd0]
      refine Real.rpow_le_rpow_of_exponent_le hd1.le ?_
      rw [hd]; nlinarith
    have h3 : 0 < (Deg.d:ℝ) ^ d := by positivity
    have hle : 2*(R.ga R.q-R.th0)/(Deg.d:ℝ)≤R.ga R.q-R.th0 := by
      apply (div_le_iff₀ hd0).2
      nlinarith [mul_nonneg (sub_nonneg.2 hd2) hγ0.le]
    calc 2*π*((R.ga R.q-R.th0)/(Deg.d:ℝ))*(Deg.d:ℝ)^d = π*((2*(R.ga R.q-R.th0)/(Deg.d:ℝ))*(Deg.d:ℝ)^d) := by ring
      _ ≤ π*((R.ga R.q-R.th0)*(Deg.d:ℝ)^d) := by gcongr
      _ ≤ 4*((Deg.d:ℝ)^(-(R.n*((R.q:ℝ)-1)))*(Deg.d:ℝ)^d) := by
          exact mul_le_mul Real.pi_le_four (by gcongr) (by positivity) (by norm_num)
      _ ≤ _ := by gcongr
  have h16 : 4 * (Deg.d:ℝ) ^ (-((R.q : ℝ) - 1 - s)) ≤ 1 / 4 := by
    have : (Deg.d:ℝ) ^ (-((R.q : ℝ) - 1 - s)) ≤ (Deg.d:ℝ) ^ (-4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hd1.le (by linarith)
    have h4 : (Deg.d:ℝ)^(-4:ℝ)≤1/16 := by
      rw [Real.rpow_neg hd0.le,show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      rw [←show (16:ℝ)⁻¹=1/16 by norm_num]
      apply (inv_le_inv₀ (by positivity) (by norm_num)).2
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hd2 4
      norm_num at hh ⊢
      exact hh
    linarith
  have := near_pt T (x := x) (x' := x') (d := d) (by have : 0 ≤ d := by positivity
                                                     linarith) h0 hP (hgap.trans h16)
  rw [e1,show R.rot*R.Bo v (dp x' d)-R.rot*R.w v s=R.rot*(R.Bo v (dp x' d)-R.Bo v (dp x d)) by rw [w,hx];ring,norm_mul,R.rot_norm,one_mul]
  refine this.trans ?_
  rw [w,hx];gcongr

end Rec
end GeneralMultibrot.SibP

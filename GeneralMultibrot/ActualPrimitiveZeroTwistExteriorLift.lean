/- Literal zero-twist lifting in the actual external coordinate.
No connectivity of the filled set minus its critical point, and
no extension of the Böttcher coordinate to the Julia boundary.
The same logarithmic branch is carried at every finite level.
SOURCE ONLY. -/
module
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Piecewise
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ActualPrimitiveZeroTwistExteriorLift
set_option maxHeartbeats 4000000

/-- A small actual logarithmic displacement cannot acquire a
nonzero angular integer on the power-conjugacy overlap. -/
theorem actual_zero_log_carry {d:ℕ}(hd:0<d){L z w:ℂ}
    (hPow:w=Complex.exp ((d:ℂ)*L))
    {L':ℂ}(hExp:Complex.exp L'=w)
    (hL:‖L‖<Real.pi/(2*(d:ℝ)))(hL':‖L'‖<Real.pi/2):
    L'=(d:ℂ)*L:=by
  have hdR:0<(d:ℝ):=by exact_mod_cast hd
  have hDn:‖(d:ℂ)‖=(d:ℝ):=by simp
  have hsmall:‖(d:ℂ)*L‖<Real.pi/2:=by
    rw[norm_mul,hDn]
    calc _<(d:ℝ)*(Real.pi/(2*(d:ℝ))):=mul_lt_mul_of_pos_left hL hdR
         _=Real.pi/2:=by field_simp [hdR.ne'] <;> ring
  obtain ⟨j,hj⟩:=Complex.exp_eq_exp_iff_exists_int.1 (hExp.trans hPow)
  have hm:((j:ℂ)*(2*(Real.pi:ℂ)*I)).im=(j:ℝ)*(2*Real.pi):=by
    norm_num [Complex.mul_im, Complex.mul_re] <;> ring
  have hIm:L'.im=((d:ℂ)*L).im+(j:ℝ)*(2*Real.pi):=by
    rw [hj, Complex.add_im, hm]
  have hA:=Complex.abs_im_le_norm L'
  have hB:=Complex.abs_im_le_norm ((d:ℂ)*L)
  have hAB:|L'.im-((d:ℂ)*L).im|<Real.pi:=by
    calc
      _≤|L'.im|+|((d:ℂ)*L).im|:=abs_sub _ _
      _<Real.pi/2+Real.pi/2:=add_lt_add (hA.trans_lt hL') (hB.trans_lt hsmall)
      _=Real.pi:=by ring
  have hj0:j=0:=by
    by_contra hjne
    have hjN:(1:ℝ)≤|(j:ℝ)|:=by
      exact_mod_cast (Int.one_le_abs hjne)
    have hπ0:0≤2*Real.pi:=by positivity
    have hscale:|(j:ℝ)*(2*Real.pi)|=|(j:ℝ)| * (2*Real.pi):=by
      calc
        |(j:ℝ)*(2*Real.pi)|=|(j:ℝ)| * |2*Real.pi|:=abs_mul _ _
        _=|(j:ℝ)| * (2*Real.pi):=by rw[abs_of_nonneg hπ0]
    have he: L'.im-((d:ℂ)*L).im=(j:ℝ)*(2*Real.pi):=by
      linarith
    rw[he,hscale] at hAB
    nlinarith [Real.pi_pos,mul_le_mul_of_nonneg_right hjN (by positivity:0≤2*Real.pi)]
  simpa[hj0] using hj

/-- Topological branch in the round exterior: because the actual
reference power maps are marked, zero logarithmic displacement
is preserved on the entire inner open cap. -/
def logLiftTower (d:ℕ)(R:ℝ)(L₀:ℂ→ℂ):ℕ→ℂ→ℂ
  | 0 => L₀
  | n+1 => fun z=>if ‖z‖≤R then logLiftTower d R L₀ n (z^d)/(d:ℂ) else L₀ z

def exteriorLift (d:ℕ)(R:ℝ)(L₀:ℂ→ℂ)(n:ℕ)(z:ℂ):ℂ:=
  z*Complex.exp (logLiftTower d R L₀ n z)

theorem actual_logLiftTower_bounded {d:ℕ}(hd:0<d){R M:ℝ}(hM:0≤M)
    {L₀:ℂ→ℂ}(hL₀:∀z,‖L₀ z‖≤M):
    ∀n z,‖logLiftTower d R L₀ n z‖≤M:=by
  intro n
  induction n with
  |zero=>exact hL₀
  |succ n ih=>
    intro z
    change ‖(if ‖z‖≤R then logLiftTower d R L₀ n (z^d)/(d:ℂ) else L₀ z)‖≤M
    split_ifs with hz
    · rw[norm_div,Complex.norm_natCast]
      exact (div_le_div_of_nonneg_right (ih _) (by positivity)).trans
        (div_le_self hM (by exact_mod_cast hd))
    · exact hL₀ z

theorem actual_logLiftTower_outer {d:ℕ}{R:ℝ}{L₀:ℂ→ℂ}:
    ∀n z,R<‖z‖→logLiftTower d R L₀ n z=L₀ z:=by
  intro n z hz
  cases n with
  |zero=>rfl
  |succ n=>simp[logLiftTower,not_le.mpr hz]

theorem actual_logLiftTower_power {d:ℕ}(hd:0<d){R:ℝ}{L₀:ℂ→ℂ}
    {n:ℕ}{z:ℂ}(hz:‖z‖≤R):
    (exteriorLift d R L₀ (n+1) z)^d=exteriorLift d R L₀ n (z^d):=by
  have hd0:(d:ℂ)≠0:=by exact_mod_cast hd.ne'
  change (z*Complex.exp (if ‖z‖≤R then
    logLiftTower d R L₀ n (z^d)/(d:ℂ) else L₀ z))^d=
    exteriorLift d R L₀ n (z^d)
  rw[if_pos hz,mul_pow,←Complex.exp_nat_mul,exteriorLift,
    show (d:ℂ)*(logLiftTower d R L₀ n (z^d)/(d:ℂ))=logLiftTower d R L₀ n (z^d) from by field_simp [hd0]]

theorem actual_logLiftTower_inner_zero {d:ℕ}(hd:0<d){R:ℝ}{L₀:ℂ→ℂ}{r:ℝ}
    (hr:1<r)(hrR:r≤R)
    (hL₀:∀z,1<‖z‖→‖z‖<r→L₀ z=0):
    ∀n z,1<‖z‖→‖z‖^(d^n)<r→logLiftTower d R L₀ n z=0:=by
  intro n
  induction n with
  |zero=>intro z hz he;exact hL₀ z hz (by simpa using he)
  |succ n ih=>
    intro z hz hzn
    have hzR:‖z‖≤R:=
      ((le_self_pow₀ hz.le (pow_ne_zero (n+1) hd.ne')).trans hzn.le).trans hrR
    change (if ‖z‖≤R then logLiftTower d R L₀ n (z^d)/(d:ℂ) else L₀ z)=0
    rw[if_pos hzR]
    have hA:1<‖z^d‖:=by rw[norm_pow];exact one_lt_pow₀ hz hd.ne'
    have hB:‖z^d‖^(d^n)<r:=by rw[norm_pow,←pow_mul];simpa only [pow_succ'] using hzn
    rw[ih _ hA hB,zero_div]

/-- The calibrated logarithm is zero on the whole initial
closed inner disk. This stronger form also preserves the
literal round unit disk, not merely the exterior collar. -/
theorem actual_logLiftTower_inner_zero_all {d:ℕ}(hd:0<d){R:ℝ}{L₀:ℂ→ℂ}{r:ℝ}
    (hR:1<R)(hrR:r≤R)(hL₀:∀z,‖z‖<r→L₀ z=0):
    ∀n z,‖z‖^(d^n)<r→logLiftTower d R L₀ n z=0:=by
  intro n
  induction n with
  |zero=>intro z hz;exact hL₀ z (by simpa using hz)
  |succ n ih=>
    intro z hzn
    have hzR:‖z‖≤R:=by
      by_cases he:‖z‖≤1
      · exact he.trans hR.le
      · exact ((le_self_pow₀ (le_of_not_ge he) (pow_ne_zero (n+1) hd.ne')).trans hzn.le).trans hrR
    change (if ‖z‖≤R then logLiftTower d R L₀ n (z^d)/(d:ℂ) else L₀ z)=0
    rw[if_pos hzR]
    have hB:‖z^d‖^(d^n)<r:=by rw[norm_pow,←pow_mul];simpa only [pow_succ'] using hzn
    rw[ih _ hB,zero_div]

/-- The original zero-twist overlap gives continuous pullback
logarithms at each actual level boundary. -/
theorem actual_logLiftTower_continuous {d:ℕ}(hd:2≤d){R:ℝ}(hR:1<R)
    {L₀:ℂ→ℂ}(hL:ContinuousOn L₀ {z:ℂ|1<‖z‖})
    (hSame:∀z,‖z‖=R→L₀ (z^d)=(d:ℂ)*L₀ z):
    ∀n,ContinuousOn (logLiftTower d R L₀ n) {z:ℂ|1<‖z‖}:=by
  intro n
  induction n with
  |zero=>exact hL
  |succ n ih=>
    rw[show logLiftTower d R L₀ (n+1)=(fun z=>if ‖z‖≤R then
      logLiftTower d R L₀ n (z^d)/(d:ℂ) else L₀ z) from rfl]
    apply ContinuousOn.if
    · intro z hz
      have hEq:‖z‖=R:=by
        have hfront:frontier {w:ℂ|‖w‖≤R}=sphere 0 R:=by
          rw[show {w:ℂ|‖w‖≤R}=closedBall 0 R from by ext w;simp[mem_closedBall_zero_iff]]
          exact frontier_closedBall _ (zero_lt_one.trans hR).ne'
        exact mem_sphere_zero_iff_norm.1 (hfront ▸ hz.2)
      have hFar:R<‖z^d‖:=by
        rw[norm_pow,hEq]
        calc
          R=R^1:=by simp
          _<R^d:=pow_lt_pow_right₀ hR (by omega)
      rw[actual_logLiftTower_outer _ _ hFar,hSame _ hEq]
      field_simp [show (d:ℂ)≠0 by exact_mod_cast (by omega:d≠0)]
    · apply (ih.comp ((continuous_id.pow d).continuousOn) ?_).div_const
      intro z hz
      change 1<‖z^d‖
      rw[norm_pow]
      exact one_lt_pow₀ hz.1 (by omega)
    · exact hL.mono inter_subset_left

/-- Each pullback logarithm becomes locally constant in the
pullback index at every exterior point. -/
theorem actual_logLiftTower_stable {d:ℕ}(hd:0<d){R:ℝ}{L₀:ℂ→ℂ}
    (hR:1≤R)(hSame:∀z,1<‖z‖→‖z‖≤R→R<‖z‖^d→
      L₀ (z^d)=(d:ℂ)*L₀ z):
    ∀n m z,n≤m→1<‖z‖→R<‖z‖^(d^n)→
      logLiftTower d R L₀ m z=logLiftTower d R L₀ n z:=by
  intro n
  induction n with
  |zero=>
    intro m z hm hz hOut
    have hzR:R<‖z‖:=by simpa using hOut
    rw[actual_logLiftTower_outer _ _ hzR,logLiftTower]
  |succ n ih=>
    intro m z hnm hz hOut
    by_cases hzR:‖z‖≤R
    · obtain ⟨m',rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:m≠0)
      have hNm:n≤m':=by omega
      have hzd:1<‖z^d‖:=by rw[norm_pow];exact one_lt_pow₀ hz hd.ne'
      have hOut':R<‖z^d‖^(d^n):=by rw[norm_pow,←pow_mul];simpa only [pow_succ'] using hOut
      simp only[logLiftTower,if_pos hzR,ih _ _ hNm hzd hOut']
    · have hh:R<‖z‖:=lt_of_not_ge hzR
      rw[actual_logLiftTower_outer _ _ hh,actual_logLiftTower_outer _ _ hh]

end GeneralMultibrot.ActualPrimitiveZeroTwistExteriorLift

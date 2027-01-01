/-
Uniform inverse-return multiplier estimate from one actual interior
anchor. The global repelling marked branch is not required to extend
through the whole surrounding annulus. Positivity of its analytic
logarithm and the anchored Schwarz-Pick estimate suffice.
-/
module
public import GeneralMultibrot.UnboundedActualBasedReturn
public import GeneralMultibrot.UnboundedParentChildStrip
public import GeneralMultibrot.RayHarnack

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped ComplexConjugate
open GeneralMultibrot.UnboundedActualBasedReturn GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedCuspTheory
namespace GeneralMultibrot.UnboundedCenterMultiplierTransfer
set_option maxHeartbeats 1600000

/-- One quantitative positive-real anchor also controls the value of
the complete complex logarithm at the center. -/
theorem anchored_center_log_bound {r l B:ℝ}
    (hr:0≤r) (hr1:r<1) (hl:0<l) (hB:0<B)
    {F:ℂ→ℂ} (hF:DifferentiableOn ℂ F (ball 0 1))
    (hpos:∀ z∈ball (0:ℂ) 1,0<(F z).re) {w:ℂ}
    (hw:‖w‖≤r) (hL:l≤(F w).re) (hU:‖F w‖≤B):
    l*(1-r)/(1+r)≤(F 0).re ∧ ‖F 0‖≤B*(1+r)/(1-r):=by
  have hwB:w∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 (hw.trans_lt hr1)
  have hp0:=hpos 0 (mem_ball_self one_pos)
  have hpw:=hpos w hwB
  have hS:=RayHarnack.schwarz_half hF hpos hwB
  rw [sub_zero,div_one] at hS
  have hS':‖F w-F 0‖≤r*‖F w+conj (F 0)‖:=hS.trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
  have hRe:=RayHarnack.re_bounds hp0 hpw hr hr1 (by simpa using hS')
  have hRp:0<1+r:=by linarith
  have hRm:0<1-r:=by linarith
  constructor
  · rw [div_le_iff₀ hRp]
    have hL':l*(1-r)≤(1-r)*(F w).re:=by
      simpa [mul_comm] using mul_le_mul_of_nonneg_right hL hRm.le
    nlinarith [hRe.1,hL']
  · rw [le_div_iff₀ hRm]
    have hT:=norm_add_le (F w) (conj (F 0))
    rw [Complex.norm_conj] at hT
    have hDist:=hS'.trans (mul_le_mul_of_nonneg_left hT hr)
    have hTri:=norm_sub_norm_le (F 0) (F w)
    rw [norm_sub_rev] at hTri
    have hN:(1-r)*‖F 0‖≤(1+r)*‖F w‖:=by linarith
    have hW:=mul_le_mul_of_nonneg_left hU hRp.le
    nlinarith [hN,hW]

/-- Exact source (6.1) derivative estimates are a consequence of a
positive-real scaled logarithm at the center. They do not require a
global uniform extension of that logarithm through the outer collar. -/
theorem inverse_multiplier_center_bound {l B:ℝ} (hl:0<l) (hB:0<B):
    ∃ C:ℝ,1≤C ∧ ∀ (k:ℕ),2≤k→∀ (ξ v μ lam:ℂ),
      ‖ξ‖=1→l≤v.re→‖v‖≤B→μ=ξ*exp (v/(k:ℂ)^2)→lam*μ=1→
      ‖lam-conj ξ‖≤C/(k:ℝ)^2 ∧
      1/(C*k)≤1-‖lam‖^k ∧ 1-‖lam‖^k≤C/k:=by
  let C:=max 1 (max (B*Real.exp B) (max B ((1+B)/l)))
  have hC:1≤C:=le_max_left _ _
  have hCB:B≤C:=(le_max_left B ((1+B)/l)).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCexp:B*Real.exp B≤C:=(le_max_left _ _).trans (le_max_right _ _)
  have hCl:(1+B)/l≤C:=(le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C,hC,?_⟩
  intro k hk ξ v μ lam hξ hvL hvB hμ hlam
  have hkN:0<k:=by omega
  have hk0:0<(k:ℝ):=by exact_mod_cast hkN
  have hk1:1≤(k:ℝ):=by exact_mod_cast (show 1≤k by omega)
  have hkC:(k:ℂ)≠0:=Nat.cast_ne_zero.2 hkN.ne'
  have hξ0:ξ≠0:=norm_ne_zero_iff.1 (by rw [hξ];norm_num)
  have hμ0:μ≠0:=by rw [hμ];exact mul_ne_zero hξ0 (exp_ne_zero _)
  have hlamEq:lam=μ⁻¹:=by
    apply mul_right_cancel₀ hμ0
    rw [hlam,inv_mul_cancel₀ hμ0]
  have hR:0<v.re:=hl.trans_le hvL
  have hRB:v.re≤B:=(le_abs_self _).trans ((abs_re_le_norm _).trans hvB)
  have hwn:‖-(v/(k:ℂ)^2)‖≤B/(k:ℝ)^2:=by
    rw [norm_neg,norm_div,norm_pow,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right hvB (by positivity)
  have hwB:B/(k:ℝ)^2≤B:=div_le_self hB.le (one_le_pow₀ hk1)
  have hpow:‖lam‖^k=Real.exp (-(v.re/k)):=by
    rw [hlamEq,hμ,norm_inv,norm_mul,hξ,one_mul,Complex.norm_exp,←Real.exp_neg,←Real.exp_nat_mul]
    have he:v/(k:ℂ)^2=((1/(k:ℝ)^2:ℝ):ℂ)*v:=by push_cast;field_simp
    rw [he,re_ofReal_mul]
    congr 1
    field_simp
  refine ⟨?_,?_,?_⟩
  · have e:lam-conj ξ=ξ⁻¹*(exp (-(v/(k:ℂ)^2))-1):=by
      rw [hlamEq,hμ,←Complex.inv_eq_conj hξ,mul_inv,exp_neg]
      ring
    rw [e,norm_mul,norm_inv,hξ,inv_one,one_mul]
    have h1:=Complex.norm_exp_sub_sum_le_norm_mul_exp (-(v/(k:ℂ)^2)) 1
    simp only [Finset.range_one,Finset.sum_singleton,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,pow_one] at h1
    calc
      _≤_:=h1
      _≤B/(k:ℝ)^2*Real.exp B:=by
        gcongr
        exact hwn.trans hwB
      _=B*Real.exp B/(k:ℝ)^2:=by ring
      _≤C/(k:ℝ)^2:=by gcongr
  · rw [hpow]
    have hA:Real.exp (-(v.re/k))≤(1+v.re/k)⁻¹:=by
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (v.re/k)])
    have hRGap:l/((1+B)*k)≤v.re/(k+v.re):=by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1:k+v.re≤(1+B)*k:=by nlinarith [mul_nonneg hB.le (sub_nonneg.mpr hk1)]
      exact mul_le_mul hvL h1 (by positivity) (by positivity)
    have hC':1/(C*k)≤l/((1+B)*k):=by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have he:= (div_le_iff₀ hl).1 hCl
      nlinarith [mul_le_mul_of_nonneg_right he hk0.le]
    have he:1-(1+v.re/k)⁻¹=v.re/(k+v.re):=by
      field_simp
      <;> ring
    linarith [hC'.trans hRGap]
  · rw [hpow]
    have he:=Real.add_one_le_exp (-(v.re/k))
    have hle:v.re/k≤C/k:=div_le_div_of_nonneg_right (hRB.trans hCB) hk0.le
    linarith

/-- Both derivative fields at a genuine based inverse of the
physical vertex return, once its true center logarithm is controlled
at one interior anchor. -/
theorem center_derivative_fields_from_anchor {r l B:ℝ}
    (hr:0≤r) (hr1:r<1) (hl:0<l) (hB:0<B):
    ∃ C:ℝ,1≤C ∧ ∀ (k:ℕ),2≤k→∀ (ξ μ lam:ℂ) (F:ℂ→ℂ) (w:ℂ),
      ‖ξ‖=1→DifferentiableOn ℂ F (ball 0 1)→
      (∀ z∈ball (0:ℂ) 1,0<(F z).re)→
      ‖w‖≤r→l≤(F w).re→‖F w‖≤B→
      μ=ξ*exp (F 0/(k:ℂ)^2)→lam*μ=1→
      ‖lam-conj ξ‖≤C/(k:ℝ)^2 ∧
      1/(C*k)≤1-‖lam‖^k ∧ 1-‖lam‖^k≤C/k:=by
  obtain ⟨C,hC,h⟩:=inverse_multiplier_center_bound
    (l:=l*(1-r)/(1+r)) (B:=B*(1+r)/(1-r)) (by positivity) (by positivity)
  refine ⟨C,hC,?_⟩
  intro k hk ξ μ lam F w hξ hF hpos hw hL hU hμ hlam
  obtain ⟨hlo,hup⟩:=anchored_center_log_bound hr hr1 hl hB hF hpos hw hL hU
  exact h k hk ξ (F 0) μ lam hξ hlo hup hμ hlam

end GeneralMultibrot.UnboundedCenterMultiplierTransfer

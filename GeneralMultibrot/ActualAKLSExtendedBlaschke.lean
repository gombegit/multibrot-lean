/- The actual marked Blaschke inverse section through and beyond
the unit circle, with explicit denominator and log conditions.
The closed-circle extension is genuine holomorphic collar geometry. -/
module
public import GeneralMultibrot.ActualAKLSBlaschkeCollar
public import GeneralMultibrot.ActualAKLSClosedPick

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped ComplexConjugate
open GeneralMultibrot.UnboundedA2 GeneralMultibrot.ActualAKLSBlaschkeCollar
open GeneralMultibrot.ActualAKLSClosedPick
namespace GeneralMultibrot.ActualAKLSExtendedBlaschke
set_option maxHeartbeats 3000000

abbrev wideDomain (d:ℕ)(ρ:ℝ):Set ℂ:={w:ℂ|ρ < ‖w‖^d∧ρ*‖w‖^d < 1}
abbrev extendedDomain (d:ℕ)(ρ:ℝ)(u η:ℂ):Set ℂ:=
  {w∈wideDomain d ρ|1-conj (-u)*collarPowerRoot d u η w ≠ 0}

theorem actual_wide_collar_power {d:ℕ}(hd:0 < d){ρ:ℝ}(hρ:0 ≤ ρ)(hρ₁:ρ < 1)
    {u η:ℂ}(hu:‖u‖^d ≤ ρ)(hη:‖η‖=1)
    {w:ℂ}(hw:ρ < ‖w‖^d)(hwU:ρ*‖w‖^d < 1):
    (collarPowerRoot d u η w)^d=Pick.φ (-((-u)^d)) ((w/η)^d):=by
  let a:=(-u)^d
  let s:=(w/η)^d
  let X:=1+a/s
  let Y:=1+conj a*s
  have hη0:η ≠ 0:=norm_ne_zero_iff.1 (hη.trans_ne one_ne_zero)
  have hsn:‖s‖=‖w‖^d:=by dsimp [s];rw [norm_pow,norm_div,hη,div_one]
  have han:‖a‖ ≤ ρ:=by dsimp [a];simpa only [norm_pow,norm_neg] using hu
  have hs:ρ < ‖s‖:=hsn.symm ▸ hw
  have hs0:s ≠ 0:=norm_ne_zero_iff.1 (ne_of_gt (hρ.trans_lt hs))
  have hA:‖a/s‖ < 1:=by rw [norm_div,div_lt_one (norm_pos_iff.2 hs0)];exact han.trans_lt hs
  have hB:‖conj a*s‖ < 1:=by
    rw [norm_mul,norm_conj]
    rw [hsn]
    exact (mul_le_mul_of_nonneg_right han (pow_nonneg (norm_nonneg w) d)).trans_lt hwU
  have hX:0 < X.re:=by
    have h:=abs_re_le_norm (a/s)
    have h':-‖a/s‖ ≤ (a/s).re:=(neg_le_neg h).trans (neg_abs_le _)
    change 0 < 1+(a/s).re
    linarith
  have hY:0 < Y.re:=by
    have h:=abs_re_le_norm (conj a*s)
    have h':-‖conj a*s‖ ≤ (conj a*s).re:=(neg_le_neg h).trans (neg_abs_le _)
    change 0 < 1+(conj a*s).re
    linarith
  have hX0:X ≠ 0:=fun e=>by rw [e,zero_re] at hX;exact lt_irrefl _ hX
  have hY0:Y ≠ 0:=fun e=>by rw [e,zero_re] at hY;exact lt_irrefl _ hY
  have hdC:(d:ℂ) ≠ 0:=by exact_mod_cast hd.ne'
  have hPow:(collarPowerRoot d u η w)^d=Pick.φ (-a) s:=by
    change ((w/η)*exp ((log X-log Y)/(d:ℂ)))^d=_
    rw [mul_pow,←exp_nat_mul,show (d:ℂ)*((log X-log Y)/(d:ℂ))=log X-log Y by field_simp,
      exp_sub,exp_log hX0,exp_log hY0]
    change s*(X/Y)=_
    rw [Pick.φ,map_neg,sub_neg_eq_add]
    change s*((1+a/s)/Y)=(s+a)/(1- -conj a*s)
    rw [show 1- -conj a*s=Y by dsimp [Y];ring]
    field_simp [hs0,hY0]
    <;> ring
  exact hPow

/-- Exact section equation on every genuine complex collar point
where both Möbius denominators are nonzero. -/
theorem actual_extended_collar_equation {d:ℕ}(hd:0 < d){ρ:ℝ}(hρ:0 ≤ ρ)(hρ₁:ρ < 1)
    {u η:ℂ}(hu:‖u‖^d ≤ ρ)(hη:‖η‖=1)
    {w:ℂ}(hw:w∈extendedDomain d ρ u η):
    markedBlaschke d u η (markedCollar d u η w)=w^d:=by
  have hPow:=actual_wide_collar_power hd hρ hρ₁ hu hη hw.1.1 hw.1.2
  have hu₁:‖u‖ < 1:=by
    by_contra! h
    exact not_lt_of_ge ((one_le_pow₀ h (n:=d)).trans hu) hρ₁
  have ha:‖(-u)^d‖ < 1:=by rw [norm_pow,norm_neg];exact hu.trans_lt hρ₁
  have hη0:η ≠ 0:=norm_ne_zero_iff.1 (hη.trans_ne one_ne_zero)
  have hS:1-conj (-((-u)^d))*(w/η)^d ≠ 0:=by
    intro he
    have hEq:conj (-((-u)^d))*(w/η)^d=1:=by linear_combination -he
    have hN:=congrArg norm hEq
    rw [norm_mul,norm_conj,norm_neg,norm_pow,norm_neg,norm_pow,norm_div,hη,div_one,norm_one] at hN
    exact not_lt_of_ge (le_of_eq hN.symm)
      ((mul_le_mul_of_nonneg_right hu (by positivity)).trans_lt hw.1.2)
  have hIU:Pick.φ u (Pick.φ (-u) (collarPowerRoot d u η w))=collarPowerRoot d u η w:=by
    simpa only [neg_neg] using Pick_inverse_of_den_ne (a:=-u) (by rwa [norm_neg]) hw.2
  have hIA:Pick.φ ((-u)^d) (Pick.φ (-((-u)^d)) ((w/η)^d))=(w/η)^d:=by
    simpa only [neg_neg] using Pick_inverse_of_den_ne (a:=-((-u)^d)) (by rwa [norm_neg]) hS
  unfold markedBlaschke markedCollar
  rw [hIU,hPow,hIA,div_pow,mul_div_cancel₀ _ (pow_ne_zero _ hη0)]

theorem actual_extended_collar_inj {d:ℕ}(hd:0 < d){ρ:ℝ}(hρ:0 ≤ ρ)(hρ₁:ρ < 1)
    {u η:ℂ}(hu:‖u‖^d ≤ ρ)(hη:‖η‖=1):
    InjOn (markedCollar d u η) (extendedDomain d ρ u η):=by
  intro w hw v hv he
  have hPow:w^d=v^d:=(actual_extended_collar_equation hd hρ hρ₁ hu hη hw).symm.trans
    ((congrArg (markedBlaschke d u η) he).trans (actual_extended_collar_equation hd hρ hρ₁ hu hη hv))
  have hu₁:‖u‖ < 1:=by
    by_contra! h
    exact not_lt_of_ge ((one_le_pow₀ h (n:=d)).trans hu) hρ₁
  have heR:collarPowerRoot d u η w=collarPowerRoot d u η v:=by
    have h:=congrArg (Pick.φ u) he
    change Pick.φ u (Pick.φ (-u) (collarPowerRoot d u η w))=
      Pick.φ u (Pick.φ (-u) (collarPowerRoot d u η v)) at h
    simpa only [show Pick.φ u (Pick.φ (-u) (collarPowerRoot d u η w))=collarPowerRoot d u η w from
      by simpa only [neg_neg] using Pick_inverse_of_den_ne (a:=-u) (by rwa [norm_neg]) hw.2,
      show Pick.φ u (Pick.φ (-u) (collarPowerRoot d u η v))=collarPowerRoot d u η v from
      by simpa only [neg_neg] using Pick_inverse_of_den_ne (a:=-u) (by rwa [norm_neg]) hv.2] using h
  have hη0:η ≠ 0:=norm_ne_zero_iff.1 (hη.trans_ne one_ne_zero)
  unfold collarPowerRoot at heR
  simp only [div_pow,hPow] at heR
  exact (div_left_inj₀ hη0).mp (mul_right_cancel₀ (exp_ne_zero _) heR)

/-- Full closed unit collar belongs to the true extended domain,
and has exact physical circle values at the outer boundary. -/
theorem actual_closed_collar_covered {d:ℕ}(hd:0 < d){ρ:ℝ}(hρ:0 ≤ ρ)(hρ₁:ρ < 1)
    {u η:ℂ}(hu:‖u‖^d ≤ ρ)(hη:‖η‖=1)
    {w:ℂ}(hw:ρ < ‖w‖^d)(hw₁:‖w‖ ≤ 1):
    w∈extendedDomain d ρ u η∧‖markedCollar d u η w‖ ≤ 1∧
      (‖w‖=1→‖markedCollar d u η w‖=1):=by
  have hs:ρ*‖w‖^d < 1:=by
    calc _ ≤ ρ*1:=mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hw₁) hρ
         _ < 1:=by simpa using hρ₁
  have hP:=actual_wide_collar_power hd hρ hρ₁ hu hη hw hs
  have hu₁:‖u‖ < 1:=by
    by_contra! h
    exact not_lt_of_ge ((one_le_pow₀ h (n:=d)).trans hu) hρ₁
  have ha:‖-((-u)^d)‖ < 1:=by rw [norm_neg,norm_pow,norm_neg];exact hu.trans_lt hρ₁
  have hs₁:‖(w/η)^d‖ ≤ 1:=by rw [norm_pow,norm_div,hη,div_one];exact pow_le_one₀ (norm_nonneg _) hw₁
  have hN:‖collarPowerRoot d u η w‖^d=‖Pick.φ (-((-u)^d)) ((w/η)^d)‖:=by rw [←norm_pow,hP]
  have hN₁:‖collarPowerRoot d u η w‖ ≤ 1:=by
    by_contra! h
    exact not_lt_of_ge ((Pick_norm_le_one_closed ha hs₁)) (hN ▸ one_lt_pow₀ h hd.ne')
  refine ⟨⟨⟨hw,hs⟩,Pick_den_closed (by rwa [norm_neg]) hN₁⟩,Pick_norm_le_one_closed (by rwa [norm_neg]) hN₁,?_⟩
  intro hwEq
  have hsEq:‖(w/η)^d‖=1:=by rw [norm_pow,norm_div,hη,div_one,hwEq,one_pow]
  have hNpow:‖collarPowerRoot d u η w‖^d=1:=hN.trans (Pick_norm_eq_one_circle ha hsEq)
  have hNE:‖collarPowerRoot d u η w‖=1:=by
    by_contra h
    exact (pow_lt_one₀ (norm_nonneg _) (lt_of_le_of_ne hN₁ h) hd.ne').ne hNpow
  exact Pick_norm_eq_one_circle (by rwa [norm_neg]) hNE

theorem actual_wide_root_holo {d:ℕ}(hd:0 < d){ρ:ℝ}(hρ:0 ≤ ρ)(hρ₁:ρ < 1)
    {u η:ℂ}(hu:‖u‖^d ≤ ρ)(hη:‖η‖=1):
    DifferentiableOn ℂ (collarPowerRoot d u η) (wideDomain d ρ):=by
  have hu₁:‖u‖ < 1:=by
    by_contra! h
    exact not_lt_of_ge ((one_le_pow₀ h (n:=d)).trans hu) hρ₁
  let a:=(-u)^d
  let s:ℂ→ℂ:=fun w=>(w/η)^d
  have hsD:Differentiable ℂ s:=(differentiable_id.div_const η).pow d
  have ha:‖a‖ ≤ ρ:=by dsimp [a];simpa only [norm_pow,norm_neg] using hu
  have hsn(w:ℂ):‖s w‖=‖w‖^d:=by dsimp [s];rw [norm_pow,norm_div,hη,div_one]
  have hs0(w:ℂ)(hw:w∈wideDomain d ρ):s w ≠ 0:=
    norm_ne_zero_iff.1 (ne_of_gt ((hρ.trans_lt hw.1).trans_eq (hsn w).symm))
  have hArg(w:ℂ)(hw:w∈wideDomain d ρ):
      (1+a/s w)∈slitPlane∧(1+conj a*s w)∈slitPlane:=by
    constructor <;> apply Or.inl <;> apply one_add_re_pos_of_norm_lt
    · rw [norm_div,div_lt_one (norm_pos_iff.2 (hs0 w hw)),hsn]
      exact ha.trans_lt hw.1
    · rw [norm_mul,norm_conj]
      rw [hsn]
      exact (mul_le_mul_of_nonneg_right ha (pow_nonneg (norm_nonneg w) d)).trans_lt hw.2
  have hRoot:DifferentiableOn ℂ (collarPowerRoot d u η) (wideDomain d ρ):=by
    intro w hw
    have hX:DifferentiableAt ℂ (fun x=>1+a/s x) w:=
      (differentiableAt_const (c:=(1:ℂ))).add
        ((differentiableAt_const (c:=a)).div (hsD w) (hs0 w hw))
    have hY:DifferentiableAt ℂ (fun x=>1+conj a*s x) w:=
      (differentiableAt_const (c:=(1:ℂ))).add ((hsD w).const_mul _)
    have hL:=((differentiableAt_log (hArg w hw).1).comp w hX).sub
      ((differentiableAt_log (hArg w hw).2).comp w hY)
    have h: DifferentiableAt ℂ (collarPowerRoot d u η) w:=
      (differentiableAt_id.div_const η).mul ((hL.div_const (d:ℂ)).cexp)
    exact h.differentiableWithinAt
  exact hRoot


theorem actual_extended_collar_holo {d:ℕ}(hd:0 < d){ρ:ℝ}(hρ:0 ≤ ρ)(hρ₁:ρ < 1)
    {u η:ℂ}(hu:‖u‖^d ≤ ρ)(hη:‖η‖=1):
    DifferentiableOn ℂ (markedCollar d u η) (extendedDomain d ρ u η):=by
  have hO:IsOpen (wideDomain d ρ):=(isOpen_lt continuous_const (continuous_norm.pow d)).inter
    (isOpen_lt (continuous_const.mul (continuous_norm.pow d)) continuous_const)
  have hRoot:=actual_wide_root_holo hd hρ hρ₁ hu hη
  intro w hw
  have hD:=hRoot.differentiableAt (hO.mem_nhds hw.1)
  unfold markedCollar Pick.φ
  exact ((hD.sub_const (-u)).div ((hD.const_mul (conj (-u))).const_sub 1) hw.2).differentiableWithinAt

end GeneralMultibrot.ActualAKLSExtendedBlaschke

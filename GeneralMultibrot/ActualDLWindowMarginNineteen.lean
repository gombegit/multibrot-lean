/-
Exact strengthened margin for the ±18 ordinary return band.
A physical marker sector's left endpoint may be up to one
additional turn before the integer anchor. The chosen long
depth 3q+10 therefore supplies the STRICT margin 19, not
merely 18, at the deepest window 2q+2.
-/
module
public import GeneralMultibrot.BoundedMarkingCore
public import GeneralMultibrot.ActualCoLandingPeriod
public import GeneralMultibrot.ActualDynamicalRayOrder
public import GeneralMultibrot.ActualFixedPortraitTransitive
@[expose] public section
noncomputable section
open Set Function
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualRayReturnOrder
namespace GeneralMultibrot.ActualDLWindowMarginNineteen
set_option maxHeartbeats 1200000

theorem actual_bounded_turn_gap_nineteen (d q s:ℕ)(hd:2≤d)(hq:0<q)(hs:3*q+10≤s):
    (19:ℝ)*((d:ℝ)^q-1)*(d:ℝ)^(2*q+2)<(d:ℝ)^s:=by
  have hdp:0<d:=by omega
  have h8:19<d^8:=(show 19<2^8 by decide).trans_le (Nat.pow_le_pow_left hd 8)
  have hN:19*(d^q-1)*d^(2*q+2)<d^s:=calc
    19*(d^q-1)*d^(2*q+2)≤19*d^q*d^(2*q+2):=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _<d^8*d^q*d^(2*q+2):=Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_right h8 (Nat.pow_pos hdp)) (Nat.pow_pos hdp)
    _=d^(3*q+10):=by rw[←pow_add,←pow_add];congr 1;omega
    _≤d^s:=Nat.pow_le_pow_right hdp hs
  have hdq:1<d^q:=Nat.one_lt_pow hq.ne' (by omega)
  have hcast:((19*(d^q-1)*d^(2*q+2):ℕ):ℝ)<((d^s:ℕ):ℝ):=by exact_mod_cast hN
  push_cast [Nat.cast_sub hdq.le] at hcast
  exact hcast

/-- The two true normalized endpoint phases are q-periodic and
lie on opposite sides of zero. Thus both angular margins are
at least one actual q-period lattice unit. -/
theorem actual_deep_normalized_window_margin {d q s:ℕ}(hd:2≤d)(hq:0<q)(hs:3*q+10≤s)
    {C D:ℝ}(hC:C<0)(hD:0<D)
    (hCP:(phaseAngle C)^(d^q)=phaseAngle C)(hDP:(phaseAngle D)^(d^q)=phaseAngle D):
    (C/(d:ℝ)^(2*q+2))*(d:ℝ)^s< -(18:ℝ)-1∧
      (18:ℝ)<(D/(d:ℝ)^(2*q+2))*(d:ℝ)^s:=by
  let δ:ℝ:=(d:ℝ)^q-1
  have hdR:0<(d:ℝ):=by positivity
  have hδ:0<δ:=sub_pos.mpr (one_lt_pow₀ (by exact_mod_cast (show 1<d by omega):1<(d:ℝ)) hq.ne')
  have hLat(u:ℝ)(hu:(phaseAngle u)^(d^q)=phaseAngle u):∃j:ℤ,δ*u=j:=by
    have he:phaseAngle ((d:ℝ)^q*u)=phaseAngle u:=by
      rw[show (d:ℝ)^q=((d^q:ℕ):ℝ) by norm_num,phaseAngle_pow,hu]
    obtain ⟨j,hj⟩:=phaseAngle_eq_iff.1 he
    exact ⟨j,by dsimp[δ];linear_combination hj⟩
  obtain ⟨j,hj⟩:=hLat C hCP
  obtain ⟨k,hk⟩:=hLat D hDP
  have hj0:j<0:=by
    exact_mod_cast (show (j:ℝ)<0 by rw[←hj];exact mul_neg_of_pos_of_neg hδ hC)
  have hk0:0<k:=by
    exact_mod_cast (show (0:ℝ)<k by rw[←hk];exact mul_pos hδ hD)
  have hj1:(j:ℝ)≤-1:=by exact_mod_cast (show j≤ -1 by omega)
  have hk1:(1:ℝ)≤k:=by exact_mod_cast (show 1≤k by omega)
  have hC1:δ*C≤ -1:=by rw[hj];exact hj1
  have hD1:1≤δ*D:=by rw[hk];exact hk1
  have hP:0<(d:ℝ)^s:=pow_pos hdR _
  have hK:0<(d:ℝ)^(2*q+2):=pow_pos hdR _
  have hMargin:=actual_bounded_turn_gap_nineteen d q s hd hq hs
  change (19:ℝ)*δ*(d:ℝ)^(2*q+2)<(d:ℝ)^s at hMargin
  constructor
  · rw[div_mul_eq_mul_div₀]
    apply (div_lt_iff₀ hK).2
    by_contra! hn
    have hMul:=mul_le_mul_of_nonneg_right hC1 hP.le
    have hMul2:=mul_le_mul_of_nonneg_left hn hδ.le
    nlinarith [hMargin,hMul,hMul2]
  · rw[div_mul_eq_mul_div₀]
    apply (lt_div_iff₀ hK).2
    by_contra! hn
    have hMul:=mul_le_mul_of_nonneg_right hD1 hP.le
    have hMul2:=mul_le_mul_of_nonneg_left hn hδ.le
    nlinarith [hMargin,hMul,hMul2]

/-- All actual incident phases of the true fixed dividing mark
are on the same q-period portrait, so the beta-side adjacent
endpoints automatically lie on the same actual periodic lattice. -/
theorem actual_deep_fixed_portrait_window_margin {d q s:ℕ}(hd:2≤d)(hq:0<q)(hs:3*q+10≤s)
    {c a:ℂ}(hc:c∈multibrotSet d)(ha:a≠0)(hFix:criticalIter d c a=a)(hMu:cycleMultiplier d c a 1≠0)
    {A C D:ℝ}(hA:A∈landingAngles d hd c a)(hAP:(phaseAngle A)^(d^q)=phaseAngle A)
    (hCL:C∈landingAngles d hd c a)(hDL:D∈landingAngles d hd c a)(hC:C<0)(hD:0<D):
    (C/(d:ℝ)^(2*q+2))*(d:ℝ)^s< -(18:ℝ)-1∧
      (18:ℝ)<(D/(d:ℝ)^(2*q+2))*(d:ℝ)^s:=by
  have hPer:∀u∈landingAngles d hd c a,(phaseAngle u)^(d^q)=phaseAngle u:=by
    intro u hu
    obtain ⟨j,hj⟩:=actual_fixed_portrait_transitive hd hq hc ha hFix hMu hA hAP u hu
    rw[hj,←pow_mul,mul_comm (d^j) (d^q),pow_mul,hAP]
  exact actual_deep_normalized_window_margin hd hq hs hC hD (hPer C hCL) (hPer D hDL)

theorem actual_long_window_marker_bound {d q s:ℕ}(hd:2≤d)(hq:2≤q)(hs:3*q+10≤s):
    2*18<d^s∧2*q+2≤s:=by
  have h8:36<d^8:=(show 36<2^8 by decide).trans_le (Nat.pow_le_pow_left hd 8)
  exact ⟨h8.trans_le (Nat.pow_le_pow_right (by omega:0<d) (by omega:8≤s)),by omega⟩

end GeneralMultibrot.ActualDLWindowMarginNineteen

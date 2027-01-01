/- Exact absolute base-d preperiod of a genuine inner gap endpoint.
The geometric branch label appears as an integer; no binary-specific
digit or primitive-root assumption is made. -/
module
public import GeneralMultibrot.ActualCoLandingPeriod
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
namespace GeneralMultibrot.ActualNarrowGapPreperiod

/-- Among periodic points for the map z↦z^d, taking the dth power
does not alter a known period of the image. -/
theorem periodic_power_predecessor {d n s:ℕ}(hs:0<s){w:ℂ}
    (hPer:w^(d^s)=w)(hImg:(w^d)^(d^n)=w^d):
    w^(d^n)=w := by
  have hsEq:s=(s-1)+1:=by omega
  have h := congrArg (fun z:ℂ=>z^(d^(s-1))) hImg
  have hL : ((w^d)^(d^n))^(d^(s-1))=(w^(d^s))^(d^n):=by
    rw [←pow_mul,←pow_mul,←pow_mul]
    rw [Nat.mul_comm (d^n) (d^(s-1)),←Nat.mul_assoc,
      Nat.mul_comm d (d^(s-1)),←pow_succ,←hsEq]
  have hR : (w^d)^(d^(s-1))=w^(d^s):=by
    rw [←pow_mul,Nat.mul_comm d,←pow_succ,←hsEq]
  rw [hL,hR,hPer] at h
  exact h

/-- The exact preperiod equals m for an inverse endpoint whose last
absolute digit differs from the cyclic predecessor of the periodic tail. -/
theorem exact_gap_endpoint_preperiod {d n m:ℕ}(hd:2≤d)(hn:0<n)(hm:0<m)
    {b θ:ℝ}{J K:ℤ}
    (hb:((d:ℝ)^n-1)*b=(K:ℝ))
    (hθ:(d:ℝ)^m*θ=b+(J:ℝ))
    (hneq:¬ (d:ℤ) ∣ J-K):
    (phaseAngle θ)^(d^m)=phaseAngle b ∧
    (phaseAngle b)^(d^n)=phaseAngle b ∧
    ∀ j:ℕ,j<m→∀ s:ℕ,0<s→
      ((phaseAngle θ)^(d^j))^(d^s)≠(phaseAngle θ)^(d^j) := by
  have hbP:(phaseAngle b)^(d^n)=phaseAngle b:=by
    rw [←phaseAngle_pow]
    apply phaseAngle_eq_iff.2
    refine ⟨K,?_⟩
    push_cast
    linarith
  have hθP:(phaseAngle θ)^(d^m)=phaseAngle b:=by
    rw [←phaseAngle_pow]
    apply phaseAngle_eq_iff.2
    exact ⟨J,by exact_mod_cast hθ⟩
  refine ⟨hθP,hbP,?_⟩
  intro j hj s hs hEarlier
  let w:ℂ:=(phaseAngle θ)^(d^(m-1))
  have hjm:j≤m-1:=by omega
  have hjEq:m-1=j+(m-1-j):=by omega
  have hwEq:w=((phaseAngle θ)^(d^j))^(d^(m-1-j)):=by
    unfold w
    rw [←pow_mul,←pow_add,←hjEq]
  have hwPer:w^(d^s)=w:=by
    rw [hwEq,←pow_mul,Nat.mul_comm, pow_mul,hEarlier]
  have hmEq:m=(m-1)+1:=by omega
  have hwD:w^d=phaseAngle b:=by
    unfold w
    rw [←pow_mul,←pow_succ,←hmEq,hθP]
  have hwP:w^(d^n)=w:=periodic_power_predecessor hs hwPer (by rw [hwD,hbP])
  have hwAngle:w=phaseAngle ((d:ℝ)^(m-1)*θ):=by
    unfold w
    rw [←phaseAngle_pow]
    push_cast
    rfl
  rw [hwAngle,←phaseAngle_pow] at hwP
  obtain ⟨t,ht⟩:=phaseAngle_eq_iff.1 hwP
  push_cast at ht
  have hdPow:(d:ℝ)^(m-1)*(d:ℝ)=(d:ℝ)^m:=by rw [←pow_succ,←hmEq]
  have hIntR: (K:ℝ)+((d:ℝ)^n-1)*(J:ℝ)=(d:ℝ)*(t:ℝ):=by
    calc
      _ = ((d:ℝ)^n-1)*(b+(J:ℝ)) := by rw [←hb]; ring
      _ = ((d:ℝ)^n-1)*((d:ℝ)^m*θ) := by rw [hθ]
      _ = (d:ℝ)*((d:ℝ)^n*((d:ℝ)^(m-1)*θ)-((d:ℝ)^(m-1)*θ)) := by rw [←hdPow]; ring
      _ = _ := by rw [ht]; ring
  have hInt: K+((d:ℤ)^n-1)*J=(d:ℤ)*t:=by exact_mod_cast hIntR
  have hnEq:n=(n-1)+1:=by omega
  have hPow:(d:ℤ)^n=(d:ℤ)^(n-1)*(d:ℤ):=by rw [←pow_succ,←hnEq]
  apply hneq
  refine ⟨(d:ℤ)^(n-1)*J-t,?_⟩
  rw [hPow] at hInt
  linarith [show (d:ℤ)*((d:ℤ)^(n-1)*J-t)=(d:ℤ)^(n-1)*(d:ℤ)*J-(d:ℤ)*t by ring]

/-- Prefixing any full n-digit blocks changes the integer label by a
multiple of d, hence preserves the last-digit obstruction. -/
theorem prefix_preserves_gap_digit {d n:ℕ}(hn:0<n){J K P:ℤ}
    (h:¬ (d:ℤ) ∣ J-K) :
    ¬ (d:ℤ) ∣ (J+(d:ℤ)^n*P)-K := by
  intro h'
  obtain ⟨a,ha⟩:=h'
  apply h
  refine ⟨a-(d:ℤ)^(n-1)*P,?_⟩
  have hnEq:n=(n-1)+1:=by omega
  rw [hnEq,pow_succ] at ha
  linarith [show (d:ℤ)*(a-(d:ℤ)^(n-1)*P)=(d:ℤ)*a-(d:ℤ)^(n-1)*(d:ℤ)*P by ring]

end GeneralMultibrot.ActualNarrowGapPreperiod

/- The complex normalized return has exactly the positive-real
criticalMultiplier at zero, so its unit rotation is the actual
multiplier argument, not an arbitrary direction. -/
module
public import GeneralMultibrot.UnboundedSiblingBlaschkeCircle
public import GeneralMultibrot.UnboundedSiblingBlaschkeModel
public import GeneralMultibrot.BasinCriticalRadius
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedSiblingReturnMultiplier
open UnboundedComplexTransfer UnboundedSiblingBlaschkePolynomials
open BasinCriticalRadius ActualBasinBlaschke
set_option maxHeartbeats 1800000

theorem complex_return_zero_deriv {d:ℕ} (hd:2≤d) {t:ℝ} (ht:0≤t) (ht1:t<1):
    HasDerivAt (complexReturn d (t:ℂ)) (criticalMultiplier d t:ℂ) 0:=by
  have htD:‖(t:ℂ)‖<1:=by rw [Complex.norm_real,Real.norm_of_nonneg ht];exact ht1
  have ht2:0<1-t^(2*d):=sub_pos.2 (pow_lt_one₀ ht ht1 (by omega))
  have htd:0<1-t^d:=sub_pos.2 (pow_lt_one₀ ht ht1 (by omega))
  have hM: (-m (t:ℂ):ℂ→ℂ)=mobius (t:ℂ):=by
    funext z
    change -m _ z=mobius _ z
    unfold m mobius
    rw [Complex.conj_ofReal,←neg_div,neg_sub]
  have hInner:HasDerivAt (mobius (t:ℂ)) ((t:ℂ)^2-1) 0:=by
    have h:HasDerivAt (m (t:ℂ)) ((1-(starRingEnd ℂ) (t:ℂ)*(t:ℂ))/(1-(starRingEnd ℂ) (t:ℂ)*0)^2) 0:=
      moebius_hasDeriv htD (z:=0) (by simp)
    have hh:=h.neg
    rw [hM] at hh
    convert hh using 1
    simp [Complex.conj_ofReal]
    ring
  have hInner0:mobius (t:ℂ) 0=t:=by simp [mobius]
  let a:ℂ:=(t:ℂ)^d
  have ha1:‖a‖<1:=by dsimp [a];rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) htD (by omega)
  have haReal:(starRingEnd ℂ) a=a:=by dsimp [a];simp
  have haDen:1-a^2≠0:=by
    intro h
    have he:((1-t^(2*d):ℝ):ℂ)=1-a^2:=by push_cast;dsimp [a];rw [pow_mul];ring
    rw [←he] at h
    exact ht2.ne' (by exact_mod_cast h)
  have hOuterM:(-m a:ℂ→ℂ)=mobius a:=by
    funext z
    change -m _ z=mobius _ z
    unfold m mobius
    rw [haReal,←neg_div,neg_sub]
  have hOuter:HasDerivAt (mobius a) (-(1-a^2)⁻¹) a:=by
    have h:HasDerivAt (m a) ((1-(starRingEnd ℂ) a*a)/(1-(starRingEnd ℂ) a*a)^2) a:=
      moebius_hasDeriv ha1 ha1.le
    have hh:=h.neg
    rw [hOuterM,haReal,←pow_two] at hh
    convert hh using 1
    field_simp [haDen]
  have hPow:HasDerivAt (fun z=>mobius (t:ℂ) z^d)
    ((d:ℂ)*(t:ℂ)^(d-1)*((t:ℂ)^2-1)) 0:=by
    convert hInner.pow d using 1
    rw [hInner0]
  have hPoint:(fun z=>mobius (t:ℂ) z^d) 0=a:=by dsimp [a];rw [hInner0]
  have hRet:=hOuter.comp_of_eq 0 hPow hPoint.symm
  have hReal:
      criticalMultiplier d t=(d:ℝ)*t^(d-1)*(1-t^2)/(1-t^(2*d)):=by
    symm
    apply criticalMultiplier_eq hd ht ht1
    field_simp [ht2.ne']
  have hD:HasDerivAt (complexReturn d (t:ℂ))
      ((-(1-a^2)⁻¹)*((d:ℂ)*(t:ℂ)^(d-1)*((t:ℂ)^2-1))) 0:=by
    convert hRet using 1
    rfl
  convert hD using 1
  rw [hReal]
  push_cast
  dsimp [a]
  have he:(t:ℂ)^(2*d)=((t:ℂ)^d)^2:=by rw [Nat.mul_comm 2 d,pow_mul]
  rw [he]
  field_simp [haDen]
  <;> ring

end GeneralMultibrot.UnboundedSiblingReturnMultiplier

/- A literal continuous angular lift of the genuine real-radius
Blaschke return with any fixed rotation. This avoids arbitrary
tracking of a finite set of roots. -/
module
public import GeneralMultibrot.UnboundedSiblingBlaschkeModel
public import GeneralMultibrot.UnboundedSiblingBlaschkeAngular
public import GeneralMultibrot.ActualCoLandingPeriod
public import GeneralMultibrot.BasinBlaschkeReal
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedSiblingCircleLift
open GeneralMultibrot.UnboundedComplexTransfer
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.UnboundedSiblingBlaschkePolynomials
open GeneralMultibrot.UnboundedSiblingBlaschkeModel GeneralMultibrot.BasinBlaschkeReal
set_option maxHeartbeats 2800000

lemma phase_add (a b:ℝ):phaseAngle (a+b)=phaseAngle a*phaseAngle b:=by
  unfold phaseAngle
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring
lemma phase_neg (a:ℝ):phaseAngle (-a)=(phaseAngle a)⁻¹:=by
  unfold phaseAngle
  rw [←Complex.exp_neg]
  congr 1
  push_cast
  ring
lemma phase_half:phaseAngle (1/2)=-1:=by
  unfold phaseAngle
  rw [show (2*π*(1/2):ℝ)=π by ring,exp_pi_mul_I]

def mobiusLift (t x:ℝ):ℝ:=x+1/2-(Complex.arg (1-(t:ℂ)*phaseAngle x))/π

lemma right_factor {t:ℝ} (ht:0≤t) (ht1:t<1) (x:ℝ):
    0<(1-(t:ℂ)*phaseAngle x).re:=by
  have hN:=Complex.abs_re_le_norm (phaseAngle x)
  rw [norm_phaseAngle] at hN
  have hRe:(phaseAngle x).re≤1:=(le_abs_self _).trans hN
  simp
  have h:=mul_le_mul_of_nonneg_left hRe ht
  linarith

lemma mobiusLift_phase {t:ℝ} (ht:0≤t) (ht1:t<1) (x:ℝ):
    phaseAngle (mobiusLift t x)=mobius (t:ℂ) (phaseAngle x):=by
  let z:=phaseAngle x
  let w:ℂ:=1-(t:ℂ)*z
  have hz:‖z‖=1:=norm_phaseAngle x
  have hwR:0<w.re:=right_factor ht ht1 x
  have hw0:w≠0:=by intro h;simp [h] at hwR
  have hwN:((‖w‖:ℝ):ℂ)≠0:=by exact_mod_cast norm_ne_zero_iff.2 hw0
  have hz1:(starRingEnd ℂ) z*z=1:=by rw [conj_mul_norm_sq,hz];norm_num
  have hPolar:Complex.exp ((Complex.arg w:ℂ)*I)=w/(‖w‖:ℂ):=by
    have hh:=norm_mul_exp_arg_mul_I w
    apply (eq_div_iff hwN).2
    simpa [mul_comm] using hh
  have hConjExp:Complex.exp (-(Complex.arg w:ℂ)*I)=(starRingEnd ℂ) w/(‖w‖:ℂ):=by
    have hh:=congrArg (starRingEnd ℂ) hPolar
    rw [←Complex.exp_conj] at hh
    simpa [map_mul,map_div,Complex.conj_ofReal,Complex.conj_I,mul_neg,neg_mul] using hh
  have hArg:phaseAngle (-(Complex.arg w)/π)=(starRingEnd ℂ) w/w:=by
    unfold phaseAngle
    have he:((2*π*(-Complex.arg w/π):ℝ):ℂ)*I=
        (-(Complex.arg w:ℂ)*I) + (-(Complex.arg w:ℂ)*I):=by
      push_cast
      field_simp [Real.pi_ne_zero]
      <;> ring
    rw [he,Complex.exp_add,hConjExp]
    have hh:(starRingEnd ℂ) w*w=(‖w‖:ℂ)^2:=by simpa using conj_mul_norm_sq w
    rw [div_mul_div_comm]
    apply (div_eq_div_iff (mul_ne_zero hwN hwN) hw0).2
    calc
      _=(starRingEnd ℂ) w*((starRingEnd ℂ) w*w):=by ring
      _=_:=by rw [hh];ring
  rw [mobiusLift,sub_eq_add_neg,←neg_div,phase_add,phase_add,phase_half]
  change z*(-1)*phaseAngle (-(Complex.arg w)/π)=_
  rw [hArg]
  change z*(-1)*((starRingEnd ℂ) w/w)=((t:ℂ)-z)/w
  have hh:z*(starRingEnd ℂ) w=z-(t:ℂ):=by
    dsimp [w]
    rw [map_sub,map_one,map_mul,Complex.conj_ofReal,mul_sub,mul_one]
    calc z-z*((t:ℂ)*(starRingEnd ℂ) z)=z-(t:ℂ)*((starRingEnd ℂ) z*z):=by ring
         _=z-(t:ℂ):=by rw [hz1,mul_one]
  rw [←mul_div_assoc,mul_neg,mul_one,neg_mul,hh,neg_sub]

lemma mobiusLift_turn (t x:ℝ) (j:ℤ):mobiusLift t (x+j)=mobiusLift t x+j:=by
  unfold mobiusLift
  rw [phaseAngle_add_int]
  ring

def liftReturn (d:ℕ) (θ t x:ℝ):ℝ:=θ+mobiusLift (t^d) ((d:ℝ)*mobiusLift t x)

lemma liftReturn_phase {d:ℕ} (θ:ℝ) {t:ℝ} (ht:0≤t) (ht1:t<1) (hd:0<d) (x:ℝ):
    phaseAngle (liftReturn d θ t x)=phaseAngle θ*complexReturn d (t:ℂ) (phaseAngle x):=by
  rw [liftReturn,phase_add,mobiusLift_phase (pow_nonneg ht _) (pow_lt_one₀ ht ht1 hd.ne'),phaseAngle_pow,
    mobiusLift_phase ht ht1]
  simp only [complexReturn,ofReal_pow]

lemma liftReturn_turn (d:ℕ) (θ t x:ℝ) (j:ℤ):
    liftReturn d θ t (x+j)=liftReturn d θ t x+(d:ℤ)*j:=by
  unfold liftReturn
  rw [mobiusLift_turn]
  have he:(d:ℝ)*(mobiusLift t x+(j:ℝ))=(d:ℝ)*mobiusLift t x+(((d:ℤ)*j:ℤ):ℝ):=by push_cast;ring
  rw [he,mobiusLift_turn]
  push_cast
  ring

lemma mobiusLift_continuousAt {t:ℝ} (ht:0≤t) (ht1:t<1) (x:ℝ):
    ContinuousAt (fun p:ℝ×ℝ=>mobiusLift p.1 p.2) (t,x):=by
  have hW:Continuous (fun p:ℝ×ℝ=>(1:ℂ)-(p.1:ℂ)*phaseAngle p.2):=by unfold phaseAngle;fun_prop
  have hAc:ContinuousAt Complex.arg (1-(t:ℂ)*phaseAngle x):=continuousAt_arg (Or.inl (right_factor ht ht1 x))
  have hA:ContinuousAt (fun p:ℝ×ℝ=>(1-(p.1:ℂ)*phaseAngle p.2).arg) (t,x):=
    ContinuousAt.comp (g:=Complex.arg) (f:=fun p:ℝ×ℝ=>(1:ℂ)-(p.1:ℂ)*phaseAngle p.2) hAc hW.continuousAt
  unfold mobiusLift
  exact ((continuous_snd.continuousAt.add_const (1/2)).sub (hA.div_const π))

lemma liftReturn_continuousAt {d:ℕ} (hd:0<d) (θ:ℝ) {t:ℝ} (ht:0≤t) (ht1:t<1) (x:ℝ):
    ContinuousAt (fun p:ℝ×ℝ=>liftReturn d θ p.1 p.2) (t,x):=by
  have hm:=mobiusLift_continuousAt ht ht1 x
  have hA:=mobiusLift_continuousAt (pow_nonneg ht _) (pow_lt_one₀ ht ht1 hd.ne') ((d:ℝ)*mobiusLift t x)
  have htX:ContinuousAt (fun p:ℝ×ℝ=>(p.1^d,(d:ℝ)*mobiusLift p.1 p.2)) (t,x):=
    (continuous_fst.continuousAt.pow d).prodMk (hm.const_mul (d:ℝ))
  have hh:ContinuousAt (fun p:ℝ×ℝ=>mobiusLift (p.1^d) ((d:ℝ)*mobiusLift p.1 p.2)) (t,x):=
    ContinuousAt.comp (g:=fun p:ℝ×ℝ=>mobiusLift p.1 p.2) (f:=fun p:ℝ×ℝ=>(p.1^d,(d:ℝ)*mobiusLift p.1 p.2)) hA htX
  exact continuousAt_const.add hh

end GeneralMultibrot.UnboundedSiblingCircleLift

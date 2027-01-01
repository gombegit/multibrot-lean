/- Exact rotating complex Blaschke disk return at a genuinely
nonzero attracting multiplier, with its actual critical radius. -/
module
public import GeneralMultibrot.ActualRadialModelData
public import GeneralMultibrot.UnboundedComplexTransfer
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedActualComplexBasinFactor
open GeneralMultibrot.BasinBlaschkeReal GeneralMultibrot.BasinCriticalRadius
open GeneralMultibrot.ActualBasinBlaschke GeneralMultibrot.ActualRadialModelData
open GeneralMultibrot.UnboundedComplexTransfer GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.FatouComponentCover
set_option maxHeartbeats 2500000

/-- Complex multiplier version of the actual positive-radius
normalization. The rotation factor is not dropped. -/
theorem actual_rotating_factor_direction {d:ℕ} (hd:2≤d) {u v χ:ℂ} {B:ℂ→ℂ}
    (hu:‖u‖<1) (hv:‖v‖<1) (hχ:‖χ‖=1) (hV:-v=χ*(-u)^d)
    (hBh:DifferentiableOn ℂ B (ball 0 1)) (hB0:B 0=0) (hμ:deriv B 0≠0)
    (hRel:∀ z∈ball (0:ℂ) 1,m v (B z)=χ*(m u z)^d)
    (hEq:∀ z∈ball (0:ℂ) 1,B z=m (-v) (χ*(m u z)^d)) :
    ∃ η κ:ℂ,‖η‖=1 ∧ ‖κ‖=1 ∧ 0<‖u‖ ∧
      ‖deriv B 0‖=criticalMultiplier d ‖u‖ ∧
      u=η*(‖u‖:ℂ) ∧
      ∀ z∈ball (0:ℂ) 1,B (η*z)=η*κ*complexReturn d (‖u‖:ℂ) z := by
  have hN:=blaschke_multiplier_norm hd hu hv hχ hV hBh hB0 hRel
  have hu0:0<‖u‖:=by
    by_contra! h
    have hz:‖u‖=0:=le_antisymm h (norm_nonneg _)
    rw [hz,zero_pow (by omega : 2*d≠0),zero_pow (by omega : d-1≠0)] at hN
    norm_num at hN
    exact hμ hN
  let η:=u/(‖u‖:ℂ)
  let κ:=χ*(-η)^(d-1)
  let r:ℝ:=‖u‖
  have hrC:(r:ℂ)≠0:=by exact_mod_cast hu0.ne'
  have hη:‖η‖=1:=by dsimp [η];rw [norm_div,norm_real,Real.norm_of_nonneg hu0.le,div_self hu0.ne']
  have hκ:‖κ‖=1:=by simp [κ,norm_mul,norm_pow,hχ,hη]
  have hU:u=η*(r:ℂ):=by dsimp [η,r];rw [div_mul_cancel₀ _ hrC]
  have hVeq:v=η*κ*(r^d:ℝ):=by
    have hPow:(-u)^d=(-η)^d*(r:ℂ)^d:=by rw [hU,←neg_mul,mul_pow]
    rw [hPow,show d=d-1+1 by omega,pow_succ] at hV
    dsimp [κ]
    push_cast
    rw [show d-1+1=d by omega] at hV
    linear_combination -hV
  have hrEq:‖deriv B 0‖=criticalMultiplier d ‖u‖:=criticalMultiplier_eq hd (norm_nonneg _) hu hN
  refine ⟨η,κ,hη,hκ,hu0,hrEq,hU,?_⟩
  intro z hz
  have hzD:η*z∈ball (0:ℂ) 1:=by rw [mem_ball_zero_iff,norm_mul,hη,one_mul];exact mem_ball_zero_iff.1 hz
  have hη' :(starRingEnd ℂ) η*η=1:=by rw [conj_mul_norm_sq,hη];norm_num
  have hκ' :(starRingEnd ℂ) κ*κ=1:=by rw [conj_mul_norm_sq,hκ];norm_num
  have hIn:m u (η*z)= -η*mobius (r:ℂ) z:=by
    unfold m UnboundedComplexTransfer.mobius
    rw [hU,map_mul,show (starRingEnd ℂ) (r:ℂ)=(r:ℂ) by simp]
    have he:(starRingEnd ℂ) η*(r:ℂ)*(η*z)=(r:ℂ)*z:=by linear_combination ((r:ℂ)*z)*hη'
    rw [he,←mul_div_assoc]
    congr 1
    ring
  have hκPow:χ*(-η)^d= -η*κ:=by dsimp [κ];nth_rw 1 [show d=d-1+1 by omega];rw [pow_succ];ring
  have hInPow:χ*(m u (η*z))^d= -η*κ*(mobius (r:ℂ) z)^d:=by
    rw [hIn,mul_pow,←mul_assoc,hκPow]
  rw [hEq _ hzD,hInPow]
  unfold m complexReturn UnboundedComplexTransfer.mobius
  rw [hVeq,map_neg,map_mul,map_mul,show (starRingEnd ℂ) ((r^d:ℝ):ℂ)=((r^d:ℝ):ℂ) by simp]
  push_cast
  let y:=((r:ℂ)-z)/(1-(r:ℂ)*z)
  change (-η*κ*y^d- -(η*κ*(r:ℂ)^d))/(1- -((starRingEnd ℂ) η*(starRingEnd ℂ) κ*(r:ℂ)^d)*(-η*κ*y^d))=
    η*κ*(((r:ℂ)^d-y^d)/(1-(r:ℂ)^d*y^d))
  have he: -((starRingEnd ℂ) η*(starRingEnd ℂ) κ*(r:ℂ)^d)*(-η*κ*y^d)=(r:ℂ)^d*y^d:=by
    calc _=((starRingEnd ℂ) η*η)*((starRingEnd ℂ) κ*κ)*(r:ℂ)^d*y^d:=by ring
         _=_:=by rw [hη',hκ',one_mul,one_mul]
  rw [he,←mul_div_assoc]
  congr 1
  ring

end GeneralMultibrot.UnboundedActualComplexBasinFactor

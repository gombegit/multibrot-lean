/- Private GeneralMultibrot research development.
Exact complex normalization of the actual positive-multiplier return,
not merely a restriction to the invariant real radius. -/
module
public import GeneralMultibrot.ActualRadialModelData
public import GeneralMultibrot.UnboundedComplexTransfer

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualBasinBlaschke GeneralMultibrot.BasinBlaschkeReal
open GeneralMultibrot.ActualRadialModelData GeneralMultibrot.CenterBasinChart
open GeneralMultibrot.UnboundedComplexTransfer

namespace GeneralMultibrot.ActualComplexReturnChart
set_option maxHeartbeats 750000

theorem exact_complex_return_conjugacy {d:ℕ}
    {u v χ η:ℂ} {B:ℂ→ℂ}
    (hη:‖η‖=1) (hU:u=η*(‖u‖:ℂ)) (hV:v=η*(‖u‖^d:ℝ))
    (hχ:χ*(-η)^d= -η)
    (hEq:∀ z∈ball (0:ℂ) 1,B z=m (-v) (χ*(m u z)^d)) :
    ∀ x∈ball (0:ℂ) 1,B (η*x)=η*complexReturn d (‖u‖:ℂ) x := by
  intro x hx
  let r := ‖u‖
  have hη' : (starRingEnd ℂ) η*η=1 := by rw [conj_mul_norm_sq,hη];norm_num
  have hxD : η*x∈ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_mul,hη,one_mul]
    exact mem_ball_zero_iff.mp hx
  have hIn : m u (η*x)= -η*mobius (r:ℂ) x := by
    unfold m mobius
    rw [show u=η*(r:ℂ) from hU,map_mul,show (starRingEnd ℂ) (r:ℂ)=(r:ℂ) by simp]
    have hden : (starRingEnd ℂ) η*(r:ℂ)*(η*x)=(r:ℂ)*x := by
      linear_combination ((r:ℂ)*x)*hη'
    rw [hden,←mul_div_assoc]
    congr 1
    ring
  have hInPow : χ*(m u (η*x))^d= -η*(mobius (r:ℂ) x)^d := by
    rw [hIn,mul_pow,←mul_assoc,hχ]
  rw [hEq _ hxD,hInPow]
  let y := (mobius (r:ℂ) x)^d
  let t := (r:ℂ)^d
  have hvt : v=η*t := by dsimp [t];push_cast at hV ⊢;exact hV
  have ht : (starRingEnd ℂ) t=t := by simp [t]
  change m (-v) (-η*y)=η*mobius t y
  unfold m mobius
  rw [hvt,map_neg,map_mul,ht]
  have he : -((starRingEnd ℂ) η*t)*(-η*y)=t*y := by
    linear_combination (t*y)*hη'
  rw [he,←mul_div_assoc]
  congr 1
  ring

end GeneralMultibrot.ActualComplexReturnChart

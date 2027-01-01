/- Exact full forward iterate of a genuine high exterior
marked arm; its real angular label is the literal unwrapped
power-multiplication, including all integer turns. -/
module
public import GeneralMultibrot.ActualB13RelativeExteriorArmCap
@[expose] public section
noncomputable section
open Set Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1500000

theorem actual_high_physical_arm_iterate {d:ℕ}(hd:2≤d){c y:ℂ}(hc:c∈multibrotSet d)
    {H A₀ A:ℝ}(hH:0<H)(j:ℕ):
    EqOn ((criticalIter d c)^[j]∘highPhysicalArm hd c y H A₀ A)
      (highPhysicalArm hd c ((criticalIter d c)^[j] y) ((d:ℝ)^j*H) ((d:ℝ)^j*A₀) ((d:ℝ)^j*A))
      (Icc 0 1):=by
  intro t ht
  by_cases e:t=1
  · simp[e,highPhysicalArm,Function.comp_def]
  let h:=H*min 1 (2*(1-t))
  let θ:=A₀+(A-A₀)*min 1 (2*t)
  have hPos:0<h:=mul_pos hH (lt_min zero_lt_one (by linarith[lt_of_le_of_ne ht.2 e]))
  have hEq:globalChi d hd c (exp (highLogArm H A₀ A t))=directPhysicalStrip hd c (h,θ):=by
    dsimp[highLogArm,directPhysicalStrip,rayPt,phaseAngle,h,θ]
    rw[exp_add,←ofReal_exp]
  have hEq':globalChi d hd c (exp (highLogArm ((d:ℝ)^j*H) ((d:ℝ)^j*A₀) ((d:ℝ)^j*A) t))=
      directPhysicalStrip hd c ((d:ℝ)^j*h,(d:ℝ)^j*θ):=by
    have he:highLogArm ((d:ℝ)^j*H) ((d:ℝ)^j*A₀) ((d:ℝ)^j*A) t=
      ((d:ℝ)^j*h:ℝ)+(2*Real.pi*((d:ℝ)^j*θ):ℝ)*I:=by
      dsimp[highLogArm,h,θ]
      push_cast
      ring
    rw[he,exp_add,←ofReal_exp]
    rfl
  simp only[Function.comp_def,highPhysicalArm,e,ite_false,hEq,hEq']
  exact directPhysicalStrip_iterate hd hc hPos j

end GeneralMultibrot.ActualNormalizedFilledEnd

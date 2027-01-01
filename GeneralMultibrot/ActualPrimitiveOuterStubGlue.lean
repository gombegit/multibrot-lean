/- Glue the literal first and last fine compact stubs to an exact
detoured raw middle. The two outer endpoints remain those of the
same fine blocks; the whole interior is in the finer exterior.
The physical middle is pointwise identical at the fixed thirds. -/
module
public import GeneralMultibrot.ActualPrimitiveMappedPiece
public import GeneralMultibrot.ActualPrimitiveConcRegroup
public import GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
@[expose] public section
noncomputable section
open Set Topology Function Metric unitInterval
open GeneralMultibrot.PrimitiveKahnSource GeneralMultibrot.PrimitivePhysicalSegmentDecomposition
open GeneralMultibrot.ActualPrimitiveMappedPiece
open GeneralMultibrot.ActualPrimitiveConcRegroup
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery (middleAt)
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery (clos)
namespace GeneralMultibrot.ActualPrimitiveOuterStubGlue
set_option maxHeartbeats 2200000
variable {F V₀ V₁:Set ℂ}
variable (a z m:C(I,ℂ))
variable (h0:a leftThird=m 0)(h1:m 1=z rightThird)
def leftStub:C(I,ℂ):=restrictPath a 0 leftThird
def rightStub:C(I,ℂ):=restrictPath z rightThird 1
include h0 in
lemma leftJoin:leftStub a 1=m 0:=by rw [leftStub,restrict_one,h0]
include h1 in
lemma rightJoin:m 1=rightStub z 0:=by rw [rightStub,restrict_zero,h1]
def whole:C(I,ℂ):=glue (leftStub a) m (rightStub z) (leftJoin a m h0) (rightJoin z m h1)

theorem whole_middle(u:I):whole a z m h0 h1 (clos (middleAt u))=m u:=by
  have he:clos (middleAt u)=midThird u:=Subtype.ext rfl
  rw [he]
  exact glue_mid_exact (leftJoin a m h0) (rightJoin z m h1) u

theorem whole_start:whole a z m h0 h1 0=a 0:=by
  unfold whole
  rw [glue_zero,leftStub,restrict_zero]
theorem whole_finish:whole a z m h0 h1 1=z 1:=by
  unfold whole
  rw [glue_one,rightStub,restrict_one]

variable (ha:Proper F a)(hz:Proper F z)(hm:∀t,m t∉F)
include ha hz hm in
theorem whole_proper:Proper F (whole a z m h0 h1):=by
  refine ⟨by rw [whole_start];exact ha.1,by rw [whole_finish];exact hz.2.1,?_⟩
  intro t ht0 ht1
  unfold whole
  rcases glue_cases (leftJoin a m h0) (rightJoin z m h1) t with ⟨u,hu,hu0⟩|⟨u,hu⟩|⟨u,hu,hu1⟩ <;> rw [hu]
  · change a (lerpParam 0 leftThird u)∉F
    have huPos:0<(u:ℝ):=lt_of_le_of_ne u.property.1 (fun he=>hu0 ht0 (Subtype.ext he.symm))
    have hti:0<(lerpParam 0 leftThird u:ℝ)∧(lerpParam 0 leftThird u:ℝ)<1:=by
      change 0<(1-(u:ℝ))*0+(u:ℝ)*(1/3)∧(1-(u:ℝ))*0+(u:ℝ)*(1/3)<1
      constructor <;> nlinarith [u.property.2]
    exact ha.2.2 _ (fun he=>hti.1.ne' (congrArg Subtype.val he)) (fun he=>hti.2.ne (congrArg Subtype.val he))
  · exact hm u
  · change z (lerpParam rightThird 1 u)∉F
    have huLt:(u:ℝ)<1:=lt_of_le_of_ne u.property.2 (fun he=>hu1 ht1 (Subtype.ext he))
    have hti:0<(lerpParam rightThird 1 u:ℝ)∧(lerpParam rightThird 1 u:ℝ)<1:=by
      change 0<(1-(u:ℝ))*(2/3)+(u:ℝ)*1∧(1-(u:ℝ))*(2/3)+(u:ℝ)*1<1
      constructor <;> nlinarith [u.property.1]
    exact hz.2.2 _ (fun he=>hti.1.ne' (congrArg Subtype.val he)) (fun he=>hti.2.ne (congrArg Subtype.val he))

variable (haL:∀t:I,(t:ℝ)≤leftThird→a t∈V₀)
variable (hzR:∀t:I,(rightThird:ℝ)≤t→z t∈V₁)
include haL in
theorem whole_left_stub(t:I)(ht:(t:ℝ)≤1/3):whole a z m h0 h1 t∈V₀:=by
  let u:I:=⟨3*(t:ℝ),mul_nonneg (by norm_num) t.property.1,by linarith⟩
  have hEq:t=firstThird u:=by apply Subtype.ext;change (t:ℝ)=3*(t:ℝ)/3;ring
  rw [hEq]
  change glue (leftStub a) m (rightStub z) (leftJoin a m h0) (rightJoin z m h1) (firstThird u)∈V₀
  rw [glue_first]
  change a (lerpParam 0 leftThird u)∈V₀
  apply haL
  change (1-(u:ℝ))*0+(u:ℝ)*(1/3)≤1/3
  nlinarith [u.property.2]
include hzR in
theorem whole_right_stub(t:I)(ht:(2/3:ℝ)≤t):whole a z m h0 h1 t∈V₁:=by
  let u:I:=⟨3*(t:ℝ)-2,by linarith,by linarith [t.property.2]⟩
  have hEq:t=lastThird u:=by apply Subtype.ext;change (t:ℝ)=(2+(3*(t:ℝ)-2))/3;ring
  rw [hEq]
  change glue (leftStub a) m (rightStub z) (leftJoin a m h0) (rightJoin z m h1) (lastThird u)∈V₁
  rw [glue_last]
  change z (lerpParam rightThird 1 u)∈V₁
  apply hzR
  change (2/3:ℝ)≤(1-(u:ℝ))*(2/3)+(u:ℝ)*1
  nlinarith [u.property.1]
end GeneralMultibrot.ActualPrimitiveOuterStubGlue
#print axioms GeneralMultibrot.ActualPrimitiveOuterStubGlue.whole_proper
#print axioms GeneralMultibrot.ActualPrimitiveOuterStubGlue.whole_middle

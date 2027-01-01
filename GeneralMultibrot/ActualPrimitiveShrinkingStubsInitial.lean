/-
Exact initial three-piece glue evaluation for the independently
kernel-checked variable-time homotopy. The source glue in Kahn's
module has this literal piecewise formula.
-/
module
public import GeneralMultibrot.ActualPrimitiveShrinkingStubsCore
@[expose] public section
noncomputable section
open Set Topology Function unitInterval
open GeneralMultibrot.ActualPrimitiveShrinkingStubsCore
namespace GeneralMultibrot.ActualPrimitiveShrinkingStubsInitial
set_option maxHeartbeats 2400000
variable {X:Type*}[TopologicalSpace X]
def lerpI(a b t:I):I:=⟨(1-(t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ),by
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.2 t.property.2) a.property.1)
      (mul_nonneg t.property.1 b.property.1)
  · have hA:=mul_le_of_le_one_right (sub_nonneg.2 t.property.2) a.property.2
    have hB:=mul_le_of_le_one_right t.property.1 b.property.2
    linarith⟩
def initialEval (first last:Piece (S:=X))(b:C(I,X))(t:I):X:=
  if 3*(t:ℝ)-1≤0 then first.a (lerpI 0 first.l (projIcc 0 1 zero_le_one (3*(t:ℝ)-1+1))) else
    if 3*(t:ℝ)-1≤1 then b (projIcc 0 1 zero_le_one (3*(t:ℝ)-1)) else
      last.a (lerpI last.r 1 (projIcc 0 1 zero_le_one (3*(t:ℝ)-1-1)))

theorem actual_initial_eval (first last:Piece (S:=X))(H:C(I×I,X))(b:C(I,X))
    (h0:H.curry 0=b)(t:I):G first last H (0,t)=initialEval first last b t:=by
  have ha:alpha 0=1/3:=by norm_num [alpha]
  unfold G initialEval
  by_cases ht:(t:ℝ)≤1/3
  · rw [if_pos (show (t:ℝ)≤alpha 0 by rw[ha];exact ht),if_pos (show 3*(t:ℝ)-1≤0 by linarith)]
    congr 1
    apply Subtype.ext
    rw [LP_val first ht]
    have he:3*(t:ℝ)-1+1=3*(t:ℝ):=by ring
    rw [he]
    change 3*(first.l:ℝ)*(t:ℝ)=(1-(projIcc 0 1 zero_le_one (3*(t:ℝ)):ℝ))*0+
      (projIcc 0 1 zero_le_one (3*(t:ℝ)):ℝ)*(first.l:ℝ)
    have hMem:3*(t:ℝ)∈Icc 0 1:=⟨by linarith [t.property.1],by linarith⟩
    rw [projIcc_of_mem _ hMem]
    ring
  · rw [if_neg (show ¬(t:ℝ)≤alpha 0 by rw[ha];exact ht),if_neg (show ¬3*(t:ℝ)-1≤0 by linarith)]
    by_cases ht':(t:ℝ)≤2/3
    · rw [if_pos (show (t:ℝ)≤1-alpha 0 by rw[ha];linarith),if_pos (show 3*(t:ℝ)-1≤1 by linarith)]
      have he:MP 0 t=projIcc 0 1 zero_le_one (3*(t:ℝ)-1):=by
        unfold MP
        rw [ha]
        congr 1
        ring
      rw [he]
      change H.curry 0 _=_
      rw [h0]
    · rw [if_neg (show ¬(t:ℝ)≤1-alpha 0 by rw[ha];linarith),if_neg (show ¬3*(t:ℝ)-1≤1 by linarith)]
      congr 1
      apply Subtype.ext
      rw [RP_val last (lt_of_not_ge ht').le]
      have he:3*(t:ℝ)-1-1=3*(t:ℝ)-2:=by ring
      rw [he]
      change 1-3*(1-(last.r:ℝ))*(1-(t:ℝ))=
        (1-(projIcc 0 1 zero_le_one (3*(t:ℝ)-2):ℝ))*(last.r:ℝ)+(projIcc 0 1 zero_le_one (3*(t:ℝ)-2):ℝ)*1
      have hMem:3*(t:ℝ)-2∈Icc 0 1:=⟨by linarith,by linarith[t.property.2]⟩
      rw [projIcc_of_mem _ hMem]
      ring
end GeneralMultibrot.ActualPrimitiveShrinkingStubsInitial
#print axioms GeneralMultibrot.ActualPrimitiveShrinkingStubsInitial.actual_initial_eval

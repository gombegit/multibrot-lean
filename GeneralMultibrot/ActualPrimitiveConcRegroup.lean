/-
Recovered finite geometric concatenation associativity (source-only
until central Kahn dependencies recheck). The actual same ordered
trace theorem already has a separately checked finite affine warp.
-/
module
public import GeneralMultibrot.ActualPrimitiveFiniteTraceReparam
public import GeneralMultibrot.PrimitivePhysicalSegmentDecomposition
@[expose] public section
noncomputable section
open Set Topology Function unitInterval
open GeneralMultibrot.PrimitiveKahnSource GeneralMultibrot.PrimitivePhysicalSegmentDecomposition
open GeneralMultibrot.ActualPrimitiveFiniteTraceReparam
namespace GeneralMultibrot.ActualPrimitiveConcRegroup
set_option maxHeartbeats 2500000

def firstThird(u:I):I:=⟨(u:ℝ)/3,by linarith [u.property.1],by linarith [u.property.2]⟩
def midThird(u:I):I:=⟨(1+(u:ℝ))/3,by linarith [u.property.1],by linarith [u.property.2]⟩
def lastThird(u:I):I:=⟨(2+(u:ℝ))/3,by linarith [u.property.1],by linarith [u.property.2]⟩
variable {X:Type*}[TopologicalSpace X]
theorem glue_first {a e b:C(I,X)}(h1:a 1=e 0)(h2:e 1=b 0)(u:I):
    glue a e b h1 h2 (firstThird u)=a u:=by
  change g3 a e b (3*((u:ℝ)/3)-1)=a u
  rw [show 3*((u:ℝ)/3)-1=-(σ u:ℝ) by simp;ring,g3_neg]
  simp
theorem glue_mid_exact {a e b:C(I,X)}(h1:a 1=e 0)(h2:e 1=b 0)(u:I):
    glue a e b h1 h2 (midThird u)=e u:=by
  change g3 a e b (3*((1+(u:ℝ))/3)-1)=e u
  rw [show 3*((1+(u:ℝ))/3)-1=(u:ℝ) by ring]
  exact g3_mid u h1
theorem glue_last {a e b:C(I,X)}(h1:a 1=e 0)(h2:e 1=b 0)(u:I):
    glue a e b h1 h2 (lastThird u)=b u:=by
  change g3 a e b (3*((2+(u:ℝ))/3)-1)=b u
  rw [show 3*((2+(u:ℝ))/3)-1=1+(u:ℝ) by ring]
  exact g3_pos u h2

def TRight(k:ℕ):ℝ:=match k with
  | 0 => 0|1=>1/3|2=>2/3|3=>7/9|4=>8/9|_=>1
def TMid(k:ℕ):ℝ:=match k with
  | 0 => 0|1=>1/3|2=>4/9|3=>5/9|4=>2/3|_=>1
def TLeft(k:ℕ):ℝ:=match k with
  | 0 => 0|1=>1/9|2=>2/9|3=>1/3|4=>2/3|_=>1

lemma right_inc:∀a b:ℕ,a<b→b≤5→TRight a<TRight b:=by
  intro a b hab hb
  have ha:a≤5:=hab.le.trans hb
  interval_cases a <;> interval_cases b <;> norm_num [TRight] at *
lemma mid_inc:∀a b:ℕ,a<b→b≤5→TMid a<TMid b:=by
  intro a b hab hb
  have ha:a≤5:=hab.le.trans hb
  interval_cases a <;> interval_cases b <;> norm_num [TMid] at *
lemma left_inc:∀a b:ℕ,a<b→b≤5→TLeft a<TLeft b:=by
  intro a b hab hb
  have ha:a≤5:=hab.le.trans hb
  interval_cases a <;> interval_cases b <;> norm_num [TLeft] at *

variable (a e x f b:C(I,X))(h1:a 1=e 0)(h2:e 1=x 0)(h3:x 1=f 0)(h4:f 1=b 0)
def rightNested:C(I,X):=glue a e (glue x f b h3 h4) h1 (by rw [glue_zero];exact h2)
def midNested:C(I,X):=glue a (glue e x f h2 h3) b (by rw [glue_zero];exact h1) (by rw [glue_one];exact h4)
def leftNested:C(I,X):=glue (glue a e x h1 h2) f b (by rw [glue_one];exact h3) h4

/-- Each real nested timing is transported along the identical
ordered five physical paths; it is not an arbitrary homotopy input. -/
theorem actual_right_middle_trace:
    ∃f₀:C(I,I),f₀ 0=0∧f₀ 1=1∧(∀u:I,u≠0→u≠1→(f₀ u:ℝ)∈Ioo 0 1)∧
      midNested a e x f b h1 h2 h3 h4=(rightNested a e x f b h1 h2 h3 h4).comp f₀:=by
  apply actual_same_finite_trace 5 TMid TRight mid_inc right_inc (by norm_num [TMid]) (by norm_num [TMid])
    (by norm_num [TRight]) (by norm_num [TRight])
  · intro i hi u
    interval_cases i
    · rw [show aff 5 TMid mid_inc _ _ 0 _ u=firstThird u by apply Subtype.ext;change (0:ℝ)+(1/3-0)*(u:ℝ)=(u:ℝ)/3;ring,
          show aff 5 TRight right_inc _ _ 0 _ u=firstThird u by apply Subtype.ext;change (0:ℝ)+(1/3-0)*(u:ℝ)=(u:ℝ)/3;ring]
      simp [midNested,rightNested,glue_first]
    · rw [show aff 5 TMid mid_inc _ _ 1 _ u=midThird (firstThird u) by apply Subtype.ext;change (1/3:ℝ)+(4/9-1/3)*(u:ℝ)=(1+(u:ℝ)/3)/3;ring,
          show aff 5 TRight right_inc _ _ 1 _ u=midThird u by apply Subtype.ext;change (1/3:ℝ)+(2/3-1/3)*(u:ℝ)=(1+(u:ℝ))/3;ring]
      simp [midNested,rightNested,glue_first,glue_mid_exact]
    · rw [show aff 5 TMid mid_inc _ _ 2 _ u=midThird (midThird u) by apply Subtype.ext;change (4/9:ℝ)+(5/9-4/9)*(u:ℝ)=(1+(1+(u:ℝ))/3)/3;ring,
          show aff 5 TRight right_inc _ _ 2 _ u=lastThird (firstThird u) by apply Subtype.ext;change (2/3:ℝ)+(7/9-2/3)*(u:ℝ)=(2+(u:ℝ)/3)/3;ring]
      simp [midNested,rightNested,glue_first,glue_mid_exact,glue_last]
    · rw [show aff 5 TMid mid_inc _ _ 3 _ u=midThird (lastThird u) by apply Subtype.ext;change (5/9:ℝ)+(2/3-5/9)*(u:ℝ)=(1+(2+(u:ℝ))/3)/3;ring,
          show aff 5 TRight right_inc _ _ 3 _ u=lastThird (midThird u) by apply Subtype.ext;change (7/9:ℝ)+(8/9-7/9)*(u:ℝ)=(2+(1+(u:ℝ))/3)/3;ring]
      simp [midNested,rightNested,glue_first,glue_mid_exact,glue_last]
    · rw [show aff 5 TMid mid_inc _ _ 4 _ u=lastThird u by apply Subtype.ext;change (2/3:ℝ)+(1-2/3)*(u:ℝ)=(2+(u:ℝ))/3;ring,
          show aff 5 TRight right_inc _ _ 4 _ u=lastThird (lastThird u) by apply Subtype.ext;change (8/9:ℝ)+(1-8/9)*(u:ℝ)=(2+(2+(u:ℝ))/3)/3;ring]
      simp [midNested,rightNested,glue_last]
  · norm_num

theorem actual_right_middle_regroup {F:Set X}
    (h:Proper F (rightNested a e x f b h1 h2 h3 h4)):
    Hom F (rightNested a e x f b h1 h2 h3 h4) (midNested a e x f b h1 h2 h3 h4):=by
  obtain ⟨r,h0,h1',hS,hEq⟩:=actual_right_middle_trace a e x f b h1 h2 h3 h4
  rw [hEq]
  exact (proper_reparam h r h0 h1' hS).symm
end GeneralMultibrot.ActualPrimitiveConcRegroup

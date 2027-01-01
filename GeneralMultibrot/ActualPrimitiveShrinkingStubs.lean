/-
Actual source path glue adapter for the independently checked
variable-time shrinking geometric homotopy core. The abstract
proper class is not assumed: the literal pointwise source glue
is identified with the checked initial evaluation, and the
checked final family has genuine old-hole proper slices.
Central source adapter remains to be rechecked.
-/
module
public import GeneralMultibrot.ActualPrimitiveRawConcDeformInterior
public import GeneralMultibrot.ActualPrimitiveShrinkingStubsInitial
@[expose] public section
noncomputable section
open Set Topology Function unitInterval
open GeneralMultibrot.PrimitiveKahnSource GeneralMultibrot.PrimitivePhysicalSegmentDecomposition
open GeneralMultibrot.ActualPrimitiveRawConcDeform GeneralMultibrot.ActualPrimitiveRawConcDeformInterior
namespace GeneralMultibrot.ActualPrimitiveShrinkingStubs
set_option maxHeartbeats 2300000
variable {X:Type*}[TopologicalSpace X]{F F':Set X}
def physical (p:Piece (S:=X)):GeneralMultibrot.ActualPrimitiveShrinkingStubsCore.Piece (S:=X):=⟨p.a,p.l,p.r,p.lpos,p.rlt,p.lr⟩
lemma actual_low (p:Piece (S:=X))(s:I):GeneralMultibrot.ActualPrimitiveShrinkingStubsCore.low (physical p) s=lower p false s:=by
  apply Subtype.ext
  change (1-(s:ℝ))*(p.l:ℝ)=(1-(s:ℝ))*(p.l:ℝ)+(s:ℝ)*0
  ring
lemma actual_high (p:Piece (S:=X))(s:I):GeneralMultibrot.ActualPrimitiveShrinkingStubsCore.high (physical p) s=upper p false s:=by
  apply Subtype.ext
  change (1-(s:ℝ))*(p.r:ℝ)+(s:ℝ)=(1-(s:ℝ))*(p.r:ℝ)+(s:ℝ)*1
  ring

/-- Transport the checked actual geometric homotopy to the literal
source Conc proper-class interface. -/
theorem actual_shrinking_stub_hom (first last:Piece (S:=X))(H:C(I×I,X))
    (hL:∀s:I,H (s,0)=first.a (lower first false s))
    (hR:∀s:I,H (s,1)=last.a (upper last false s))
    (hF:F⊆F')(hP:Proper F' first.a)(hQ:Proper F' last.a)
    (hF0:first.a 0∈F)(hF1:last.a 1∈F)
    (hMid:∀s t:I,t≠0→t≠1→H (s,t)∉F)
    (b:C(I,X))(h0:H.curry 0=b)
    (hJoin0:restrictPath first.a 0 first.l 1=b 0)
    (hJoin1:b 1=restrictPath last.a last.r 1 0):
    Hom F (glue (restrictPath first.a 0 first.l) b (restrictPath last.a last.r 1) hJoin0 hJoin1)
      (H.curry 1):=by
  let p:=physical first
  let q:=physical last
  have hLC:∀s:I,H (s,0)=p.a (GeneralMultibrot.ActualPrimitiveShrinkingStubsCore.low p s):=fun s=>by
    change H (s,0)=first.a (GeneralMultibrot.ActualPrimitiveShrinkingStubsCore.low (physical first) s)
    rw [actual_low]
    exact hL s
  have hRC:∀s:I,H (s,1)=q.a (GeneralMultibrot.ActualPrimitiveShrinkingStubsCore.high q s):=fun s=>by
    change H (s,1)=last.a (GeneralMultibrot.ActualPrimitiveShrinkingStubsCore.high (physical last) s)
    rw [actual_high]
    exact hR s
  let K:C(I×I,X):=⟨GeneralMultibrot.ActualPrimitiveShrinkingStubsCore.G p q H,GeneralMultibrot.ActualPrimitiveShrinkingStubsCore.G_cont p q H hLC hRC⟩
  refine hom_iff.2 ⟨K,?_,GeneralMultibrot.ActualPrimitiveShrinkingStubsCore.G_final p q H hLC hRC,?_⟩
  · intro t
    change GeneralMultibrot.ActualPrimitiveShrinkingStubsCore.G p q H (0,t)=_
    rw [GeneralMultibrot.ActualPrimitiveShrinkingStubsInitial.actual_initial_eval p q H b h0]
    change GeneralMultibrot.ActualPrimitiveShrinkingStubsInitial.initialEval p q b t=
      g3 (restrictPath first.a 0 first.l) b (restrictPath last.a last.r 1) (3*(t:ℝ)-1)
    unfold GeneralMultibrot.ActualPrimitiveShrinkingStubsInitial.initialEval g3
    split_ifs <;> rfl
  · intro s
    exact GeneralMultibrot.ActualPrimitiveShrinkingStubsCore.G_proper p q H hLC hRC hF hP hQ hF0 hF1 hMid s
end GeneralMultibrot.ActualPrimitiveShrinkingStubs

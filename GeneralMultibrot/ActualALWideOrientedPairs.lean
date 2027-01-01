/- Every true intrinsic-wide class gives one genuine oriented
marked pair in the COMMON actual universal half-plane. The two
original side indices, integer turns and exact far transition
are retained through the common base change.
Recovery source pending kernel check. -/
module
public import GeneralMultibrot.ActualALWideHPCompletion
public import GeneralMultibrot.CanonicalActualPaddedSideMarks
public import GeneralMultibrot.CanonicalActualWideCommonBase
public import GeneralMultibrot.CanonicalActualIntrinsicPathImage

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualPaddedSideMarks GeneralMultibrot.CanonicalActualIntrinsicWideRealization
open GeneralMultibrot.CanonicalActualIntrinsicPruningSet GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2500000

variable {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h){b:ℕ}(num:ι→ℕ)(r:ι→ℕ→ℝ)
    (hr:∀(e:ι)(j:ℕ),j < num e → r e j < r e (j+1))(hm:∀e,r e (num e)=r e 0+1)
    (base:ι)

def EssentialMarkedPair (x:IntrinsicClass P h b):Prop:=
  match x with
  | Sum.inl _=>True
  | Sum.inr D=>
      paddedHi num r D.endId D.left<paddedLo num r D.endId D.right+D.turn∨
      paddedHi num r D.endId D.right+D.turn<paddedLo num r D.endId D.left

/-- All exact source labels of the oriented pair, including the true
base change and actual far transition. -/
structure IntrinsicWidePair (x:IntrinsicClass P h b) where
  R:WideMarkedSideClass H (actualIncreasingSidePartition num r hr hm) base
  first:LiftedHPSide H (actualIncreasingSidePartition num r hr hm) base
  last:LiftedHPSide H (actualIncreasingSidePartition num r hr hm) base
  pairOrder:(first=R.left∧last=R.right)∨(first=R.right∧last=R.left)
  exactClass:
    let S₀:=actualIncreasingSidePartition num r hr hm
    match x with
    | Sum.inl z=>∃D:SideDatum P h b,Quotient.mk (actualSideSetoid P h b) D=z∧
      ∃a:S₀.Side D.arc.e,∃c:S₀.Side D.arc.f,
        S₀.lo D.arc.e a=paddedLo num r D.arc.e D.left∧
        S₀.hi D.arc.e a=paddedHi num r D.arc.e D.left∧
        S₀.lo D.arc.f c=paddedLo num r D.arc.f D.right∧
        S₀.hi D.arc.f c=paddedHi num r D.arc.f D.right∧
        ∃v:ℝ→ℝ,(∀t:ℝ,Tendsto D.arc.T' (𝓝[S (h D.arc.f)] (t:ℂ))
          (𝓝[S (h D.arc.e)] ((v t:ℂ)+h D.arc.e*I)))∧
        ∃T T',∃L:Lift (P D.arc.e) (P base) (h D.arc.e) (h base) T T',
          first=(⟨D.arc.e,a,D.lx,id,id,identityEndLift (P D.arc.e) (h D.arc.e)⟩:
            LiftedHPSide H S₀ D.arc.e).rebase L∧
          last=(⟨D.arc.f,c,D.rx,D.arc.T',D.arc.T,D.arc.L.symm⟩:
            LiftedHPSide H S₀ D.arc.e).rebase L
    | Sum.inr D=>∃a c:S₀.Side D.endId,
        S₀.lo D.endId a=paddedLo num r D.endId D.left∧
        S₀.hi D.endId a=paddedHi num r D.endId D.left∧
        S₀.lo D.endId c=paddedLo num r D.endId D.right∧
        S₀.hi D.endId c=paddedHi num r D.endId D.right∧
        ∃T T',∃L:Lift (P D.endId) (P base) (h D.endId) (h base) T T',
          first=(⟨D.endId,a,0,id,id,identityEndLift (P D.endId) (h D.endId)⟩:
            LiftedHPSide H S₀ D.endId).rebase L∧
          last=(⟨D.endId,c,D.turn,id,id,identityEndLift (P D.endId) (h D.endId)⟩:
            LiftedHPSide H S₀ D.endId).rebase L

theorem actual_AL_intrinsic_wide_pair (x:IntrinsicClass P h b)
    (hW:x∈ActualGlobalIntrinsicWide (P:=P) (h:=h) (paddedLo num r) (paddedHi num r))
    (hE:EssentialMarkedPair num r x):Nonempty (IntrinsicWidePair H num r hr hm base x):=by
  classical
  let S₀:=actualIncreasingSidePartition num r hr hm
  cases x with
  | inl z=>
    have hZ:z∈IntrinsicWideHPClassSet (P:=P) (h:=h) (paddedLo num r) (paddedHi num r):=by
      rcases hW with ⟨w,hw,e⟩|⟨w,hw,e⟩
      · rwa [Sum.inl.inj e] at hw
      · cases e
    obtain ⟨D,hD,v,W,F,G,hw,hv,Q⟩:=hZ
    obtain ⟨a,c,haL,haU,hcL,hcU,R₀,hR₀,hRight,hLeft⟩:=
      actual_padded_nontrivial_wide_realization num r H hr hm D hw hv Q
    obtain ⟨T,T',L,R,hWidth,hOrder⟩:=actual_wide_class_common_base H R₀ base
    let A:=R₀.right.rebase L
    let B:=R₀.left.rebase L
    have hPair:(A=R.left∧B=R.right)∨(A=R.right∧B=R.left):=by
      rcases hOrder with ⟨hl,hu⟩|⟨hl,hu⟩
      · exact Or.inr ⟨hu.symm,hl.symm⟩
      · exact Or.inl ⟨hl.symm,hu.symm⟩
    refine ⟨⟨R,A,B,hPair,D,hD,a,c,haL,haU,hcL,hcU,v,hv,T,T',L,?_,?_⟩⟩
    · dsimp [A];rw [hRight]
    · dsimp [B];rw [hLeft]
  | inr D=>
    have hD:D∈IntrinsicWidePeripheralSet h (paddedLo num r) (paddedHi num r):=by
      rcases hW with ⟨w,hw,e⟩|⟨w,hw,e⟩
      · cases e
      · rwa [Sum.inr.inj e] at hw
    obtain ⟨W,F,G,hw,Q⟩:=hD
    obtain ⟨a,c,haL,haU,hcL,hcU,R₀,hR₀,hOrder₀⟩:=
      actual_padded_peripheral_wide_realization num r H hr hm D hw hE Q
    obtain ⟨T,T',L,R,hWidth,hOrder⟩:=actual_wide_class_common_base H R₀ base
    let A₀:LiftedHPSide H S₀ D.endId:=⟨D.endId,a,0,id,id,identityEndLift _ _⟩
    let B₀:LiftedHPSide H S₀ D.endId:=⟨D.endId,c,D.turn,id,id,identityEndLift _ _⟩
    let A:=A₀.rebase L
    let B:=B₀.rebase L
    have hPair:(A=R.left∧B=R.right)∨(A=R.right∧B=R.left):=by
      rcases hOrder₀ with ⟨hl₀,hu₀⟩|⟨hl₀,hu₀⟩ <;>
        rcases hOrder with ⟨hl,hu⟩|⟨hl,hu⟩
      · exact Or.inl ⟨by rw [hl,hl₀],by rw [hu,hu₀]⟩
      · exact Or.inr ⟨by rw [hu,hl₀],by rw [hl,hu₀]⟩
      · exact Or.inr ⟨by rw [hu,hl₀],by rw [hl,hu₀]⟩
      · exact Or.inl ⟨by rw [hl,hl₀],by rw [hu,hu₀]⟩
    exact ⟨⟨R,A,B,hPair,a,c,haL,haU,hcL,hcU,T,T',L,rfl,rfl⟩⟩

end GeneralMultibrot.ActualALMeasuredSelection

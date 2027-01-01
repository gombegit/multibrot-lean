/- Genuine marked pairs of actual intrinsic classes for the
model proof, WITHOUT a conformal width premise. Such widths
need not be preserved by compression or hybrid conjugacy.
The exact two ordinary lifted side intervals are separated,
with all original turns and the literal far transition.
Reconstructed source awaiting fresh kernel checks. -/
module
public import GeneralMultibrot.ActualALIntrinsicProperPin
public import GeneralMultibrot.ActualALWideIntrinsicRepresentatives
public import GeneralMultibrot.ActualALProperPathCommonHP
public import GeneralMultibrot.CanonicalActualWideCommonBase

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualIntrinsicPruningSet GeneralMultibrot.CanonicalActualIntrinsicPathImage
open GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList GeneralMultibrot.CanonicalActualPaddedSideMarks
open GeneralMultibrot.CanonicalActualIntrinsicWideRealization GeneralMultibrot.CanonicalActualFarMarkIdentity
open GeneralMultibrot.ActualALProperPathCommonHP
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3700000

variable {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h){b:ℕ}(num:ι→ℕ)(r:ι→ℕ→ℝ)
    (hr:∀(e:ι)(j:ℕ),j<num e → r e j<r e (j+1))(hm:∀e,r e (num e)=r e 0+1)
    (base:ι)

structure IntrinsicMarkedPair (x:IntrinsicClass P h b) where
  first:LiftedHPSide H (actualIncreasingSidePartition num r hr hm) base
  last:LiftedHPSide H (actualIncreasingSidePartition num r hr hm) base
  separate:Disjoint first.ideal last.ideal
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
          (𝓝[S (h D.arc.e)] ((v t:ℂ)+h D.arc.e*Complex.I)))∧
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

include H in
/-- Existence of one actual full conformal base-change lift
between two universal end covers. -/
theorem actual_AL_common_base_lift (e:ι):∃T T',Lift (P e) (P base) (h e) (h base) T T':=by
  let z:ℂ:=(h e/2:ℝ)*Complex.I
  have hz:z∈S (h e):=by
    change 0<z.im∧z.im<h e
    rw [show z.im=h e/2 by simp [z]]
    exact ⟨half_pos (H.pos e),half_lt_self (H.pos e)⟩
  obtain ⟨w,hw,he⟩:=(H.af base).surj _ ((H.af e).maps hz)
  obtain ⟨T,T',D,_⟩:=(H.af e).exists_lift (H.af base) hz hw he.symm
  exact ⟨T,T',D⟩

/-- The two actual ordinary lower and far side lifts of a
nontrivial Arc are disjoint in the common HP. The same-end
case is included: shared lifted mark would make its actual
transition an integer translation, contradicting Nt. -/
theorem actual_AL_nontrivial_rebased_sides_separate
    {S₀:MarkedSidePartition ι}(D:Arc P h)(u:S₀.Side D.e)(v:S₀.Side D.f)(n m:ℤ)
    {T T':ℂ→ℂ}(L:Lift (P D.e) (P base) (h D.e) (h base) T T'):
    let A:LiftedHPSide H S₀ base:=
      (⟨D.e,u,n,id,id,identityEndLift (P D.e) (h D.e)⟩:LiftedHPSide H S₀ D.e).rebase L
    let B:LiftedHPSide H S₀ base:=
      (⟨D.f,v,m,D.T',D.T,D.L.symm⟩:LiftedHPSide H S₀ D.e).rebase L
    Disjoint A.ideal B.ideal:=by
  intro A B
  apply actual_lifted_sides_distinct_mark_disjoint
  intro hEq
  let M₀:HPOrdinaryPoint H base A.chosen:=A.chosenPoint
  let M₁:HPOrdinaryPoint H base A.chosen:=⟨B.e,B.T,B.T',B.L,B.mid,
    by rw [hEq];exact (B.chosenPoint).nz,by rw [hEq];exact (B.chosenPoint).lim⟩
  obtain ⟨he,l,_,hTr⟩:=actual_shared_HP_ordinary_point H M₀ M₁
  have hef:D.e=D.f:=by simpa [M₀,M₁,A,B,LiftedHPSide.chosenPoint,hpEndOrdinaryPoint,LiftedHPSide.rebase] using he
  have hh:h D.e=h D.f:=congrArg h hef
  have hTr':∀z∈S (h D.e),T z=T (D.T' (z+l)):=by
    simpa [M₀,M₁,A,B,LiftedHPSide.chosenPoint,hpEndOrdinaryPoint,LiftedHPSide.rebase,Function.comp_def] using hTr
  let z:ℂ:=(h D.e/4:ℝ)*Complex.I
  have hzi:z.im=h D.e/4:=by simp [z]
  have hz:z∈S (h D.e/2):=by
    change 0<z.im∧z.im<h D.e/2
    rw [hzi];constructor <;> linarith [H.pos D.e]
  have hz':z∈S (h D.e):=by
    change 0<z.im∧z.im<h D.e
    rw [hzi];constructor <;> linarith [H.pos D.e]
  have hw:z+l∈S (h D.f):=hh ▸ CanonicalIdeal.add_mem hz' l
  have hEq':z=D.T' (z+l):=by
    have he:=congrArg T' (hTr' z hz')
    rwa [L.l _ hz',L.l _ (D.L.m' hw)] at he
  have ht:D.T z=z+l:=(congrArg D.T hEq').trans (D.L.r _ hw)
  exact D.N z hz (by rw [ht,←hh];exact CanonicalIdeal.add_mem hz l)

/-- Actual marked pair: existence uses only the occupied intervals
in a genuine proper representative, and strict essentiality for
lower-lower classes. No comparison of model widths is assumed. -/
theorem actual_AL_intrinsic_marked_pair (x:IntrinsicClass P h b)
    (γ:C(I,ℂ))(hRep:actualIntrinsicPathRep (paddedLo num r) (paddedHi num r) x γ)
    (hEss:EssentialMarkedPair num r x):
    Nonempty (IntrinsicMarkedPair H num r hr hm base x):=by
  classical
  let S₀:=actualIncreasingSidePartition num r hr hm
  cases x with
  | inl q =>
    obtain ⟨D,hD,α,hα,_,y,hy,hFar⟩:=hRep
    obtain ⟨u,huL,huU⟩:=actual_padded_real_side num r hr hm
      (e:=D.arc.e) (j:=D.left) (by linarith [hα.1,hα.2])
    obtain ⟨v,hvL,hvU⟩:=actual_padded_real_side num r hr hm
      (e:=D.arc.f) (j:=D.right) (by linarith [hy.1,hy.2])
    obtain ⟨T,T',L⟩:=actual_AL_common_base_lift H base D.arc.e
    obtain ⟨w,_,_,_,hw,_⟩:=actual_far_boundary_both H D.arc
    let A:LiftedHPSide H S₀ base:=
      (⟨D.arc.e,u,D.lx,id,id,identityEndLift _ _⟩:LiftedHPSide H S₀ D.arc.e).rebase L
    let B:LiftedHPSide H S₀ base:=
      (⟨D.arc.f,v,D.rx,D.arc.T',D.arc.T,D.arc.L.symm⟩:LiftedHPSide H S₀ D.arc.e).rebase L
    exact ⟨⟨A,B,actual_AL_nontrivial_rebased_sides_separate H base D.arc u v D.lx D.rx L,
      D,hD,u,v,huL,huU,hvL,hvU,w,hw,T,T',L,rfl,rfl⟩⟩
  | inr D =>
    obtain ⟨n,α,hα,hα',_⟩:=hRep
    obtain ⟨u,huL,huU⟩:=actual_padded_real_side num r hr hm
      (e:=D.endId) (j:=D.left) (by linarith [hα.1,hα.2])
    obtain ⟨v,hvL,hvU⟩:=actual_padded_real_side num r hr hm
      (e:=D.endId) (j:=D.right) (by linarith [hα'.1,hα'.2])
    obtain ⟨T,T',L⟩:=actual_AL_common_base_lift H base D.endId
    let A:LiftedHPSide H S₀ base:=
      (⟨D.endId,u,0,id,id,identityEndLift _ _⟩:LiftedHPSide H S₀ D.endId).rebase L
    let B:LiftedHPSide H S₀ base:=
      (⟨D.endId,v,D.turn,id,id,identityEndLift _ _⟩:LiftedHPSide H S₀ D.endId).rebase L
    have hDis:Disjoint A.ideal B.ideal:=by
      apply actual_lifted_sides_distinct_mark_disjoint
      intro hEq
      have ee:A.mid=B.mid:=(hpEndMark_order H A.L).2.injective (by simpa [LiftedHPSide.chosen,A,B,LiftedHPSide.rebase] using hEq)
      have hAl:A.lo=paddedLo num r D.endId D.left:=by simp [A,LiftedHPSide.lo,LiftedHPSide.rebase,S₀,huL]
      have hAh:A.hi=paddedHi num r D.endId D.left:=by simp [A,LiftedHPSide.hi,LiftedHPSide.rebase,S₀,huU]
      have hBl:B.lo=paddedLo num r D.endId D.right+D.turn:=by simp [B,LiftedHPSide.lo,LiftedHPSide.rebase,S₀,hvL]
      have hBh:B.hi=paddedHi num r D.endId D.right+D.turn:=by simp [B,LiftedHPSide.hi,LiftedHPSide.rebase,S₀,hvU]
      have hAm:=A.mid_mem
      have hBm:=B.mid_mem
      rw [hAl,hAh] at hAm
      rw [hBl,hBh] at hBm
      change paddedHi num r D.endId D.left<paddedLo num r D.endId D.right+D.turn∨
        paddedHi num r D.endId D.right+D.turn<paddedLo num r D.endId D.left at hEss
      rcases hEss with h|h <;> linarith [hAm.1,hAm.2,hBm.1,hBm.2]
    exact ⟨⟨A,B,hDis,u,v,huL,huU,hvL,hvU,T,T',L,rfl,rfl⟩⟩

end GeneralMultibrot.ActualALMeasuredSelection

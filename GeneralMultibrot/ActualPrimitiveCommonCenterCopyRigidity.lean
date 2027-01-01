/- Bind the recognized common absolute primitive copy to the actual
multiplier chart at its SAME center. No freely chosen normalization
or differently centered copy enters the infinite-period rigidity
consumer. The chart's center is the given one by its literal zero
multiplier. -/
module
public import GeneralMultibrot.ActualPrimitiveDeepRigidityFromFixedCenterExactCensus
public import GeneralMultibrot.MultiplierChartGlobal
@[expose] public section
noncomputable section
open Set Metric Complex Function Filter Topology
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveDeepRigidityFromFixedCenterExactCensus
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualNarrowCopyLocus
open GeneralMultibrot.ActualPrimitiveCenterRadius
namespace GeneralMultibrot.ActualPrimitiveCommonCenterCopyRigidity
set_option maxHeartbeats 3000000

structure RecognizedCommonPrimitiveCopy {d:ℕ}(hd:2≤d)(p:ℕ)(a b:ℂ) where
  center:ℂ
  exactCenter:IsCenter d center p
  copy:PrimitiveCopyMember (p:=p) hd center
  memberA:a∈actualNarrowCopy hd copy.E p copy.A copy.B copy.r
  memberB:b∈actualNarrowCopy hd copy.E p copy.A copy.B copy.r

private theorem copy_cast_preserves_locus {d p q:ℕ}{hd:2≤d}{c c':ℂ}
    (hp:p=q)(hc:c=c')(W:PrimitiveCopyMember (p:=p) hd c):
    let W':PrimitiveCopyMember (p:=q) hd c':=hc ▸ hp ▸ W
    actualNarrowCopy hd W'.E q W'.A W'.B W'.r=actualNarrowCopy hd W.E p W.A W.B W.r:=by
  cases hp
  cases hc
  rfl

theorem actual_common_primitive_copy_bind_chart {d p q:ℕ}(hd:2≤d)(hp:p=q){a b:ℂ}
    (C:RecognizedCommonPrimitiveCopy hd p a b):
    ∃H:HyperbolicMultiplierChart d q C.center,
      ∃W:PrimitiveCopyMember (p:=q) hd H.center,
        a∈actualNarrowCopy hd W.E q W.A W.B W.r∧b∈actualNarrowCopy hd W.E q W.A W.B W.r:=by
  have hCenter:IsCenter d C.center q:=hp ▸ C.exactCenter
  have hL:C.center∈attractingPeriodLocus d q:=
    ⟨0,hCenter,by rw[hCenter.multiplier_zero hd,norm_zero];norm_num⟩
  obtain ⟨H⟩:=hyperbolicComponent_biholomorphic_multiplier_chart hd hL
  have hZero:attractingMultiplier d q C.center=0:=by
    rw[attractingMultiplier_eq_of_exact_attracting hd hCenter
      (by rw[hCenter.multiplier_zero hd,norm_zero];norm_num),hCenter.multiplier_zero hd]
  have hSame:C.center=H.center:=
    H.center_unique hd (mem_connectedComponentIn (hCenter.hasAttractingCycle hd)) hZero
  let W:PrimitiveCopyMember (p:=q) hd H.center:=hSame ▸ hp ▸ C.copy
  have hCopy:actualNarrowCopy hd W.E q W.A W.B W.r=actualNarrowCopy hd C.copy.E p C.copy.A C.copy.B C.copy.r:=
    copy_cast_preserves_locus hp hSame C.copy
  exact ⟨H,W,hCopy.symm ▸ C.memberA,hCopy.symm ▸ C.memberB⟩

theorem actual_deep_rigidity_from_recognized_primitive_copies {d:ℕ}(hd:2≤d)
    {p:ℕ→ℕ}(hp:StrictMono p)(hp2:∀i,2≤p i){a b:ℂ}
    (C:∀i,RecognizedCommonPrimitiveCopy hd (p i) a b):a=b:=by
  classical
  let n:ℕ→ℕ:=fun i=>p i-1
  have hN:∀i,p i=n i+1:=fun i=>by have hi := hp2 i; dsimp[n]; omega
  have hn:StrictMono n:=by
    intro i j hij
    have h:=hp hij
    dsimp[n]
    have hi:=hp2 i
    omega
  have hn2:∀i,2≤n i+1:=fun i=>hN i ▸ hp2 i
  choose H W hA hB using fun i=>actual_common_primitive_copy_bind_chart hd (hN i) (C i)
  exact actual_deep_rigidity_from_fixed_center_exact_census hd hn hn2 H W hA hB

end GeneralMultibrot.ActualPrimitiveCommonCenterCopyRigidity

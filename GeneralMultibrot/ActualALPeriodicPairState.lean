/- State for true normalized-model periodic rank descent.
The rank representative records actual old ray-cut crossings;
the geometric representative is simple and avoids every
member of one fixed genuine invariant horizontal family.
Both share exactly their actual ideal strip endpoints and
the same physical lower/outer endpoint. Only the geometric
path needs simplicity after an ordinary lower slide.
Recovered source awaiting fresh kernel validation. -/
module
public import GeneralMultibrot.ActualALStagePairedCoarse
public import GeneralMultibrot.ActualALPairedRepickPeriodicChild
public import GeneralMultibrot.ActualALStageInvariantSplice

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualALStageFineSetup
open GeneralMultibrot.ActualALStageRegistry GeneralMultibrot.ActualALPhysicalMarkedEndSystem
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualPaddedSideMarks GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3300000

structure PeriodicPairState {d p q:ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}{L:LittleReturn d c (p*q)}{a:ℂ}{i₀:Fin p}
    (St:StageStep hd c H L a i₀)
    (B:MarkedSystem {z|greenPotential d c z<H} (actualFlower L))
    (X Bad:Set ℂ)
    {κ:Type*}(δ:κ→C(I,ℂ))(j:ℕ) where
  i:Fin p
  x:ℂ
  z:ℂ
  rank:Path x z
  geom:Path x z
  α:ProperIdealPath (B.h (some i)) 0 (B.h (some i)) univ univ
  β:ProperIdealPath (B.h (some i)) 0 (B.h (some i)) univ univ
  sameLow:α.path 0=β.path 0
  sameHigh:α.path 1=β.path 1
  rankPhys:∀t∈Ioo (0:I) 1,rank t=B.P (some i) (α.path t)
  geomPhys:∀t∈Ioo (0:I) 1,geom t=B.P (some i) (β.path t)
  petal:x∈(criticalIter d c)^[j] '' littleFill L
  coarse:x∈actualFlower L i
  safe:x∉Bad
  cutFree:x∉oldCuts d hd c X
  cap:greenPotential d c z=H
  capFree:z∉oldCuts d hd c X
  simple:Injective geom
  avoid:∀k,Disjoint (geom '' Ioo (0:I) 1) (δ k '' Ioo (0:I) 1)
  cuts:Finset I
  cutExact:∀t,t∈cuts↔rank t∈oldCuts d hd c X

/-- A true periodic mark orbit remains in the exact same
finite union of actual coarse cusp marks. -/
theorem actual_AL_stage_coarse_cusp_forward {d p q:ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}
    {L:LittleReturn d c (p*q)}{a:ℂ}{i₀:Fin p}(St:StageStep hd c H L a i₀)
    (ha:ExactPeriodicPoint d c a p):
    MapsTo (criticalIter d c) (stageCoarseCusps St) (stageCoarseCusps St):=by
  intro z hz
  obtain ⟨i,hi⟩:=mem_iUnion.mp hz
  change z=(criticalIter d c)^[i.val] a at hi
  rw [hi,←Function.iterate_succ_apply' (criticalIter d c) i.val a]
  by_cases h:i.val+1<p
  · exact mem_iUnion.2 ⟨⟨i.val+1,h⟩,rfl⟩
  · have hEq:i.val.succ=p:=by omega
    rw [hEq,show ((criticalIter d c)^[p]) a=a from ha.periodic.2]
    exact mem_iUnion.2 ⟨⟨0,ha.1⟩,by simp [coarseMarkSet]⟩

/-- The fixed actual marked pair of an inner horizontal
class has both actual end names inner, even after common-base
and deck transport. -/
theorem actual_AL_intrinsic_pair_inner_names {p b:ℕ}{Y:Set ℂ}
    {N:Option (Fin p)→Filter ℂ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    (H:Sys Y N P h)(num:Option (Fin p)→ℕ)(r:Option (Fin p)→ℕ→ℝ)
    (hr:∀e j,j<num e → r e j<r e (j+1))(hm:∀e,r e (num e)=r e 0+1)
    (base:Option (Fin p)){x:IntrinsicClass P h b}
    (J:IntrinsicMarkedPair H num r hr hm base x)(hx:InnerMarkedClass x):
    J.first.e≠none∧J.last.e≠none:=by
  have hJ:=J.exactClass
  cases x with
  | inl q=>
    obtain ⟨D,hD,a,b,_,_,_,_,v,hv,T,T',L,hA,hB⟩:=hJ
    obtain ⟨D',hD',he,hf⟩:=hx
    obtain ⟨hee,hff,_,_,_⟩:=Quotient.exact (hD.trans hD'.symm)
    exact ⟨by rw [hA];change D.arc.e≠none;rw [hee];exact he,
      by rw [hB];change D.arc.f≠none;rw [hff];exact hf⟩
  | inr E=>
    obtain ⟨a,b,_,_,_,_,T,T',L,hA,hB⟩:=hJ
    exact ⟨by rw [hA];exact hx,by rw [hB];exact hx⟩

end GeneralMultibrot.ActualALMeasuredSelection

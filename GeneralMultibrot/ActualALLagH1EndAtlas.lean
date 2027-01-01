/- The fixed relative H1 coarse and one-step fine marked atlas on
the SAME actual sewn time pair, embedded original physical disks,
and single normalized model. The literal chosen finite real mark
lists from all-time analytic evaluation are reflected to original
small charts and transported to model charts with their exact
indices and integer-deck representatives. Source recovery pending
fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALLagMarkedClassDictionary
public import GeneralMultibrot.ActualALRelativeCoarseAtlas
public import GeneralMultibrot.ActualALArbitraryTimeFineMarks

@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.ActualALHybridCompleteMarks
open GeneralMultibrot.ActualALTopologicalEndTransport GeneralMultibrot.CanonicalActualPaddedSideMarks
open GeneralMultibrot.CanonicalActualSewnPhysicalAccessMarks
open GeneralMultibrot.RepellingLandingMotion
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3200000

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (R:RelativePhysicalMarkGeometry A M)(U:RelativeFineTimeData A M 1)
    (C₀:CoarseMarkAtlas A M R)(C₁:ArbitraryTimeFineMarkAtlas A M R 1 U)
    (L₀:LagEmbeddedDisk A 0)(L₁:LagEmbeddedDisk A 1)

def relativeModelCoarseMarks (k:Fin (towerPeriod 1 T'.relative (i+1))):Set ℂ:=
  {(criticalIter d A.support.a)^[k.val] M.New.y}

structure LagH1EndAtlas where
  D₀:LagMarkedTransport A L₀ (relativeCoarsePhysical A M) (relativeCoarseMark A M R)
    (relativeModelCoarseMarks A M) M.marked.B.S
  D₁:LagMarkedTransport A L₁ U.P.D (relativePhysicalFineMarks A M R U.P)
    (relativeModelFineMarks A M U.P) U.S
  r₀p:Fin (towerPeriod 1 T'.relative (i+1))→ℕ→ℝ
  r₀m:Fin (towerPeriod 1 T'.relative (i+1))→ℕ→ℝ
  r₁p:Fin U.P.m→ℕ→ℝ
  r₁m:Fin U.P.m→ℕ→ℝ
  phys0:∀j k,(D₀.P j).k (r₀p j k)=C₀.r j k
  model0:∀j k,(D₀.Q j).b (r₀p j k)=r₀m j k
  phys1:∀j k,(D₁.P j).k (r₁p j k)=C₁.r j k
  model1:∀j k,(D₁.Q j).b (r₁p j k)=r₁m j k
  pLt0:∀j k,k<C₀.num j → r₀p j k<r₀p j (k+1)
  pPer0:∀j,r₀p j (C₀.num j)=r₀p j 0+1
  mLt0:∀j k,k<C₀.num j → r₀m j k<r₀m j (k+1)
  mPer0:∀j,r₀m j (C₀.num j)=r₀m j 0+1
  pLt1:∀j k,k<C₁.num j → r₁p j k<r₁p j (k+1)
  pPer1:∀j,r₁p j (C₁.num j)=r₁p j 0+1
  mLt1:∀j k,k<C₁.num j → r₁m j k<r₁m j (k+1)
  mPer1:∀j,r₁m j (C₁.num j)=r₁m j 0+1
  pMarks0:∀j x,x∈actualRealRayMarks hd c (relativeCoarseMark A M R j) (D₀.phys.refl j)↔
    ∃k:Fin (C₀.num j),∃n:ℤ,x=r₀p j k+n
  mMarks0:∀j x,x∈actualRealRayMarks hd A.support.a (relativeModelCoarseMarks A M j) (D₀.model.refl j)↔
    ∃k:Fin (C₀.num j),∃n:ℤ,x=r₀m j k+n
  pMarks1:∀j x,x∈actualRealRayMarks hd c (relativePhysicalFineMarks A M R U.P j) (D₁.phys.refl j)↔
    ∃k:Fin (C₁.num j),∃n:ℤ,x=r₁p j k+n
  mMarks1:∀j x,x∈actualRealRayMarks hd A.support.a (relativeModelFineMarks A M U.P j) (D₁.model.refl j)↔
    ∃k:Fin (C₁.num j),∃n:ℤ,x=r₁m j k+n
  pad0:∀s:ℕ,∀j,
    (∀k:Fin s,(D₀.P j).k (paddedLo C₀.num r₀p j k)=paddedLo C₀.num C₀.r j k)∧
    (∀k:Fin s,(D₀.P j).k (paddedHi C₀.num r₀p j k)=paddedHi C₀.num C₀.r j k)∧
    (∀k:Fin s,(D₀.Q j).b (paddedLo C₀.num r₀p j k)=paddedLo C₀.num r₀m j k)∧
    (∀k:Fin s,(D₀.Q j).b (paddedHi C₀.num r₀p j k)=paddedHi C₀.num r₀m j k)
  pad1:∀s:ℕ,∀j,
    (∀k:Fin s,(D₁.P j).k (paddedLo C₁.num r₁p j k)=paddedLo C₁.num C₁.r j k)∧
    (∀k:Fin s,(D₁.P j).k (paddedHi C₁.num r₁p j k)=paddedHi C₁.num C₁.r j k)∧
    (∀k:Fin s,(D₁.Q j).b (paddedLo C₁.num r₁p j k)=paddedLo C₁.num r₁m j k)∧
    (∀k:Fin s,(D₁.Q j).b (paddedHi C₁.num r₁p j k)=paddedHi C₁.num r₁m j k)

theorem actual_AL_lag_H1_end_atlas (hc:c∈RepellingInfinite d):
    Nonempty (LagH1EndAtlas A M R U C₀ C₁ L₀ L₁):=by
  let K₀:=relativeCoarsePhysical A M
  let Mk₀:=relativeCoarseMark A M R
  let Mk₀':=relativeModelCoarseMarks A M
  have hMk₀:∀i,Mk₀ i⊆K₀ i:=fun i=>singleton_subset_iff.2 (R.bMem i)
  have hMk₀':∀i,Mk₀' i⊆A.support.J '' K₀ i:=by
    intro i
    change {(criticalIter d A.support.a)^[i.val] M.New.y}⊆A.support.J '' K₀ i
    rw [←R.model]
    exact singleton_subset_iff.2 (mem_image_of_mem _ (R.bMem i))
  obtain ⟨D₀⟩:=actual_AL_lag_marked_transport A L₀ K₀ Mk₀ Mk₀' M.marked.B.S hc M.pPos
    M.marked.coarseSub M.marked.coarse.compact M.marked.coarse.conn M.marked.coarse.full M.marked.coarse.nontrivial
    (fun i j h=>M.marked.coarse.disjoint h) hMk₀ hMk₀' C₀.globalMatch
  let K₁:=U.P.D
  let Mk₁:=relativePhysicalFineMarks A M R U.P
  let Mk₁':=relativeModelFineMarks A M U.P
  have hFine(j:Fin U.P.m):Mk₁ j⊆K₁ j∧A.support.J '' Mk₁ j=Mk₁' j∧
      TrueGlobalMarkMatch hd c A.support.a A.support.J (Mk₁ j) (Mk₁' j):=by
    obtain ⟨_,hSub,_,_,_,_,hImage,hMatch,_⟩:=actual_AL_relative_fine_mark_data A M R U.P hc j
    exact ⟨hSub,hImage,hMatch⟩
  have hMk₁':∀j,Mk₁' j⊆A.support.J '' K₁ j:=fun j=>(hFine j).2.1 ▸ image_mono (hFine j).1
  obtain ⟨D₁⟩:=actual_AL_lag_marked_transport A L₁ K₁ Mk₁ Mk₁' U.S hc U.P.count
    U.P.sub U.P.compact U.P.conn U.P.full U.P.nontrivial (fun i j h=>U.P.disjoint h)
    (fun j=>(hFine j).1) hMk₁' (fun j=>(hFine j).2.2)
  obtain ⟨p₀,m₀,hp₀,hm₀,hpLt₀,hpPer₀,hmLt₀,hmPer₀,hpMark₀,hmMark₀,hPad₀⟩:=
    actual_AL_lag_calibrated_mark_lists A L₀ K₀ Mk₀ Mk₀' M.marked.B.S D₀ C₀.num C₀.r C₀.lt C₀.per C₀.marks
  obtain ⟨p₁,m₁,hp₁,hm₁,hpLt₁,hpPer₁,hmLt₁,hmPer₁,hpMark₁,hmMark₁,hPad₁⟩:=
    actual_AL_lag_calibrated_mark_lists A L₁ K₁ Mk₁ Mk₁' U.S D₁ C₁.num C₁.r C₁.lt C₁.per C₁.exactMarks
  exact ⟨⟨D₀,D₁,p₀,m₀,p₁,m₁,hp₀,hm₀,hp₁,hm₁,hpLt₀,hpPer₀,hmLt₀,hmPer₀,
    hpLt₁,hpPer₁,hmLt₁,hmPer₁,hpMark₀,hmMark₀,hpMark₁,hmMark₁,hPad₀,hPad₁⟩⟩

end GeneralMultibrot.ActualALMeasuredSelection

/- Choose a strictly increasing subfamily of the ACTUAL marked
primitive steps, retaining every literal original tracked return,
relative chart, disjoint primitive lift and failed satellite test.
Absolute periods increase and all original child phases are disjoint
on both parameters; no copy membership or width is assumed. -/
module
public import GeneralMultibrot.ActualB13MixedTailRetainsPrimitiveWitness
public import GeneralMultibrot.ActualMarkedMixedDividingCensus
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualMarkedMixedPhysicalTower
open GeneralMultibrot.ActualMarkedMixedDividingCensus GeneralMultibrot.ActualGlobalMixedCensus
open GeneralMultibrot.ActualPrimitivePrincipalCensus GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualSharedRelativeMixedEntryMarked
open GeneralMultibrot.ActualPrimitiveMixedDeepReturns GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3600000

variable {d:ℕ}{hd:2≤d}{a b:ℂ}(V:ℕ→MixedState d hd a b)

structure ActualMarkedPrimitiveWitness (i:ℕ) where
  s:ℕ
  hs:2≤s
  C:SharedRelativeCharts (V i).2
  P:PrimitiveLiftData (s:=s) C
  child:V (i+1)=⟨(V i).1*s,P.new⟩
  fail:Nonempty (ModelSatelliteTestFailure C)

theorem actual_marked_primitive_witness (i:ℕ)
    (h:MarkedPhysicalPrimitiveStep (V i) (V (i+1))):
    Nonempty (ActualMarkedPrimitiveWitness V i):=by
  obtain ⟨s,hs,C,P,hB,hFailure⟩:=h
  exact ⟨⟨s,hs,C,P,hB,hFailure⟩⟩

structure ActualMarkedPrimitiveSubsequence where
  i:ℕ→ℕ
  mono:StrictMono i
  witness:∀k,ActualMarkedPrimitiveWitness V (i k)
  perMono:StrictMono (fun k=>(V (i k+1)).1)
  allA:∀k,∀r<(V (i k+1)).1,∀t<(V (i k+1)).1,r≠t→
    Disjoint ((criticalIter d a)^[r] ''littleFill (V (i k+1)).2.base.left.L)
      ((criticalIter d a)^[t] ''littleFill (V (i k+1)).2.base.left.L)
  allB:∀k,∀r<(V (i k+1)).1,∀t<(V (i k+1)).1,r≠t→
    Disjoint ((criticalIter d b)^[r] ''littleFill (V (i k+1)).2.base.right.L)
      ((criticalIter d b)^[t] ''littleFill (V (i k+1)).2.base.right.L)

theorem actual_marked_primitive_subsequence
    (ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hNext:∀k,DividingMixedNext (V k) (V (k+1)))
    (hMany:∀N:ℕ,∃i≥N,MarkedPhysicalPrimitiveStep (V i) (V (i+1))):
    Nonempty (ActualMarkedPrimitiveSubsequence V):=by
  classical
  let chooseAt(n:ℕ):ℕ:=Classical.choose (hMany n)
  have hAt(n:ℕ):n≤chooseAt n∧MarkedPhysicalPrimitiveStep (V (chooseAt n)) (V (chooseAt n+1)):=
    Classical.choose_spec (hMany n)
  let idx:ℕ→ℕ:=Nat.rec (chooseAt 0) (fun _ i=>chooseAt (i+1))
  have hMono:StrictMono idx:=strictMono_nat_of_lt_succ (fun k=>by
    change idx k<chooseAt (idx k+1)
    exact (hAt (idx k+1)).1)
  have hSelected(k:ℕ):MarkedPhysicalPrimitiveStep (V (idx k)) (V (idx k+1)):=by
    cases k with
    | zero=>exact (hAt 0).2
    | succ k=>exact (hAt (idx k+1)).2
  let W(k:ℕ):ActualMarkedPrimitiveWitness V (idx k):=
    Classical.choice (actual_marked_primitive_witness V _ (hSelected k))
  have hVMono:StrictMono (fun i=>(V i).1):=strictMono_nat_of_lt_succ (fun i=>by
    have h:= (actual_mixed_step_period_and_nest (hNext i).1.1).1
    have hp:0<(V i).1:=(V i).2.base.hn
    omega)
  have hPMono:StrictMono (fun k=>(V (idx k+1)).1):=
    hVMono.comp (strictMono_nat_of_lt_succ (fun k=>Nat.succ_lt_succ (hMono (Nat.lt_succ_self k))))
  refine ⟨⟨idx,hMono,W,hPMono,?_,?_⟩⟩
  · intro k
    rw[(W k).child]
    exact actual_primitive_child_global_phases_disjoint hd (V (idx k)).2.base.hn (W k).hs ha.1
      (V (idx k)).2.base.left (W k).C.Ca (W k).P.new.base.left (W k).P.Na
      (W k).P.nestA (W k).P.imageA (W k).P.primitiveA
  · intro k
    rw[(W k).child]
    exact actual_primitive_child_global_phases_disjoint hd (V (idx k)).2.base.hn (W k).hs hb.1
      (V (idx k)).2.base.right (W k).C.Cb (W k).P.new.base.right (W k).P.Nb
      (W k).P.nestB (W k).P.imageB (W k).P.primitiveB

end GeneralMultibrot.ActualNormalizedFilledEnd

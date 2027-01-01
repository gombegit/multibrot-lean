/- State for the all-gates prescribed physical branch
transfer. Unlike the rank-average recurrence, do NOT move
the reference path when re-picking the geometric path.
The reference retains its actual cut-free path in the
desired partial inverse branch; the geometric representative
starts on the same actual marked side and ends at the exact
same upper ideal coordinate and physical cap.
Reconstructed source pending fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALPeriodicPairTermination
public import GeneralMultibrot.ActualALPrescribedReferenceInverse
public import GeneralMultibrot.ActualALPrescribedRayExtension

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualALStageFineSetup
open GeneralMultibrot.ActualALStageRegistry GeneralMultibrot.ActualALPhysicalMarkedEndSystem
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
noncomputable section
open GeneralMultibrot.CanonicalFullContinuum (ProperIdealPath)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2500000

structure PrescribedGatePair {d p q:ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}{L:LittleReturn d c (p*q)}{a:ℂ}{i₀:Fin p}
    (St:StageStep hd c H L a i₀)
    (A:MarkedSystem {z|greenPotential d c z<H/(d:ℝ)} (fineIslands St))
    (B:MarkedSystem {z|greenPotential d c z<H} (actualFlower L))
    (G:StagePhysicalRegistry St A B)(X Bad:Set ℂ){κ:Type*}(δ:κ→C(I,ℂ))(j:ℕ) where
  i:Fin p
  x:ℂ
  y:ℂ
  z:ℂ
  ref:Path x z
  geom:Path y z
  α:ProperIdealPath (B.h (some i)) 0 (B.h (some i)) univ univ
  β:ProperIdealPath (B.h (some i)) 0 (B.h (some i)) univ univ
  k:Fin (G.targetNum i)
  n:ℤ
  refSide:(α.path 0).re∈Ioo (G.targetR i k+n) (G.targetR i (k.val+1)+n)
  geomSide:(β.path 0).re∈Ioo (G.targetR i k+n) (G.targetR i (k.val+1)+n)
  sameHigh:α.path 1=β.path 1
  refPhys:∀t∈Ioo (0:I) 1,ref t=B.P (some i) (α.path t)
  geomPhys:∀t∈Ioo (0:I) 1,geom t=B.P (some i) (β.path t)
  petal:x∈(criticalIter d c)^[j] '' littleFill L
  coarse:x∈actualFlower L i
  geomCoarse:y∈actualFlower L i
  refNo:x∉stageCoarseCusps St
  geomSafe:y∉Bad
  cutFree:∀t:I,ref t∉oldCuts d hd c X
  cap:greenPotential d c z=H
  simple:Injective geom
  avoid:∀k,Disjoint (geom '' Ioo (0:I) 1) (δ k '' Ioo (0:I) 1)

theorem actual_AL_zero_pair_gate_start {d p q j:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {H:ℝ}{L:LittleReturn d c (p*q)}{a:ℂ}{i₀:Fin p}(St:StageStep hd c H L a i₀)
    (A:MarkedSystem {z|greenPotential d c z<H/(d:ℝ)} (fineIslands St))
    (B:MarkedSystem {z|greenPotential d c z<H} (actualFlower L))
    (G:StagePhysicalRegistry St A B)(hNum:∀i,0<G.targetNum i)
    {X Bad:Set ℂ}(hBad:stageCoarseCusps St⊆Bad){κ:Type*}{δ:κ→C(I,ℂ)}
    (P:PeriodicPairState St B X Bad δ j)(hZero:P.cuts=∅):
    ∃Q:PrescribedGatePair St A B G X Bad δ j,Q.x=P.x∧Q.z=P.z∧HEq Q.ref P.rank:=by
  have hNo:P.x∉stageCoarseCusps St:=fun h=>P.safe (hBad h)
  obtain ⟨k,n,hS,_,_⟩:=actual_AL_proper_vertical_mark_interval hd hc (B.ext P.i) (B.S.af (some P.i)) (B.refl P.i)
    (St.oldCompact P.i) (St.oldGlobal P.i) (singleton_subset_iff.2 (St.oldMark P.i))
    (fun _ hz he=>hz.2 (mem_iUnion.2 ⟨P.i,he⟩)) P.α P.rank P.coarse
    (fun he=>hNo (mem_iUnion.2 ⟨P.i,he⟩)) (fun t ht=>(P.rankPhys t ht).symm)
    (hNum P.i) (G.targetR P.i) (G.targetLt P.i) (G.targetPer P.i) (G.allTargetMarks P.i)
  have hS':(P.β.path 0).re∈Ioo (G.targetR P.i k+n) (G.targetR P.i (k.val+1)+n):=by rw [←P.sameLow];exact hS
  let Q:PrescribedGatePair St A B G X Bad δ j:=
    ⟨P.i,P.x,P.x,P.z,P.rank,P.geom,P.α,P.β,k,n,hS,hS',P.sameHigh,P.rankPhys,P.geomPhys,
      P.petal,P.coarse,P.coarse,hNo,P.safe,
      fun t he=>by have h: t∈P.cuts:=(P.cutExact t).2 he;rw [hZero] at h;simp at h,
      P.cap,P.simple,P.avoid⟩
  exact ⟨Q,rfl,rfl,HEq.rfl⟩

end GeneralMultibrot.ActualALMeasuredSelection

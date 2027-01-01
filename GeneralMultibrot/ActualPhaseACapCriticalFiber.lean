/- The unique critical fiber for the actual enlarged parent cap
follows from its genuine connected-component identity, disjoint
physical period-p collars, and the literal critical child mark. -/
module
public import GeneralMultibrot.ActualPhaseACriticalChildMark
public import GeneralMultibrot.ActualUniqueVisitCriticalFiber
public import GeneralMultibrot.ActualPhaseAUniqueVisitReturn
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualUniqueVisitCriticalFiber GeneralMultibrot.ActualComponentVisitDegree
open GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1800000

theorem actual_phase_cap_unique_critical_child {d p q r:ℕ}(hd:2≤d)(hq:2≤q)(hr:2≤r)
    {c:ℂ}(M:LittleReturn d c (p*q))(N:LittleReturn d c ((p*q)*r))
    (gM:ReturnGeom M)(gN:ReturnGeom N)
    {D:Fin p→Set ℂ}(hD:∀i,TauCeti.IsJordanDomain (D i))
    (hMD:∀i,actualFlower M i⊆D i)(hDis:Pairwise (Disjoint on D))
    (i:Fin p){a:ℂ}(ha:a∈actualFlower M i)(haF:(criticalIter d c)^[p] a=a)
    (hT:∀j:Fin q,actualFlower N (childPhase i j)⊆actualFlower M i)
    (hConn:IsPreconnected (actualFlower M i))
    (hRet:MapsTo ((criticalIter d c)^[p]) (actualFlower M i) (actualFlower M i))
    : let f:=criticalIter d c
      let K:=connectedComponentIn (f^[p]⁻¹'actualFlower M i) a
      let T:=fun j:Fin q=>actualFlower N (childPhase i j)
      ∃(j:Fin q)(b:ℂ),b∈K∧b∈actualFlower M i∧f^[p] b∈T j∧(∀z∈K,f^[p] z=f^[p] b→z=b) :=by
  intro f K T
  have haV:f^[p] a∈D i:=haF.symm ▸ hMD i ha
  have hSub:K⊆connectedComponentIn (f^[p]⁻¹'D i) a:=by
    exact (isPreconnected_connectedComponentIn : IsPreconnected K).subset_connectedComponentIn
      (mem_connectedComponentIn (hRet ha)) (fun z hz=>hMD i (show f^[p] z∈actualFlower M i from connectedComponentIn_subset (f^[p]⁻¹'actualFlower M i) a hz))
  have hK:actualFlower M i⊆K:=hConn.subset_connectedComponentIn ha hRet
  obtain ⟨j,b,hb,hCrit,hFb⟩:=actual_phase_critical_child_mark hd hq hr N gN i
  have hbK:b∈K:=hK (hT j hb)
  have hOnly:=actual_PhaseA_disjoint_collar_unique_visit M (by omega:0<q) gM.zero hMD hDis i
  have hz:=actual_unique_visit_critical_fiber hd c (hD i).isOpen (hD i).isBounded
    (actual_Jordan_compl_preconnected (hD i)) (J:=i.val+1) (by omega) (by have:=i.isLt;omega)
    hOnly haV (hSub hbK) hCrit
  exact ⟨childSuccessor hq j,b,hbK,hT j hb,hFb,fun z hzK he=>hz z (hSub hzK) he⟩

end GeneralMultibrot.ActualNormalizedFilledEnd

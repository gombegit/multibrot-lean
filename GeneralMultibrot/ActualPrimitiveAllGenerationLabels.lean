/- Actual all-generation compact label calibration, tested with a real
low annular return path for each older label. Newly filled tested
components map to exactly the newly filled center components. -/
module
public import GeneralMultibrot.ActualPrimitiveAllAdjacentLabels
public import GeneralMultibrot.ActualPrimitiveAllLevelProperClass
@[expose] public section
noncomputable section
open Set Function Topology Metric
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveCoherentMarkTower
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveMarkedTowerEndInput
open GeneralMultibrot.ActualPrimitiveOldLevelRetention
open GeneralMultibrot.ActualPrimitiveAllLevelProperClass
open GeneralMultibrot.ActualPrimitiveAllAdjacentLabels
open GeneralMultibrot.ActualPrimitiveSemiClosedCollar
namespace GeneralMultibrot.ActualPrimitiveAllGenerationLabels
set_option maxHeartbeats 4200000
variable {d:ℕ}{F G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower F K}{Q:PartTower G L}
variable (T:Tower d F G Kᶜ Lᶜ)(M:MarkedParts F G K L P Q)
variable (hMatch:∀t z,z∈lev F K t→M.h t z=GeneralMultibrot.ActualPrimitiveCoherentRootStep.extend (T.H t) z)
variable (n m:ℕ)
variable (E:∀t:ℕ,Fin (P.P t).n→ℂ≃ₜℂ)(hE:∀t i,(P.P t).E i=disk (E t) i)
variable (B:∀t:ℕ,Fin (P.P t).n→ℝ)
variable (hB:∀t k,1<B t k)(hD:∀t,Pairwise (Disjoint on broad (E t) (B t)))
variable (hn:∀j≤m,2≤(P.P (n+j)).n)
variable (V:Fin (Q.P n).n→Set ℂ)(C:∀j,Collar (V j) ((Q.P n).E j))
variable (hV:∀j,V j\(Q.P n).E j⊆lev G L (n+m))
include hMatch hE hB hD hn C hV in
theorem actual_all_generation_labels(j:Fin (Q.P n).n):
    oldLabel M (n+m) (olderAt Q n m j)=olderAt P n m (oldLabel M n j):=by
  let β:=bowPath (C j) (hV j)
  exact (actual_retained_labels_all T M hMatch n m E hE B hB hD hn β
      (bowPath_cont (C j) (hV j)) j j (bowPath_low (C j) (hV j)) (bowPath_high (C j) (hV j)) m le_rfl).1
theorem actual_new_generation_mark {M:MarkedParts F G K L P Q}(n m:ℕ)
    (hLabel:∀j:Fin (Q.P n).n,oldLabel M (n+m) (olderAt Q n m j)=olderAt P n m (oldLabel M n j))
    (j:Fin (Q.P (n+m)).n)(hj:j∉range (olderAt Q n m)):
    (M.e (n+m)).symm j∉range (olderAt P n m):=by
  rintro ⟨i,hi⟩
  let k:Fin (Q.P n).n:=M.e n i
  have hk:oldLabel M n k=i:=(M.e n).symm_apply_apply i
  have he:=hLabel k
  rw [hk,hi] at he
  have he':(M.e (n+m)).symm (olderAt Q n m k)=(M.e (n+m)).symm j:=he
  exact hj ⟨k,(M.e (n+m)).symm.injective he'⟩
end GeneralMultibrot.ActualPrimitiveAllGenerationLabels
#print axioms GeneralMultibrot.ActualPrimitiveAllGenerationLabels.actual_all_generation_labels

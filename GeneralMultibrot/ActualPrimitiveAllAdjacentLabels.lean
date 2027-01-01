/- The true coherent marking respects every older label, not merely
those visited by one measured path. For each actual older compact
source component a genuine low annular path approaching the same core
at both ends tests the exact adjacent theorem (which needs no
injectivity). Every newly filled source label then maps to a genuinely
new center label by actual marked bijectivity. -/
module
public import GeneralMultibrot.ActualPrimitiveMarkedTowerProperClass
public import GeneralMultibrot.ActualPrimitiveSemiClosedCollarData
@[expose] public section
noncomputable section
open Set Function Topology Metric
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveCoherentMarkTower
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveAdjacentEndInput
open GeneralMultibrot.ActualPrimitiveMarkedTowerEndInput
open GeneralMultibrot.ActualPrimitiveMarkedTowerProperClass
open GeneralMultibrot.ActualPrimitiveSemiClosedCollar
namespace GeneralMultibrot.ActualPrimitiveAllAdjacentLabels
set_option maxHeartbeats 3600000
variable {X K W:Set ℂ}(A:Collar W K)(hWX:W\K⊆X)

def bowHeight(t:J):ℝ:=(t:ℝ)*(1-(t:ℝ))
theorem bowHeight_pos(t:J):0<bowHeight t:=mul_pos t.property.1 (sub_pos.mpr t.property.2)
theorem bowHeight_le_left(t:J):bowHeight t≤t:=by unfold bowHeight;nlinarith [t.property.1]
theorem bowHeight_le_right(t:J):bowHeight t≤1-(t:ℝ):=by
  unfold bowHeight
  exact mul_le_of_le_one_left (sub_nonneg.mpr t.property.2.le) t.property.2.le

def bowPath(t:J):X:=⟨A.rad (0,bowHeight t),hWX (A.interior 0 _ ⟨bowHeight_pos t,(bowHeight_le_left t).trans_lt t.property.2⟩)⟩
theorem bowPath_cont:Continuous (bowPath A hWX):=by
  have hC:Continuous (fun t:J=>((0:ℝ),bowHeight t)):=by unfold bowHeight;fun_prop
  exact (A.cont.comp_continuous hC (fun t=>⟨mem_univ _,bowHeight_pos t,((bowHeight_le_left t).trans_lt t.property.2).le⟩)).subtype_mk _
theorem bowPath_low:Near (fun t=>(bowPath A hWX t:ℂ)) K:=by
  intro V hV hSub
  obtain ⟨δ,hδ,hLow⟩:=A.low V hV hSub
  exact ⟨δ,hδ,fun t ht=>hLow 0 _ ⟨bowHeight_pos t,(bowHeight_le_left t).trans_lt ht⟩⟩
theorem bowPath_high:Near (fun t=>(bowPath A hWX (revJ t):ℂ)) K:=by
  intro V hV hSub
  obtain ⟨δ,hδ,hLow⟩:=A.low V hV hSub
  refine ⟨δ,hδ,fun t ht=>hLow 0 _ ⟨bowHeight_pos _,?_⟩⟩
  have he:=bowHeight_le_right (revJ t)
  change bowHeight (revJ t)≤1-(1-(t:ℝ)) at he
  linarith

variable {d:ℕ}{F G:ℂ→ℂ}{K₀ L:Set ℂ}{P:PartTower F K₀}{Q:PartTower G L}
variable (T:Tower d F G K₀ᶜ Lᶜ)(M:MarkedParts F G K₀ L P Q)
variable (hMatch:∀t z,z∈lev F K₀ t→M.h t z=GeneralMultibrot.ActualPrimitiveCoherentRootStep.extend (T.H t) z)
variable (n:ℕ)(hn:2≤(P.P n).n)
variable (E:Fin (P.P n).n→ℂ≃ₜℂ)(E':Fin (P.P (n+1)).n→ℂ≃ₜℂ)
variable (hE:∀i,(P.P n).E i=disk E i)(hE':∀i,(P.P (n+1)).E i=disk E' i)
variable (B:Fin (P.P n).n→ℝ)(hB:∀k,1<B k)(hDis:Pairwise (Disjoint on broad E B))
variable (V:Fin (Q.P n).n→Set ℂ)(C:∀j,Collar (V j) ((Q.P n).E j))
variable (hV:∀j,V j\(Q.P n).E j⊆lev G L (n+1))
include hMatch hn hE hE' hB hDis C hV in
theorem actual_all_adjacent_labels(j:Fin (Q.P n).n):
    fineLabel M n j=P.old n (oldLabel M n j):=by
  let β:=bowPath (C j) (hV j)
  obtain ⟨he,_,_⟩:=actual_marked_tower_adjacent_proper_class T M hMatch n hn E E' hE hE' B hB hDis β
    (bowPath_cont (C j) (hV j)) j j (bowPath_low (C j) (hV j)) (bowPath_high (C j) (hV j))
  exact he

theorem actual_new_mark_label {M:MarkedParts F G K₀ L P Q}(n:ℕ)
    (hLabel:∀j:Fin (Q.P n).n,fineLabel M n j=P.old n (oldLabel M n j))
    (j:Fin (Q.P (n+1)).n)(hj:j∉range (Q.old n)):
    (M.e (n+1)).symm j∉range (P.old n):=by
  rintro ⟨i,hi⟩
  let k:Fin (Q.P n).n:=M.e n i
  have hk:oldLabel M n k=i:=(M.e n).symm_apply_apply i
  have hEq:=hLabel k
  rw [hk,hi] at hEq
  have h':(M.e (n+1)).symm (Q.old n k)=(M.e (n+1)).symm j:=hEq
  exact hj ⟨k,(M.e (n+1)).symm.injective h'⟩
end GeneralMultibrot.ActualPrimitiveAllAdjacentLabels
#print axioms GeneralMultibrot.ActualPrimitiveAllAdjacentLabels.actual_all_adjacent_labels
#print axioms GeneralMultibrot.ActualPrimitiveAllAdjacentLabels.actual_new_mark_label

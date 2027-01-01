/- Literal finite older-label inclusion for the actual PartTower. The
same compact component is retained at every later generation; genuine
complements restrict in the correct direction. -/
module
public import GeneralMultibrot.ActualPrimitiveTowerFilledLabels
@[expose] public section
noncomputable section
open Set Function Topology Metric
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveAdjacentTowerData
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
namespace GeneralMultibrot.ActualPrimitiveOldLevelRetention
set_option maxHeartbeats 2500000
variable {F:ℂ→ℂ}{K:Set ℂ}(P:PartTower F K)(n:ℕ)

def olderAt:(j:ℕ)→Fin (P.P n).n→Fin (P.P (n+j)).n
  | 0 => id
  | j+1 => fun i=>P.old (n+j) (olderAt j i)

theorem olderAt_eq(j:ℕ)(i:Fin (P.P n).n):
    (P.P (n+j)).E (olderAt P n j i)=(P.P n).E i:=by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (P.P (n+j+1)).E (P.old (n+j) (olderAt P n j i))=_
    rw [P.old_eq,ih]

include P in
theorem core_mono:Monotone (core F K):=monotone_nat_of_le_succ (actual_old_core_sub P)
include P in
theorem level_anti:Antitone (lev F K):=fun _ _ h=>compl_subset_compl.mpr (core_mono P h)

variable (E:∀k:ℕ,Fin (P.P k).n→ℂ≃ₜℂ)(hE:∀k i,(P.P k).E i=disk (E k) i)
include hE in
theorem center_core_mono {a b:ℕ}(hab:a≤b):
    (⋃i,disk (E a) i)⊆⋃i,disk (E b) i:=by
  have ea:core F K a=⋃i,disk (E a) i:=(P.P a).actual_whole_union.trans (by simp only [hE])
  have eb:core F K b=⋃i,disk (E b) i:=(P.P b).actual_whole_union.trans (by simp only [hE])
  rw [←ea,←eb];exact core_mono P hab
include hE in
theorem older_disk_eq(j:ℕ)(i:Fin (P.P n).n):disk (E (n+j)) (olderAt P n j i)=disk (E n) i:=by
  rw [←hE,olderAt_eq,hE]
end GeneralMultibrot.ActualPrimitiveOldLevelRetention
#print axioms GeneralMultibrot.ActualPrimitiveOldLevelRetention.older_disk_eq

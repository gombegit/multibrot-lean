/- Source-only extraction of the exact raw+compact pair from a chosen
CompletedAnyCrossing. The same chosen compact representative works in
the full (pre-pruning) physical Kahn fill, even when it is trivial. -/
module
public import GeneralMultibrot.ActualPrimitiveAllCrossingsFamily
public import GeneralMultibrot.ActualPrimitiveOrderedMappedRaw
public import GeneralMultibrot.ActualPrimitiveCenterFilledClass
@[expose] public section
noncomputable section
open Set Function Metric Topology unitInterval
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveRegisteredProject
open GeneralMultibrot.ActualPrimitiveRetainedCrossingFamily
open GeneralMultibrot.ActualPrimitiveAllCrossingsFamily
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery (I₀)
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery (disk broad)
open GeneralMultibrot.ActualPrimitiveFilledConcGeometry (fineCore allBroad)
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery (clos)
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery (middleAt)
open GeneralMultibrot.ActualPrimitiveOrderedMappedRaw
open GeneralMultibrot.ActualPrimitiveCenterFilledClass (norm_end_of_proper norm_finish_of_proper)
open GeneralMultibrot.PrimitiveKahnSource
namespace GeneralMultibrot.ActualPrimitiveCompletedCrossingPairs
variable {F G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower F K}{Q:PartTower G L}
variable (M:MarkedParts F G K L P Q)(V:Set ℂ)(κ:ℝ)
variable (t:ℕ)(C:LevelGeometry (P:=P) (Q:=Q) V κ t)
variable (D:CrossingLevel M V κ t C)(Sh:Shells M V κ t C D)
variable (g:ℝ→ℂ)(Utop:Set ℂ)
variable (X:AnyCrossing M V κ t C D g Utop)
variable (Y:CompletedAnyCrossing M V κ t C D Sh g Utop X)
def pair:RawPair:=⟨X.γ,Y.a⟩
theorem pair_proper:Proper (fineCore C.E) Y.a:=Y.raw.proper
theorem pair_start:Y.a 0∈disk C.E ((M.e t).symm X.i):=by
  rw[←Y.left];exact Y.raw.start
theorem pair_finish:Y.a 1∈disk C.E ((M.e t).symm X.j):=by
  rw[←Y.right];exact Y.raw.finish
theorem pair_start_norm:‖(C.E ((M.e t).symm X.i)).symm (Y.a 0)‖=1:=
  norm_end_of_proper C.E _ Y.a Y.raw.proper (pair_start M V κ t C D Sh g Utop X Y)
theorem pair_finish_norm:‖(C.E ((M.e t).symm X.j)).symm (Y.a 1)‖=1:=
  norm_finish_of_proper C.E _ Y.a Y.raw.proper (pair_finish M V κ t C D Sh g Utop X Y)
theorem pair_middle(u:I₀):Y.a (clos (middleAt u))=M.k t (X.γ u):=by
  simpa only [Nat.zero_add] using Y.middle u
theorem pair_ends:(∀u:I₀,(u:ℝ)≤1/3→Y.a u∈allBroad C.E D.B)∧
    (∀u:I₀,2/3≤(u:ℝ)→Y.a u∈allBroad C.E D.B):=
  ⟨fun u hu=>mem_iUnion.2 ⟨(M.e t).symm X.i,Y.stubL u hu⟩,
    fun u hu=>mem_iUnion.2 ⟨(M.e t).symm X.j,Y.stubR u hu⟩⟩
end GeneralMultibrot.ActualPrimitiveCompletedCrossingPairs

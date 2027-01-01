/- Actual old/new center disk unions of one fixed finite fine
partition. All separation, closure and decomposition facts used
by finite raw Conc transfer follow from physical broad disjoint
collars and the retained index subset; no new width hypothesis. -/
module
public import GeneralMultibrot.ActualPrimitiveBroadConcReplacement
public import GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
@[expose] public section
noncomputable section
open Set Topology Function Metric
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
namespace GeneralMultibrot.ActualPrimitiveFilledConcGeometry
set_option maxHeartbeats 2000000
variable {ι:Type*}[Finite ι](E:ι→ℂ≃ₜℂ)(B:ι→ℝ)(Old:Set ι)
variable (hB:∀i,1<B i)(hDis:Pairwise (Disjoint on broad E B))
abbrev New:=↥(Oldᶜ)
def oldCore:Set ℂ:=⋃i:Old,disk E i.val
def fineCore:Set ℂ:=⋃i,disk E i
def newCore:Set ℂ:=⋃i:New Old,disk E i.val
def oldBroad:Set ℂ:=⋃i:Old,broad E B i.val
def allBroad:Set ℂ:=⋃i,broad E B i
def newBroad:Set ℂ:=⋃i:New Old,broad E B i.val
theorem oldCore_sub:oldCore E Old⊆fineCore E:=by
  intro z hz;obtain ⟨i,hi⟩:=mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨i.val,hi⟩
theorem fineCore_split:fineCore E=oldCore E Old∪newCore E Old:=by
  ext z;constructor
  · intro hz;obtain ⟨i,hi⟩:=mem_iUnion.mp hz
    by_cases h:i∈Old
    · exact Or.inl (mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩)
  · rintro (hz|hz)
    · exact oldCore_sub E Old hz
    · obtain ⟨i,hi⟩:=mem_iUnion.mp hz;exact mem_iUnion.mpr ⟨i.val,hi⟩
theorem allBroad_split:allBroad E B=oldBroad E B Old∪newBroad E B Old:=by
  ext z;constructor
  · intro hz;obtain ⟨i,hi⟩:=mem_iUnion.mp hz
    by_cases h:i∈Old
    · exact Or.inl (mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩)
  · rintro (hz|hz)
    · obtain ⟨i,hi⟩:=mem_iUnion.mp hz;exact mem_iUnion.mpr ⟨i.val,hi⟩
    · obtain ⟨i,hi⟩:=mem_iUnion.mp hz;exact mem_iUnion.mpr ⟨i.val,hi⟩
theorem broad_closed(i:ι):IsClosed (broad E B i):=
  ((isCompact_closedBall (0:ℂ) (B i)).image (E i).continuous).isClosed
theorem newBroad_closed:IsClosed (newBroad E B Old):=
  isClosed_iUnion_of_finite fun i=>broad_closed E B i.val
theorem oldBroad_closed:IsClosed (oldBroad E B Old):=
  isClosed_iUnion_of_finite fun i=>broad_closed E B i.val
include hDis in
theorem new_old_broad_disjoint:Disjoint (newBroad E B Old) (oldBroad E B Old):=by
  apply disjoint_left.mpr
  intro z hz hw
  obtain ⟨i,hi⟩:=mem_iUnion.mp hz
  obtain ⟨j,hj⟩:=mem_iUnion.mp hw
  have hne:i.val≠j.val:=fun he=>i.property (he.symm ▸ j.property)
  exact disjoint_left.mp (hDis hne) hi hj
include hDis in
theorem actual_broad_difference:
    allBroad E B\newBroad E B Old=oldBroad E B Old:=by
  rw [allBroad_split E B Old]
  ext z;constructor
  · rintro ⟨hz,hn⟩;exact hz.resolve_right hn
  · intro hz
    exact ⟨Or.inl hz,fun he=>disjoint_left.mp (new_old_broad_disjoint E B Old hDis) he hz⟩
include hB in
theorem disk_broad_sub(i:ι):disk E i⊆broad E B i:=image_mono (closedBall_subset_closedBall (hB i).le)
include hB hDis in
theorem newBroad_oldCore_disjoint:Disjoint (newBroad E B Old) (oldCore E Old):=by
  exact (new_old_broad_disjoint E B Old hDis).mono_right (by
    intro z hz;obtain ⟨i,hi⟩:=mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨i,disk_broad_sub E B hB _ hi⟩)
include hB in
theorem newCore_sub_newBroad:newCore E Old⊆newBroad E B Old:=by
  intro z hz;obtain ⟨i,hi⟩:=mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨i,disk_broad_sub E B hB _ hi⟩
end GeneralMultibrot.ActualPrimitiveFilledConcGeometry
#print axioms GeneralMultibrot.ActualPrimitiveFilledConcGeometry.actual_broad_difference
#print axioms GeneralMultibrot.ActualPrimitiveFilledConcGeometry.newBroad_oldCore_disjoint

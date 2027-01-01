/- Exact local outer neighborhood of a selected actual inverse
hole. Remove every OTHER whole physical compact fine hole;
the exact periodic intersection of the chosen one supplies
both coarse and fine punctured inclusion. No Jordan boundary
of a non-LC hole is assumed. -/
module
public import GeneralMultibrot.ActualALAllMarkedInnerCovers
public import GeneralMultibrot.CanonicalActualSmallOneHoleDomain

@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalCoreArea
noncomputable section
namespace GeneralMultibrot.ActualALHostPhysicalNeighborhood
set_option maxHeartbeats 1300000

theorem actual_AL_whole_host_neighborhood {m:ℕ}{U V Y Z Periodic:Set ℂ}
    {A:Fin m→Set ℂ}(L:PhysicalHoles U A)(hUb:IsBounded U)(hUV:U⊆V)
    (hY:Y=V\Periodic)(hZ:Z=physicalDomain U A)
    (hPer:Periodic⊆⋃j,A j)(i:Fin m){K:Set ℂ}(hK:A i∩Periodic=K):
    ∃W:Set ℂ,IsOpen W∧IsBounded W∧A i⊆W∧W\K⊆Y∧W\(A i)⊆Z:=by
  classical
  let W:=U\⋃j∈Finset.univ.filter (·≠i),A j
  have hWo:IsOpen W:=L.openU.sdiff (isClosed_biUnion_finset fun j _=>(L.compact j).isClosed)
  have hAW:A i⊆W:=fun z hz=>⟨L.sub i hz,by
    intro he
    obtain ⟨j,hj,hzj⟩:=mem_iUnion₂.1 he
    exact disjoint_left.mp (L.disj i j (fun h=>(Finset.mem_filter.mp hj).2 h.symm)) hz hzj⟩
  use W,hWo,hUb.subset sdiff_subset,hAW
  constructor
  · intro z hz
    rw[hY]
    refine ⟨hUV hz.1.1,?_⟩
    intro hPerZ
    obtain ⟨j,hj⟩:=mem_iUnion.1 (hPer hPerZ)
    by_cases he:j=i
    · exact hz.2 (hK ▸ ⟨he ▸ hj,hPerZ⟩)
    · exact hz.1.2 (mem_iUnion₂.2 ⟨j,Finset.mem_filter.2 ⟨Finset.mem_univ _,he⟩,hj⟩)
  · intro z hz
    rw[hZ]
    refine ⟨hz.1.1,?_⟩
    intro he
    obtain ⟨j,hj⟩:=mem_iUnion.1 he
    by_cases hj':j=i
    · exact hz.2 (hj' ▸ hj)
    · exact hz.1.2 (mem_iUnion₂.2 ⟨j,Finset.mem_filter.2 ⟨Finset.mem_univ _,hj'⟩,hj⟩)

end GeneralMultibrot.ActualALHostPhysicalNeighborhood

/- The entire isolated regular fine island is in the actual
coarse avoiding open set: periodic identity components cannot
have a nonperiodic contact, and every nonidentity component
misses the complete periodic union and the whole selected
completed periodic vertical (including its landing). -/
module
public import GeneralMultibrot.ActualALOneStepPhysicalHoles
public import GeneralMultibrot.ActualALInvariantInternalAllCases

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualALOneStepPhysicalHoles
open GeneralMultibrot.ActualPeriodicFanIncidence GeneralMultibrot.ActualALInvariantInternalAllCases
open GeneralMultibrot.CanonicalFullContinuum
noncomputable section
namespace GeneralMultibrot.ActualALRegularContactGeometry
set_option maxHeartbeats 1000000

theorem actual_AL_regular_contact_isolated {d:ℕ}{c:ℂ}{ι:Type*}
    (B:ι→Set ℂ)(σ:ι≃ι)(i₀:ι)
    {U V Y Z:Set ℂ}
    (hY:Y=V\⋃i,B i)(hZ:Z=U\⋃i,fineHole (d:=d) (c:=c) B σ i₀ i)
    (hUV:U⊆V)(hAU:∀j,fineHole (d:=d) (c:=c) B σ i₀ j⊆U)
    (hTrace:∀j:RegIndex d ι i₀,(j.2.val=1→fineHole (d:=d) (c:=c) B σ i₀ (some j)∩(⋃i,B i)=B j.1.val)∧
      (j.2.val≠1→Disjoint (fineHole (d:=d) (c:=c) B σ i₀ (some j)) (⋃i,B i)))
    {η:ℝ→ℂ}(hη0:η 0∈⋃i,B i)(hηout:∀t∈Ioc (0:ℝ) 1,η t∉⋃i,fineHole (d:=d) (c:=c) B σ i₀ i):
    ∀j:RegIndex d ι i₀,¬fineHole (d:=d) (c:=c) B σ i₀ (some j)⊆(⋃i,B i)→
      fineHole (d:=d) (c:=c) B σ i₀ (some j)⊆Y\(η '' Icc 0 1):=by
  intro j hNot
  have hNe:j.2.val≠1:=by
    intro he
    apply hNot
    change rotate j.2.val (B j.1.val)⊆⋃i,B i
    rw[he,show rotate (1:ℂ) (B j.1.val)=B j.1.val from by ext z;simp[rotate]]
    exact subset_iUnion B j.1.val
  have hDis:Disjoint (fineHole (d:=d) (c:=c) B σ i₀ (some j)) (⋃i,B i):=(hTrace j).2 hNe
  intro z hz
  refine ⟨?_,?_⟩
  · rw[hY]
    exact ⟨hUV (hAU _ hz),fun he=>disjoint_left.mp hDis hz he⟩
  · rintro ⟨t,ht,he⟩
    have hηz:η t∈fineHole (d:=d) (c:=c) B σ i₀ (some j):=he.symm ▸ hz
    rcases ht.1.eq_or_lt with h|h
    · exact disjoint_left.mp hDis (h.symm ▸ hηz) hη0
    · exact hηout t ⟨h,ht.2⟩ (mem_iUnion.2 ⟨some j,hηz⟩)

end GeneralMultibrot.ActualALRegularContactGeometry

/- Genuine common primitive copies at strictly increasing absolute
periods have identical limiting parameter. No additional size,
weighted census, or scalar-localization hypothesis. This theorem
does not itself manufacture genuine primitive copies from a wake. -/
module
public import GeneralMultibrot.ActualPrimitiveDeepRigidityNoScaleChoice
public import GeneralMultibrot.ActualPrimitiveUniformSizeFromFixedCenterExactCensus
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualNarrowCopyLocus
open GeneralMultibrot.ActualPrimitiveDeepRigidityNoScaleChoice
open GeneralMultibrot.ActualPrimitiveUniformSizeFromFixedCenterExactCensus
namespace GeneralMultibrot.ActualPrimitiveDeepRigidityFromFixedCenterExactCensus

theorem actual_deep_rigidity_from_fixed_center_exact_census {d:ℕ}(hd:2≤d)
    {n:ℕ→ℕ}(hn:StrictMono n)(hp:∀i,2≤n i+1){c:ℕ→ℂ}
    (H:∀i,HyperbolicMultiplierChart d (n i+1) (c i))
    (Copy:∀i,PrimitiveCopyMember (p:=n i+1) hd (H i).center)
    {a b:ℂ}
    (ha:∀i,a∈actualNarrowCopy hd (Copy i).E (n i+1) (Copy i).A (Copy i).B (Copy i).r)
    (hb:∀i,b∈actualNarrowCopy hd (Copy i).E (n i+1) (Copy i).A (Copy i).B (Copy i).r):a=b:=
  actual_deep_rigidity_no_scale_choice hd (actual_primitive_uniform_size_from_fixed_center_exact_census hd) hn hp H Copy ha hb

end GeneralMultibrot.ActualPrimitiveDeepRigidityFromFixedCenterExactCensus

/- The normalizing root σ is an internal choice, never an extra
hypothesis on the physical primitive sequence. -/
module
public import GeneralMultibrot.ActualPrimitiveDeepRigidityFromUniformActualSize
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualNarrowCopyLocus
open GeneralMultibrot.ActualPrimitiveDeepRigidityFromUniformActualSize
namespace GeneralMultibrot.ActualPrimitiveDeepRigidityNoScaleChoice

theorem actual_deep_rigidity_no_scale_choice {d:ℕ}(hd:2≤d)
    (hSize:∃K>0,∀{n:ℕ}(hp:3≤n+1){c σ:ℂ}(H:HyperbolicMultiplierChart d (n+1) c)
      (hσ:σ^(d-1)=(d:ℂ)^n)(W:PrimitiveCopyMember (p:=n+1) hd H.center),
      Metric.diam (actualNarrowCopy hd W.E (n+1) W.A W.B W.r)≤K*‖deriv H.ψ 0‖)
    {n:ℕ→ℕ}(hn:StrictMono n)(hp:∀i,2≤n i+1){c:ℕ→ℂ}
    (H:∀i,HyperbolicMultiplierChart d (n i+1) (c i))
    (Copy:∀i,PrimitiveCopyMember (p:=n i+1) hd (H i).center)
    {a b:ℂ}
    (ha:∀i,a∈actualNarrowCopy hd (Copy i).E (n i+1) (Copy i).A (Copy i).B (Copy i).r)
    (hb:∀i,b∈actualNarrowCopy hd (Copy i).E (n i+1) (Copy i).A (Copy i).B (Copy i).r):a=b:=by
  have hRoot(i:ℕ):∃σ:ℂ,σ^(d-1)=(d:ℂ)^(n i):=
    IsAlgClosed.exists_pow_nat_eq ((d:ℂ)^(n i)) (by omega:0<d-1)
  choose σ hs using hRoot
  exact actual_deep_rigidity_from_uniform_actual_size hd hSize hn hp hs H Copy ha hb

end GeneralMultibrot.ActualPrimitiveDeepRigidityNoScaleChoice

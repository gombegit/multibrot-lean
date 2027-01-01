/- Actual shared primitive copy rigidity from the uniform literal
diameter theorem. All copies are genuine, at distinct absolute
periods. Discard only finitely many low periods, without replacing
either physical parameter or inferring copy membership from a wake. -/
module
public import GeneralMultibrot.ActualPrimitiveCopySizeFromHeterogeneousCensus
public import GeneralMultibrot.ActualPrimitiveCopySizeRigidity
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualNarrowCopyLocus
open GeneralMultibrot.ActualPrimitiveCopySizeRigidity
namespace GeneralMultibrot.ActualPrimitiveDeepRigidityFromUniformActualSize

theorem actual_deep_rigidity_from_uniform_actual_size {d:ℕ}(hd:2≤d)
    (hSize:∃K>0,∀{n:ℕ}(hp:3≤n+1){c σ:ℂ}(H:HyperbolicMultiplierChart d (n+1) c)
      (hσ:σ^(d-1)=(d:ℂ)^n)(W:PrimitiveCopyMember (p:=n+1) hd H.center),
      Metric.diam (actualNarrowCopy hd W.E (n+1) W.A W.B W.r)≤K*‖deriv H.ψ 0‖)
    {n:ℕ→ℕ}(hn:StrictMono n)(hp:∀i,2≤n i+1){c σ:ℕ→ℂ}
    (hs:∀i,(σ i)^(d-1)=(d:ℂ)^(n i))
    (H:∀i,HyperbolicMultiplierChart d (n i+1) (c i))
    (Copy:∀i,PrimitiveCopyMember (p:=n i+1) hd (H i).center)
    {a b:ℂ}
    (ha:∀i,a∈actualNarrowCopy hd (Copy i).E (n i+1) (Copy i).A (Copy i).B (Copy i).r)
    (hb:∀i,b∈actualNarrowCopy hd (Copy i).E (n i+1) (Copy i).A (Copy i).B (Copy i).r):a=b:=by
  obtain ⟨K,hK,hBound⟩:=hSize
  have hShift:StrictMono (fun i=>n (i+1)):=hn.comp (fun _ _ h=>Nat.add_lt_add_right h 1)
  have h3:∀i,3≤n (i+1)+1:=by
    intro i
    have hInc:=hn (show i < i+1 by omega)
    have h2:=hp i
    omega
  exact actual_common_primitive_copy_rigidity_from_uniform_size hd hShift.injective
    (fun i=>hp (i+1)) (fun i=>H (i+1)) (fun i=>Copy (i+1))
    (fun i=>ha (i+1)) (fun i=>hb (i+1)) hK
    (fun i=>hBound (h3 i) (H (i+1)) (hs (i+1)) (Copy (i+1)))

end GeneralMultibrot.ActualPrimitiveDeepRigidityFromUniformActualSize

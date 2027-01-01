/- Genuine common primitive copies of distinct absolute periods separate
any two points as soon as their diameter is bounded by a uniform
multiple of their actual center conformal radii. A nesting relation
is unnecessary; no assumption of local connectivity is made. -/
module
public import GeneralMultibrot.ActualPrimitiveTrueNarrowCopyCap
public import GeneralMultibrot.ActualPrimitiveNestedParameterDecayFromCensus
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualPrimitiveTrueNarrowCopyCap
open GeneralMultibrot.ActualPrimitiveNestedParameterDecayFromCensus
open GeneralMultibrot.ActualNarrowCopyLocus
namespace GeneralMultibrot.ActualPrimitiveCopySizeRigidity
set_option maxHeartbeats 1500000

theorem actual_common_primitive_copy_rigidity_from_uniform_size {d:ℕ}(hd:2≤d)
    {n:ℕ→ℕ}(hn:Injective n)(hp:∀i,2≤n i+1){c:ℕ→ℂ}
    (H:∀i,HyperbolicMultiplierChart d (n i+1) (c i))
    (Copy:∀i,PrimitiveCopyMember (p:=n i+1) hd (H i).center)
    {a b:ℂ}
    (ha:∀i,a∈actualNarrowCopy hd (Copy i).E (n i+1) (Copy i).A (Copy i).B (Copy i).r)
    (hb:∀i,b∈actualNarrowCopy hd (Copy i).E (n i+1) (Copy i).A (Copy i).B (Copy i).r)
    {C:ℝ}(hC:0<C)
    (hSize:∀i,Metric.diam (actualNarrowCopy hd (Copy i).E (n i+1) (Copy i).A (Copy i).B (Copy i).r)
      ≤C*‖deriv (H i).ψ 0‖):a=b:=by
  have hSq:Summable (fun i=>‖deriv (H i).ψ 0‖^2):=
    actual_hyperbolic_radii_square_summable hd hn H
  by_contra he
  have hDist:0<dist a b:=dist_pos.mpr he
  have hRatio:0<dist a b/C:=div_pos hDist hC
  have hSmall:∀ᶠ i:ℕ in atTop,‖deriv (H i).ψ 0‖^2<(dist a b/C)^2:=
    hSq.tendsto_atTop_zero.eventually_lt_const (pow_pos hRatio 2)
  obtain ⟨i,hi⟩:=hSmall.exists
  obtain ⟨_,hN,_,_⟩:=actual_primitive_copy_member_geometry hd (hp i) (H i).center_exact (Copy i)
  have hBound:dist a b≤C*‖deriv (H i).ψ 0‖:=
    (Metric.dist_le_diam_of_mem hN.isBounded (ha i) (hb i)).trans (hSize i)
  have hLower:dist a b/C≤‖deriv (H i).ψ 0‖:=
    (div_le_iff₀ hC).2 (by simpa only[mul_comm] using hBound)
  exact hi.not_ge (pow_le_pow_left₀ hRatio.le hLower 2)

end GeneralMultibrot.ActualPrimitiveCopySizeRigidity

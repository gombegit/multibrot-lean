/- Exact extension of a finite pseudo-hyperbolic cover from the
nonroot ambient boundary. Each closed norm inequality is globally
closed in the plane, so the omitted root is captured by density.
The genuine hyperbolic diameter/physical-radius estimate follows. -/
module
public import GeneralMultibrot.ActualPrimitiveCountableBoundaryExceptions
public import GeneralMultibrot.ActualPrimitiveBoundaryCoverPhysicalDiameter
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped ComplexConjugate
open GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedDiskMetric.Pick
open GeneralMultibrot.ActualPrimitiveCountableBoundaryExceptions
open GeneralMultibrot.ActualPrimitiveBoundaryCoverPhysicalDiameter
open GeneralMultibrot.UnboundedCuspTheory (pd pd_zero)
namespace GeneralMultibrot.ActualPrimitiveRegularPseudohyperbolicCover
set_option maxHeartbeats 1800000

theorem actual_regular_pseudohyperbolic_cover {A:Set ℂ}(hA:IsCompact A)
    (hAc:IsPreconnected A)(hNon:A.Nontrivial)(hD:A⊆ball (0:ℂ) 1)
    {I:Type*}[Fintype I](c:I→ℂ)(hC:∀i,‖c i‖<1)
    {t:ℝ}(ht:0<t)(ht1:t<1){E:Set ℂ}(hE:E.Countable)
    (hCover:∀z∈frontier A\E,∃i,‖φ (c i) z‖≤t):
    ∀z∈frontier A,∃i,dd (c i) z≤Real.log ((1+t)/(1-t)):=by
  let P(i:I):Set ℂ:={z|‖z-c i‖≤t*‖1-conj (c i)*z‖}
  have hP:∀i,IsClosed (P i):=by
    intro i
    unfold P
    exact isClosed_le (by fun_prop) (by fun_prop)
  have hClosed:IsClosed (⋃i,P i):=isClosed_iUnion_of_finite hP
  have hS:frontier A\E⊆⋃i,P i:=by
    intro z hz
    obtain ⟨i,hi⟩:=hCover z hz
    have hzA:z∈A:=hA.isClosed.closure_eq ▸ frontier_subset_closure hz.1
    have hzD:=mem_ball_zero_iff.1 (hD hzA)
    have hd:=den_ne (hC i) hzD
    rw[φ,norm_div,div_le_iff₀ (norm_pos_iff.2 hd)] at hi
    exact mem_iUnion.2 ⟨i,hi⟩
  have hFull:frontier A⊆⋃i,P i:=(actual_boundary_minus_countable_dense hA hAc hNon hE).trans (closure_minimal hS hClosed)
  intro z hz
  obtain ⟨i,hi⟩:=mem_iUnion.1 (hFull hz)
  have hzA:z∈A:=hA.isClosed.closure_eq ▸ frontier_subset_closure hz
  have hzD:=mem_ball_zero_iff.1 (hD hzA)
  have hd:=den_ne (hC i) hzD
  have hnorm:‖φ (c i) z‖≤t:=by
    rw[φ,norm_div,div_le_iff₀ (norm_pos_iff.2 hd)]
    exact hi
  rw[pd_eq_φ] at hnorm
  have htn:‖(t:ℂ)‖<1:=by simpa[Complex.norm_real,abs_of_pos ht] using ht1
  have hPd:pd (c i) z≤pd 0 (t:ℂ):=by
    rw[pd_zero,Complex.norm_real,Real.norm_of_nonneg ht.le]
    exact hnorm
  have he:=dd_le_dd (a':=0) (b':=(t:ℂ)) (by simp) htn hPd
  change dd (c i) z≤Real.log ((1+pd 0 (t:ℂ))/(1-pd 0 (t:ℂ))) at he
  rw[pd_zero,Complex.norm_real,Real.norm_of_nonneg ht.le] at he
  exact ⟨i,he⟩

end GeneralMultibrot.ActualPrimitiveRegularPseudohyperbolicCover

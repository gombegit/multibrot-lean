/- After finitely many actual incoming branches have retained their
corrected limiting charts, choose one single tiny old model cap
fitting all their genuine conjugacy and centralizer rooms. This is
the precise finite quantifier order used in the weighted excess
argument. -/
module
public import GeneralMultibrot.ActualPrimitiveCrossChartNarrowCap
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveCrossChartNarrowCap
namespace GeneralMultibrot.ActualPrimitiveFiniteCorrectedRecenterRoom
set_option autoImplicit false

theorem actual_finite_corrected_recenter_room
    {I:Type*}[Finite I]{d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    (H:ℂ≃ₜℂ)(H₁:I→ℂ≃ₜℂ)
    (hSame:∀i,H₁ i ''filledJuliaSet d y=H ''filledJuliaSet d y)
    {O:Set ℂ}(hO:IsOpen O)(hKO:H ''filledJuliaSet d y⊆O)
    (ξ t:I→ℝ)(hξ:∀i,0<ξ i)(ht:∀i,1<t i):
    ∃δ>0,∀e,0<e→e<δ→
      closure (cap d y H e)⊆O∧
      ∀i w,w∈closure (cap d y H e)→
        Real.exp (matedGreen d y (H₁ i) w)<Real.exp (ξ i)∧
        Real.exp (matedGreen d y H w)<t i:=by
  let A(i:I):Set ℂ:={w|Real.exp (matedGreen d y (H₁ i) w)<Real.exp (ξ i)}
  let B(i:I):Set ℂ:={w|Real.exp (matedGreen d y H w)<t i}
  have hA(i:I):IsOpen (A i):=isOpen_lt ((matedGreen_continuous hd y (H₁ i)).rexp) continuous_const
  have hB(i:I):IsOpen (B i):=isOpen_lt ((matedGreen_continuous hd y H).rexp) continuous_const
  have hKA(i:I):H ''filledJuliaSet d y⊆A i:=by
    intro w hw
    rw[←hSame i] at hw
    obtain ⟨z,hz,rfl⟩:=hw
    change Real.exp (greenPotential d y ((H₁ i).symm (H₁ i z)))<Real.exp (ξ i)
    rw[(H₁ i).symm_apply_apply,greenPotential_zero_of_mem_filled hd hz]
    exact Real.exp_lt_exp.2 (hξ i)
  have hKB(i:I):H ''filledJuliaSet d y⊆B i:=by
    rintro w ⟨z,hz,rfl⟩
    change Real.exp (greenPotential d y (H.symm (H z)))<t i
    rw[H.symm_apply_apply,greenPotential_zero_of_mem_filled hd hz,Real.exp_zero]
    exact ht i
  let V:=O∩⋂i:I,(A i∩B i)
  have hV:IsOpen V:=hO.inter (isOpen_iInter_of_finite (fun i=>(hA i).inter (hB i)))
  have hKV:H ''filledJuliaSet d y⊆V:=by
    intro w hw
    exact ⟨hKO hw,mem_iInter.2 (fun i=>⟨hKA i hw,hKB i hw⟩)⟩
  obtain ⟨δ,hδ,hFit⟩:=actual_mated_closed_cap_arbitrarily_narrow hd hy H hV hKV
  refine ⟨δ,hδ,?_⟩
  intro e he hεδ
  have h:=hFit e he hεδ
  exact ⟨h.trans inter_subset_left,fun i w hw=>mem_iInter.1 (h hw).2 i⟩
end GeneralMultibrot.ActualPrimitiveFiniteCorrectedRecenterRoom

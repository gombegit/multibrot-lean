/- A common physical neighborhood of the true filled survivor permits
an arbitrarily narrow genuine mated Green cap with compact closure
inside it. This does not compare different external coordinate
heights or make a uniform-shape assertion. -/
module
public import GeneralMultibrot.ActualPrimitiveMatedCapRungeTransversality
public import GeneralMultibrot.ActualPrimitiveSameMarkedReturnCore

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveSameMarkedReturnCore
open GeneralMultibrot.ActualPrimitiveMatedCapRungeTransversality
namespace GeneralMultibrot.ActualPrimitiveCrossChartNarrowCap
set_option autoImplicit false
set_option maxHeartbeats 3100000

theorem actual_mated_closed_cap_arbitrarily_narrow {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    (H:ℂ≃ₜℂ){O:Set ℂ}(hO:IsOpen O)(hKO:H ''filledJuliaSet d y⊆O):
    ∃ξ>0,∀s:ℝ,0<s→s<ξ→closure (cap d y H s)⊆O:=by
  let G:=matedGreen d y H
  have hGc:Continuous G:=matedGreen_continuous hd y H
  have hK0:{z:ℂ|G z=0}=H ''filledJuliaSet d y:=by
    ext z;constructor
    · intro hz
      refine ⟨H.symm z,?_,H.apply_symm_apply z⟩
      exact (mem_filledJuliaSet_iff_green hd).2 hz
    · rintro ⟨w,hw,rfl⟩
      change greenPotential d y (H.symm (H w))=0
      rw[H.symm_apply_apply]
      exact greenPotential_zero_of_mem_filled hd hw
  let C:={z:ℂ|G z∈Icc 0 1}\O
  have hC:IsCompact C:=(isCompact_matedGreenSet hd y H isCompact_Icc).diff hO
  by_cases hEmpty:C=∅
  · refine ⟨1,one_pos,?_⟩
    intro s hs hξ z hz
    have hzG: G z≤s:=(actual_mated_open_cap hd hy H hs).2.2.2.2.1 hz
    by_contra hzO
    have hzC:z∈C:=⟨⟨matedGreen_nonneg hd y H z,hzG.trans hξ.le⟩,hzO⟩
    rw[hEmpty] at hzC;exact hzC
  · have hNe:C.Nonempty:=Set.nonempty_iff_ne_empty.2 hEmpty
    obtain ⟨z₀,hz₀,hMin⟩:=hC.exists_isMinOn hNe hGc.continuousOn
    have hG0:0<G z₀:=lt_of_le_of_ne (matedGreen_nonneg hd y H z₀) (fun he=>by
      have hM:z₀∈{z:ℂ|G z=0}:=he.symm
      exact hz₀.2 (hKO (hK0 ▸ hM)))
    refine ⟨min 1 (G z₀),lt_min one_pos hG0,?_⟩
    intro s hs hξ z hz
    have hzG:G z≤s:=(actual_mated_open_cap hd hy H hs).2.2.2.2.1 hz
    by_contra hzO
    have hzC:z∈C:=⟨⟨matedGreen_nonneg hd y H z,hzG.trans ((hξ.trans_le (min_le_left _ _)).le)⟩,hzO⟩
    have hBad:G z₀≤G z:=hMin hzC
    exact (not_lt_of_ge hBad) (hzG.trans_lt (hξ.trans_le (min_le_right _ _)))

/-- Choose the third chart base H₁ in two arbitrarily shaped true
same-label charts. Its sufficiently narrow literal closed output
caps fit in BOTH original output caps and the common room. -/
theorem actual_common_third_cap_room {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {g:ℂ→ℂ}{H₁ H₂:ℂ≃ₜℂ}{W X:Set ℂ}
    (hW:IsOpen W)(hWb:Bornology.IsBounded W)(hX:IsOpen X)
    (hK₁:H₁ ''filledJuliaSet d y⊆W)(hK₂:H₂ ''filledJuliaSet d y⊆W)
    (hKX:H₁ ''filledJuliaSet d y⊆X)
    (hC₁:∀z,H₁ z∈W→ g (H₁ z)=H₁ (criticalIter d y z))
    (hC₂:∀z,H₂ z∈W→ g (H₂ z)=H₂ (criticalIter d y z))
    {e₁ e₂:ℝ}(he₁:0<e₁)(he₂:0<e₂):
    ∃ξ>0,∀s:ℝ,0<s→s<ξ→closure (cap d y H₁ s)⊆W∩X∩cap d y H₁ e₁∩cap d y H₂ e₂:=by
  have hSame:H₁ ''filledJuliaSet d y=H₂ ''filledJuliaSet d y:=
    (actual_marked_core_eq_survivor hd hWb hK₁ hC₁).trans
      (actual_marked_core_eq_survivor hd hWb hK₂ hC₂).symm
  have hOwn {H:ℂ≃ₜℂ}{e:ℝ}(he:0<e):H ''filledJuliaSet d y⊆cap d y H e:=by
    rintro z ⟨w,hw,rfl⟩
    change greenPotential d y (H.symm (H w))<e
    rw[H.symm_apply_apply,greenPotential_zero_of_mem_filled hd hw];exact he
  let O:=W∩X∩cap d y H₁ e₁∩cap d y H₂ e₂
  have hO:IsOpen O:=(((hW.inter hX).inter (actual_mated_open_cap hd hy H₁ he₁).1).inter
    (actual_mated_open_cap hd hy H₂ he₂).1)
  have hKO:H₁ ''filledJuliaSet d y⊆O:=by
    intro z hz
    exact ⟨⟨⟨hK₁ hz,hKX hz⟩,hOwn he₁ hz⟩,hOwn he₂ (hSame ▸ hz)⟩
  exact actual_mated_closed_cap_arbitrarily_narrow hd hy H₁ hO hKO

end GeneralMultibrot.ActualPrimitiveCrossChartNarrowCap

/- Every open neighborhood of the exact marked physical core contains
a closed strictly positive Green cap for either same-core chart.
Consequently the second local scalar's output cap can be chosen
strictly inside the first output and common conjugacy domain BEFORE
constructing its moving references/projectors. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveMatedCapStrictExtension
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveMatedCapRungeTransversality
namespace GeneralMultibrot.ActualPrimitiveSharedCoreNestedCap
set_option autoImplicit false

theorem actual_positive_mated_cap_inside_core_neighborhood
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)(H:ℂ≃ₜℂ)
    {O:Set ℂ}(hO:IsOpen O)(hKO:H ''filledJuliaSet d y⊆O)
    {E:ℝ}(hE:0<E):
    ∃e>0,e<E∧closure (cap d y H e)⊆O:=by
  let g:=matedGreen d y H
  have hg:Continuous g:=matedGreen_continuous hd y H
  have hG0:∀z,g z=0→z∈H ''filledJuliaSet d y:=by
    intro z hz
    refine ⟨H.symm z,?_,H.apply_symm_apply z⟩
    exact (mem_filledJuliaSet_iff_green hd).2 hz
  obtain ⟨_,_,_,hK,_,_⟩:=actual_mated_open_cap hd hy H hE
  let S:=closure (cap d y H E)∩Oᶜ
  have hS:IsCompact S:=hK.inter_right hO.isClosed_compl
  have hOutside:∀z∈S,0<g z:=by
    intro z hz
    by_contra h
    have h0:g z=0:=le_antisymm (le_of_not_gt h) (matedGreen_nonneg hd y H z)
    exact hz.2 (hKO (hG0 z h0))
  by_cases hS0:S.Nonempty
  · obtain ⟨w,hw,hMin⟩:=hS.exists_isMinOn hS0 hg.continuousOn
    let e:ℝ:=min E (g w)/2
    have he:0<e:=half_pos (lt_min hE (hOutside w hw))
    have heE:e<E:=by dsimp[e];linarith[min_le_left E (g w)]
    have hew:e<g w:=by dsimp[e];linarith[hOutside w hw,min_le_right E (g w)]
    refine ⟨e,he,heE,?_⟩
    intro z hz
    by_contra hzo
    have hzS:z∈S:=⟨closure_mono (show cap d y H e⊆cap d y H E from fun z hz=>(show g z<e from hz).trans heE) hz,hzo⟩
    have hzLe:g z≤e:=by
      rw[(actual_mated_green_closed_cap_full hd hy H he).1] at hz
      exact hz
    exact (not_lt_of_ge (hMin hzS)) (hzLe.trans_lt hew)
  · let e:ℝ:=E/2
    have he:0<e:=half_pos hE
    have heE:e<E:=half_lt_self hE
    refine ⟨e,he,heE,?_⟩
    intro z hz
    by_contra hzo
    exact hS0 ⟨z,closure_mono (show cap d y H e⊆cap d y H E from fun z hz=>(show g z<e from hz).trans heE) hz,hzo⟩

theorem actual_same_core_second_cap_nested
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)(H₁ H₂:ℂ≃ₜℂ)
    (hCore:H₁ ''filledJuliaSet d y=H₂ ''filledJuliaSet d y)
    {O:Set ℂ}(hO:IsOpen O)(hKO:H₁ ''filledJuliaSet d y⊆O)
    {E₁ ξ:ℝ}(hE₁:0<E₁)(hξ:0<ξ):
    ∃e>0,e<ξ∧closure (cap d y H₂ e)⊆O∩cap d y H₁ E₁:=by
  have hCap:IsOpen (cap d y H₁ E₁):=(actual_mated_open_cap hd hy H₁ hE₁).1
  have hKC:H₁ ''filledJuliaSet d y⊆cap d y H₁ E₁:=by
    rintro _ ⟨z,hz,rfl⟩
    change greenPotential d y (H₁.symm (H₁ z))<E₁
    rw[H₁.symm_apply_apply,greenPotential_zero_of_mem_filled hd hz]
    exact hE₁
  exact actual_positive_mated_cap_inside_core_neighborhood hd hy H₂ (hO.inter hCap)
    (hCore ▸ (subset_inter hKO hKC)) hξ
end GeneralMultibrot.ActualPrimitiveSharedCoreNestedCap

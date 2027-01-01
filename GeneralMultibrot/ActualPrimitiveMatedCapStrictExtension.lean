/- A literal open neighborhood of a closed positive Green cap contains
a strictly larger Green cap, within any given larger positive level.
No change of physical model or independent chart. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveMatedCapExtendedDirection
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveMatedCapRungeTransversality
namespace GeneralMultibrot.ActualPrimitiveMatedCapStrictExtension
set_option autoImplicit false

theorem actual_mated_cap_strict_extension
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    (H:ℂ≃ₜℂ){e E:ℝ}(he:0<e)(heE:e<E)
    {O:Set ℂ}(hO:IsOpen O)(hCore:closure (cap d y H e)⊆O):
    ∃t:ℝ,e<t∧t<E∧closure (cap d y H t)⊆O:=by
  let g:=matedGreen d y H
  have hg:Continuous g:=matedGreen_continuous hd y H
  have hCl:closure (cap d y H e)={z:ℂ|g z≤e}:=
    (actual_mated_green_closed_cap_full hd hy H he).1
  obtain ⟨_,_,_,hK,hKcl,_⟩:=actual_mated_open_cap hd hy H (he.trans heE)
  let S:=closure (cap d y H E)∩Oᶜ
  have hS:IsCompact S:=hK.inter_right hO.isClosed_compl
  have hOutside:∀z∈S,e<g z:=by
    intro z hz
    by_contra hn
    have hzCl:z∈closure (cap d y H e):=by rw[hCl];exact le_of_not_gt hn
    exact hz.2 (hCore hzCl)
  by_cases hS0:S.Nonempty
  · obtain ⟨w,hw,hMin⟩:=hS.exists_isMinOn hS0 hg.continuousOn
    let t:ℝ:=(e+min E (g w))/2
    have ht:e<t:=by dsimp[t];linarith[lt_min heE (hOutside w hw)]
    have htE:t<E:=by dsimp[t];linarith[min_le_left E (g w)]
    have htw:t<g w:=by dsimp[t];linarith[hOutside w hw,min_le_right E (g w)]
    refine ⟨t,ht,htE,?_⟩
    intro z hz
    by_contra hzo
    have hzS:z∈S:=⟨closure_mono (show cap d y H t ⊆ cap d y H E from fun z hz=>(show g z<t from hz).trans htE) hz,hzo⟩
    have hzLe:g z≤t:=by
      rw[(actual_mated_green_closed_cap_full hd hy H (he.trans ht)).1] at hz
      exact hz
    exact (not_lt_of_ge (hMin hzS)) (hzLe.trans_lt htw)
  · let t:ℝ:=(e+E)/2
    have ht:e<t:=by dsimp[t];linarith
    have htE:t<E:=by dsimp[t];linarith
    refine ⟨t,ht,htE,?_⟩
    intro z hz
    by_contra hzo
    exact hS0 ⟨z,closure_mono (show cap d y H t ⊆ cap d y H E from fun z hz=>(show g z<t from hz).trans htE) hz,hzo⟩

end GeneralMultibrot.ActualPrimitiveMatedCapStrictExtension

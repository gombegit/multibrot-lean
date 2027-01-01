/- The true original inverse-core chart selects all finite low test neighborhoods before the positive physical contour refinement. -/
module
public import GeneralMultibrot.CanonicalUniversalEnd
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
namespace GeneralMultibrot.ActualPrimitivePseudoLowSeeds
set_option autoImplicit false
theorem actual_source_low_test_neighborhood {X K:Set ℂ}{P T:ℂ→ℂ}{h k:ℝ}
    (A:AF X (𝓝ˢ K) P h)
    (Aonto:∀s>0,∃O∈𝓝ˢ K,O∩X⊆P '' S (min s h))
    (hTm:MapsTo T (S h) (S k))
    (hLow:∀ε>0,∃δ>0,∀z∈S h,z.im<δ→(T z).im<ε)
    {ε:ℝ}(hε:0<ε):
    ∃O:Set ℂ,IsOpen O∧K⊆O∧∀z∈O∩X,∃u∈S h,P u=z∧T u∈S ε:=by
  obtain ⟨δ,hδ,hT⟩:=hLow ε hε
  obtain ⟨W,hW,hIm⟩:=Aonto δ hδ
  obtain ⟨O,hOo,hKO,hOW⟩:=mem_nhdsSet_iff_exists.1 hW
  refine ⟨O,hOo,hKO,?_⟩
  intro z hz
  obtain ⟨u,hu,hP⟩:=hIm ⟨hOW hz.1,hz.2⟩
  have hu':u∈S h:=S_mono (min_le_right _ _) hu
  exact ⟨u,hu',hP,⟨(hTm hu').1,hT u hu' (hu.2.trans_le (min_le_left _ _))⟩⟩

/-- The same original source end's physical neighborhood works for
the finitely many chosen tests. -/
theorem actual_source_all_low_tests {ξ:Type}[Fintype ξ]
    {X K:Set ℂ}{P T:ℂ→ℂ}{h k:ℝ}
    (A:AF X (𝓝ˢ K) P h)
    (Aonto:∀s>0,∃O∈𝓝ˢ K,O∩X⊆P '' S (min s h))
    (hTm:MapsTo T (S h) (S k))
    (hLow:∀ε>0,∃δ>0,∀z∈S h,z.im<δ→(T z).im<ε)
    (ε:ξ→ℝ)(hε:∀j,0<ε j):
    ∃O:Set ℂ,IsOpen O∧K⊆O∧∀j,∀z∈O∩X,∃u∈S h,P u=z∧T u∈S (ε j):=by
  classical
  choose O hOo hKO hAll using fun j=>actual_source_low_test_neighborhood A Aonto hTm hLow (hε j)
  refine ⟨⋂j,O j,isOpen_iInter_of_finite hOo,subset_iInter hKO,?_⟩
  intro j z hz
  exact hAll j z ⟨mem_iInter.1 hz.1 j,hz.2⟩


end GeneralMultibrot.ActualPrimitivePseudoLowSeeds

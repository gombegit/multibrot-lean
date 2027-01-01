/-
Private general-degree Multibrot H4′. PhysicalLowerGap certificate
directly constructed from the true canonical fine AF chart at the
actual compact flower. Uniform low projection follows from AF.low;
no independent low-width or endpoint-continuity condition.
-/
module
public import GeneralMultibrot.ActualDLAttachedPrefixPhysicalGaps
public import GeneralMultibrot.CanonicalIdealA

@[expose] public section
open Set Filter Topology Function unitInterval
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum (ProperIdealPath)
noncomputable section
namespace GeneralMultibrot.ActualDLAttachedPrefixLabels
set_option maxHeartbeats 1200000

/-- Actual canonical flower-trivial lower gap certificate. The fine
chart's true compact physical island E is enclosed in the chosen
old open collar O. Its genuine low-end filter supplies a uniform
low strip there. The actual fine domain Z is included in the old
physical surface Y; the original lifted positive-time trace has
exact physical projection in that domain. -/
theorem actual_physical_lower_gap_of_AF {X:Type*}{Y Z E O:Set ℂ}
    {p:X→Y}{α:I→X}(hZY:Z⊆Y)(hO:IsOpen O)(hEO:E⊆O)
    {Q:ℂ→ℂ}{h:ℝ}(F:AF Z (𝓝ˢ E) Q h){J K:Set ℝ}
    (β:ProperIdealPath h 0 0 J K)
    (hRel:∀t∈Ioo (0:I) 1,(p (α t):ℂ)=Q (β.path t)):
    Nonempty (PhysicalLowerGap p (Subtype.val⁻¹'O) α):=by
  classical
  obtain ⟨ε,hε,hLow⟩:=F.low O (hO.mem_nhdsSet.mpr hEO)
  let P:ℂ→Y:=fun z=>if hz:z∈S h then ⟨Q z,hZY (F.maps hz)⟩ else p (α 0)
  have hEq:∀z∈S h,(P z:ℂ)=Q z:=fun z hz=>by simp [P,hz]
  have hP:ContinuousOn P (S h):=by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc:Continuous (fun z:S h=>(⟨Q z,hZY (F.maps z.2)⟩:Y)):=
      (continuousOn_iff_continuous_domRestrict.mp F.diff.continuousOn).subtype_mk _
    exact hc.congr (fun z=>Subtype.ext (hEq z z.2).symm)
  refine ⟨⟨h,J,K,β,P,hP,?_ ,ε,hε,?_⟩⟩
  · intro t ht
    apply Subtype.ext
    exact (hRel t ht).trans (hEq _ (β.interior t ht)).symm
  · intro z hz hzi
    change (P z:ℂ)∈O
    rw [hEq z hz]
    exact hLow z hz hzi

/-- Physical one-hole collar O\C really encloses enlarged E.
The removed old bush C may itself lie inside E, so E⊆O\C is
NOT assumed. Genuine fine/old complement inclusion removes C
from every actual projected positive-time point. -/
theorem actual_physical_lower_gap_in_one_hole_of_AF {X:Type*}{Y Z E C O:Set ℂ}
    {p:X→Y}{α:I→X}(hZY:Z⊆Y)(hYC:Y⊆Cᶜ)(hO:IsOpen O)(hEO:E⊆O)
    {Q:ℂ→ℂ}{h:ℝ}(F:AF Z (𝓝ˢ E) Q h){J K:Set ℝ}
    (β:ProperIdealPath h 0 0 J K)
    (hRel:∀t∈Ioo (0:I) 1,(p (α t):ℂ)=Q (β.path t)):
    Nonempty (PhysicalLowerGap p (Subtype.val⁻¹'(O\C)) α):=by
  have he:(Subtype.val:Y→ℂ)⁻¹'(O\C)=Subtype.val⁻¹'O:=by
    ext y;exact ⟨fun hy=>hy.1,fun hy=>⟨hy,hYC y.2⟩⟩
  rw [he]
  exact actual_physical_lower_gap_of_AF hZY hO hEO F β hRel

end GeneralMultibrot.ActualDLAttachedPrefixLabels

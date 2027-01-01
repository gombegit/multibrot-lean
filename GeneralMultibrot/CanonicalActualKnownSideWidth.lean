/-
Private all-degree Multibrot. Actual inner-only horizontal marked
side width comparison starting from an independently chosen already
measured source rectangle. Genuine far marking uniqueness and actual
marked-width uniqueness identify that rectangle exactly with the one
used in the width monotonicity proof; the target side intervals are
those with the exact transported actual real endpoints.
-/
module
public import GeneralMultibrot.CanonicalActualHorizontalWidthMonotonicity
public import GeneralMultibrot.CanonicalActualMarkedWidthIdentity
public import GeneralMultibrot.CanonicalActualFarMarkIdentity

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualHorizontalWidthMonotonicity
open GeneralMultibrot.CanonicalActualMarkedWidthIdentity
open GeneralMultibrot.CanonicalActualFarMarkIdentity
noncomputable section
namespace GeneralMultibrot.CanonicalActualKnownSideWidth

/-- Actual transferred full measured side rectangle for a given source
rectangle. The genuine E is shared for all marks of the actual inner
end family. Any independently chosen source width W is compared, not
just a convenient existential rectangle width. -/
theorem actual_inner_flower_known_source_side_width {ι:Type*}{Y Y':Set ℂ}{N N':ι→Filter ℂ}
    {P Q:ι→ℂ→ℂ}{h k:ι→ℝ}{J:ℂ→ℂ}(H:Sys Y N P h)(K:Sys Y' N' Q k)
    (I₀:Set ι)(E:∀i∈I₀,EndTransport (P i) (Q i) J (h i) (k i))
    (hfib:∀(i:ι)(hi:i∈I₀) z,z∈S (h i)→∀w∈S (h i),P i z=P i w→(E i hi).T z=(E i hi).T w→z=w)
    (a:Arc P h)(hae:a.e∈I₀)(haf:a.f∈I₀){l u c d:ℝ}(hlu:l<u)(hcd:c<d)
    {r₀:ℝ→ℝ}(hr₀:∀ x:ℝ,Tendsto a.T' (𝓝[S (h a.f)] (x:ℂ)) (𝓝[S (h a.e)] ((r₀ x:ℂ)+h a.e*I)))
    {W:ℝ}{F G:ℂ→ℂ}
    (A:FullMarkedHPRectangle W (lowerMark (h a.e) '' Ioo l u) (farMark (h a.e) r₀ '' Ioo c d) F G):
    ∃ b:Arc Q k,b.e=a.e∧b.f=a.f∧
      ∃ r':ℝ→ℝ,
        (∀ x:ℝ,Tendsto b.T' (𝓝[S (k a.f)] (x:ℂ)) (𝓝[S (k a.e)] ((r' x:ℂ)+k a.e*I)))∧
        ∃ V F' G',FullMarkedHPRectangle V
          (lowerMark (k a.e) '' Ioo ((E a.e hae).k l) ((E a.e hae).k u))
          (farMark (k a.e) r' '' Ioo ((E a.f haf).k c) ((E a.f haf).k d)) F' G'∧W≤V:=by
  obtain ⟨b,he,hf,r,r',hr,hr',W₀,V,F₀,G₀,F',G',hA,hB,hWV⟩:=
    actual_inner_flower_side_monotone_partial H K I₀ E hfib a hae haf hlu hcd
  have hrr:r=r₀:=actual_far_boundary_mark_eq (H.pos a.f) hr hr₀
  rw [hrr] at hA
  have hW:W=W₀:=actual_same_marked_HP_width A hA
  rw [←hW] at hWV
  simp only [actual_marked_transport_image] at hB
  exact ⟨b,he,hf,r',hr',V,F',G',hB,hWV⟩

end GeneralMultibrot.CanonicalActualKnownSideWidth

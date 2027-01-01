/- A sequence in the genuine compact model corridor approaching a
nonzero boundary label has a cofinal subsequence which is either
exactly constant, genuinely distinct boundary, or genuinely
distinct attracting fixed-point. In the last case both coefficient
and fixed point are nonzero. -/
module
public import GeneralMultibrot.ActualPrimitiveBoundaryCenterCorridor
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
namespace GeneralMultibrot.ActualPrimitiveBoundaryLabelSequenceSplit

theorem actual_boundary_label_sequence_split {d:ℕ}(hd:2≤d){Y:Set ℂ}
    (hClass:∀y∈Y,y∈frontier (multibrotSet d)∨∃b:ℂ,criticalIter d y b=b∧‖(d:ℂ)*b^(d-1)‖<1)
    {y:Y}(hy0:y.val≠0){u:ℕ→Y}(hu:Tendsto u atTop (𝓝 y)):
    ∃s:ℕ→ℕ,StrictMono s∧
      ((∀j,u (s j)=y)∨
       (∀j,(u (s j)).val∈frontier (multibrotSet d)∧(u (s j)).val≠y.val)∨
       (∃b:ℕ→ℂ,∀j,(u (s j)).val≠y.val∧(u (s j)).val≠0∧
         criticalIter d (u (s j)).val (b j)=b j∧b j≠0∧‖(d:ℂ)*(b j)^(d-1)‖<1)):=by
  have hv:Tendsto (fun j=>(u j).val) atTop (𝓝 y.val):=continuous_subtype_val.continuousAt.tendsto.comp hu
  have hCases:∀ᶠ j in atTop,u j=y∨((u j).val∈frontier (multibrotSet d)∧(u j).val≠y.val)∨
      (∃b:ℂ,(u j).val≠y.val∧(u j).val≠0∧criticalIter d (u j).val b=b∧b≠0∧‖(d:ℂ)*b^(d-1)‖<1):=by
    filter_upwards[hv.eventually_ne hy0] with j hz
    by_cases h:u j=y
    · exact Or.inl h
    have hne:(u j).val≠y.val:=fun he=>h (Subtype.ext he)
    rcases hClass (u j).val (u j).property with H|⟨b,hb,hAtt⟩
    · exact Or.inr (Or.inl ⟨H,hne⟩)
    · have hb0:b≠0:=by
        intro he
        subst b
        exact hz (by simpa[criticalIter,zero_pow (by omega:d≠0)] using hb)
      exact Or.inr (Or.inr ⟨b,hne,hz,hb,hb0,hAtt⟩)
  rcases frequently_or_distrib.1 hCases.frequently with h|h
  · obtain ⟨s,hs,hS⟩:=extraction_of_frequently_atTop h
    exact ⟨s,hs,Or.inl hS⟩
  · rcases frequently_or_distrib.1 h with h|h
    · obtain ⟨s,hs,hS⟩:=extraction_of_frequently_atTop h
      exact ⟨s,hs,Or.inr (Or.inl hS)⟩
    · obtain ⟨s,hs,hS⟩:=extraction_of_frequently_atTop h
      choose b hb using hS
      exact ⟨s,hs,Or.inr (Or.inr ⟨b,hb⟩)⟩

end GeneralMultibrot.ActualPrimitiveBoundaryLabelSequenceSplit

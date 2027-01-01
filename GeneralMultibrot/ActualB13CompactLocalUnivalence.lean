/- A genuinely compact physical little phase on which a regular
iterate is injective has one open injectivity neighborhood.
Pointwise inverse germs alone are not silently enlarged. -/
module
public import GeneralMultibrot.CanonicalIdealA
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ActualNormalizedFilledEnd

theorem actual_compact_injective_neighborhood {X Y:Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {K:Set X}(hK:IsCompact K){f:X→Y}(hf:Continuous f)(hI:InjOn f K)
    (hLocal:∀x∈K,∃U:Set X,IsOpen U∧x∈U∧InjOn f U):
    ∃W:Set X,IsOpen W∧K⊆W∧InjOn f W:=by
  classical
  let I:= {U:Set X//IsOpen U∧InjOn f U}
  let E:Set (X×X):={xy|f xy.1≠f xy.2}∪⋃U:I,(U.val×ˢU.val)
  have hE:IsOpen E:=by
    refine (isOpen_ne_fun (hf.comp continuous_fst) (hf.comp continuous_snd)).union ?_
    exact isOpen_iUnion fun U:I=>U.property.1.prod U.property.1
  have hKK:K×ˢK⊆E:=by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    by_cases h:x=y
    · subst y
      obtain ⟨U,hU,hxU,hIU⟩:=hLocal x hx
      exact Or.inr (mem_iUnion.2 ⟨⟨U,hU,hIU⟩,hxU,hxU⟩)
    · exact Or.inl (fun he=>h (hI hx hy he))
  obtain ⟨A,B,hA,hB,hKA,hKB,hAB⟩:=generalized_tube_lemma hK hK hE hKK
  refine ⟨A∩B,hA.inter hB,subset_inter hKA hKB,?_⟩
  intro x hx y hy he
  rcases hAB (show (x,y)∈A×ˢB from ⟨hx.1,hy.2⟩) with h|h
  · exact False.elim (h he)
  · obtain ⟨U,hxU,hyU⟩:=mem_iUnion.1 h
    exact U.property.2 hxU hyU he

end GeneralMultibrot.ActualNormalizedFilledEnd

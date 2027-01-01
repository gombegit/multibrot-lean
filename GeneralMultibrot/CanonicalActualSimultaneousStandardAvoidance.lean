/-
Private general-degree Multibrot AL6.6. A true finite system of
disjoint proper physical standard radial cuts is lifted to the
actual universal PLANE cover. Individual flower-class avoidance
witnesses with endpoints in the SAME lifted low collars imply one
physical path avoiding the ENTIRE actual standard system. This
uses no assumed transverse finite crossing representative.
-/
module
public import GeneralMultibrot.PrimitiveLiftedLines

@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.PrimitiveLiftedLines GeneralMultibrot.PrimitiveLineSimultaneous
noncomputable section
namespace GeneralMultibrot.CanonicalActualSimultaneousStandardAvoidance
set_option maxHeartbeats 1700000

/-- Simultaneous avoidance for genuine actual physical standard cuts,
from individual avoidance in one fixed pair of lifted collar regions.
The infinite lift family, its local finiteness and complete physical
preimage are derived from the actual finite embedded cut system. -/
theorem actual_simultaneous_standard_avoidance {ι Y:Type*}[Finite ι][TopologicalSpace Y][T2Space Y]
    {P:ℂ→Y}(hP:IsCoveringMap P)(ℓ:ι→ℝ→Y)
    (hℓ:∀i,IsClosedEmbedding (ℓ i))(hDis:∀i j,i≠j→Disjoint (range (ℓ i)) (range (ℓ j)))
    {A B:Set ℂ}(hA:IsOpen A)(hAc:IsPreconnected A)(hAn:A.Nonempty)
    (hB:IsOpen B)(hBc:IsPreconnected B)(hBn:B.Nonempty)
    (hIndividual:∀i,∃u∈A,∃v∈B,∃γ:Path u v,∀t,P (γ t)∉range (ℓ i)):
    ∃u∈A,∃v∈B,∃γ:Path u v,∀t,P (γ t)∉⋃i,range (ℓ i):=by
  classical
  obtain ⟨e,hProj,_,hEDis,hLF,hUnion⟩:=actual_lifted_line_system P ℓ hP hℓ hDis
  have hEach(a:LiftIndex P ℓ):((A∩positive e a).Nonempty∧(B∩positive e a).Nonempty)∨
      ((A∩negative e a).Nonempty∧(B∩negative e a).Nonempty):=by
    obtain ⟨u,hu,v,hv,γ,hγ⟩:=hIndividual a.1
    have hClear:range γ⊆(line e a)ᶜ:=by
      rintro _ ⟨t,rfl⟩ hz
      rw [line_eq_range] at hz
      obtain ⟨r,hr⟩:=hz
      exact hγ t ⟨r,by rw [←hr];exact (hProj a r).symm⟩
    have hCon:IsPreconnected (range γ):=isPreconnected_range γ.continuous
    have hUP:u∈range γ:=⟨0,γ.source⟩
    have hVP:v∈range γ:=⟨1,γ.target⟩
    have hCover:range γ⊆positive e a∪negative e a:=by rw [side_cover];exact hClear
    rcases hCover hUP with hp|hn
    · have hStay:=hCon.subset_left_of_subset_union (positive_open e a) (negative_open e a) (side_disjoint e a) hCover ⟨u,hUP,hp⟩
      exact Or.inl ⟨⟨u,hu,hp⟩,⟨v,hv,hStay hVP⟩⟩
    · have hStay:=hCon.subset_left_of_subset_union (negative_open e a) (positive_open e a) (side_disjoint e a).symm
          (by rw [union_comm];exact hCover) ⟨u,hUP,hn⟩
      exact Or.inr ⟨⟨u,hu,hn⟩,⟨v,hv,hStay hVP⟩⟩
  obtain ⟨u,hu,v,hv,γ,hγ⟩:=actual_path_avoiding_all_lines e hLF hEDis hA hAc hAn hB hBc hBn hEach
  refine ⟨u,hu,v,hv,γ,fun t=>?_⟩
  have ht:=hγ t
  change γ t∉⋃a,line e a at ht
  rwa [hUnion] at ht

end GeneralMultibrot.CanonicalActualSimultaneousStandardAvoidance

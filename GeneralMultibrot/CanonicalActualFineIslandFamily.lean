/-
Private general-degree Multibrot. Complete genuine finite
family of physical fine islands, of an arbitrary actual
polynomial iterate over disjoint compact connected target
flowers. Every physical inverse component contains an inverse
of its designated target mark (actual polynomial proper/open
component onto theorem); hence all and only such components
can be indexed finitely. No arbitrary chosen subset of islands.
-/
module
public import GeneralMultibrot.ActualFineIslandMarkCensus
public import GeneralMultibrot.ActualPreimageFullness

@[expose] public section
open Set Filter Topology Function Complex Bornology Metric
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot GeneralMultibrot.ActualFineIslandMarkCensus GeneralMultibrot.ActualPreimageFullness
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualMarkedPreimageIsolation GeneralMultibrot.PrimitiveMarkedContacts
set_option maxHeartbeats 1800000

/-- Actual family of ALL connected components of an actual
iterated polynomial preimage of one physical compact flower,
represented exactly as the image of the finite marked fiber. -/
theorem actual_fine_components_eq_mark_image {d:ℕ} (hd:2≤d) (c:ℂ) (t:ℕ)
    {B:Set ℂ}(hB:IsCompact B)(hBc:IsPreconnected B){b:ℂ}(hb:b∈B) :
    {C:Set ℂ|∃ z∈((criticalIter d c)^[t])⁻¹'B,
      C=connectedComponentIn (((criticalIter d c)^[t])⁻¹'B) z} =
    (connectedComponentIn (((criticalIter d c)^[t])⁻¹'B)) ''
      (((criticalIter d c)^[t])⁻¹' {b}) := by
  ext C
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨v,hv,hvb⟩:=actual_fine_component_contains_mark hd c t hB hBc hz hb
    exact ⟨v,hvb,(connectedComponentIn_eq hv).symm⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v,show ((criticalIter d c)^[t]) v∈B from (mem_singleton_iff.mp hv).symm ▸ hb,rfl⟩

/-- Complete physical fine-island census, pairwise disjoint,
exhaustive over the whole actual preimage, each component true
compact full and nontrivial whenever the old target is. -/
theorem actual_fine_island_family {d:ℕ}(hd:2≤d)(c:ℂ)(t:ℕ)
    {p:ℕ}(B:Fin p→Set ℂ)(b:Fin p→ℂ)
    (hB:∀i,IsCompact (B i))(hBc:∀i,IsPreconnected (B i))
    (hBfull:∀i,IsPreconnected (B i)ᶜ)(hBnon:∀i,(B i).Nontrivial)
    (hb:∀i,b i∈B i)(hBd:∀i j,i≠j→Disjoint (B i) (B j)) :
    ∃ m:ℕ,∃ K:Fin m→Set ℂ,∃ i:Fin m→Fin p,∃ z:Fin m→ℂ,
      (∀j,((criticalIter d c)^[t]) (z j)∈B (i j)∧
        K j=connectedComponentIn (((criticalIter d c)^[t])⁻¹' B (i j)) (z j))∧
      (∀j,IsCompact (K j)∧IsPreconnected (K j)∧IsPreconnected (K j)ᶜ∧(K j).Nontrivial)∧
      (∀j k,j≠k→Disjoint (K j) (K k))∧
      (⋃j,K j)=((criticalIter d c)^[t])⁻¹'(⋃i,B i) := by
  classical
  let F:=((criticalIter d c)^[t])
  let L:=fun i:Fin p=>{C:Set ℂ|∃ z∈F⁻¹'B i,C=connectedComponentIn (F⁻¹'B i) z}
  have hL:∀i,(L i).Finite:=by
    intro i
    rw [show L i=(connectedComponentIn (F⁻¹'B i)) '' (F⁻¹' {b i}) from
      actual_fine_components_eq_mark_image hd c t (hB i) (hBc i) (hb i)]
    exact (actual_iterate_finite_fiber hd c t _).image _
  let I:=⋃ i,L i
  have hI:I.Finite:=Set.finite_iUnion hL
  letI:Fintype I:=hI.fintype
  let m:=Fintype.card I
  let e:Fin m≃I:=(Fintype.equivFin I).symm
  let K:Fin m→Set ℂ:=fun j=>(e j).1
  have hKI:Injective K:=fun j k h=>e.injective (Subtype.ext h)
  have hW(j:Fin m):∃ i:Fin p,∃ z:ℂ,F z∈B i∧K j=connectedComponentIn (F⁻¹'B i) z:=by
    obtain ⟨i,hC⟩:=mem_iUnion.mp (e j).2
    obtain ⟨z,hz,hEq⟩:=hC
    exact ⟨i,z,hz,hEq⟩
  choose i z hz hK using hW
  have hCont:Continuous F:=return_continuous d c t
  have hOpen:IsOpenMap F:=iterate_isOpenMap hd c t
  have hKb(j:Fin m):IsBounded (K j):=by
    rw [hK j]
    exact (iterate_preimage_bounded hd c t (hB (i j)).isBounded).subset (connectedComponentIn_subset _ _)
  have hKm(j:Fin m):MapsTo F (K j) (B (i j)):=by
    rw [hK j];exact connectedComponentIn_subset _ _
  refine ⟨m,K,i,z,fun j=>⟨hz j,hK j⟩,?_,?_,?_⟩
  · intro j
    have hKc:IsClosed (K j):=by rw [hK j];exact ((hB (i j)).isClosed.preimage hCont).connectedComponentIn
    have hKconn:IsPreconnected (K j):=by rw [hK j];exact isPreconnected_connectedComponentIn
    have hFull:IsPreconnected (K j)ᶜ:=by
      rw [hK j]
      exact compact_preimage_component_full hCont hOpen (hB (i j)) (hBfull (i j)) (hK j ▸ hKb j)
    have hNon:(K j).Nontrivial:=by
      obtain ⟨u,hu,v,hv,huv⟩:=hBnon (i j)
      obtain ⟨u',hu',huF⟩:=actual_fine_component_contains_mark hd c t (hB (i j)) (hBc (i j)) (hz j) hu
      obtain ⟨v',hv',hvF⟩:=actual_fine_component_contains_mark hd c t (hB (i j)) (hBc (i j)) (hz j) hv
      refine ⟨u', (hK j).symm ▸ hu', v',(hK j).symm ▸ hv',?_⟩
      intro he
      exact huv (huF.symm.trans ((congrArg F he).trans hvF))
    exact ⟨Metric.isCompact_of_isClosed_isBounded hKc (hKb j),hKconn,hFull,hNon⟩
  · intro j k hjk
    rw [disjoint_left]
    intro w hw hw'
    by_cases he:i j=i k
    · have h1:w∈connectedComponentIn (F⁻¹'B (i j)) (z j):=hK j ▸ hw
      have h2:w∈connectedComponentIn (F⁻¹'B (i j)) (z k):=he.symm ▸ (hK k ▸ hw')
      have hEq:K j=K k:=by
        rw [hK j,hK k,←he]
        exact (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm
      exact hjk (hKI hEq)
    · exact disjoint_left.mp (hBd _ _ he) (hKm j hw) (hKm k hw')
  · ext w;constructor
    · intro hw
      obtain ⟨j,hj⟩:=mem_iUnion.mp hw
      exact mem_iUnion.mpr ⟨i j,hKm j hj⟩
    · intro hw
      obtain ⟨i₀,hi₀⟩:=mem_iUnion.mp (show F w∈⋃i,B i from hw)
      let C:=connectedComponentIn (F⁻¹'B i₀) w
      have hC:C∈I:=mem_iUnion.mpr ⟨i₀,w,hi₀,rfl⟩
      let j:=e.symm ⟨C,hC⟩
      have he:K j=C:=congrArg Subtype.val (e.apply_symm_apply ⟨C,hC⟩)
      exact mem_iUnion.mpr ⟨j,he.symm ▸ mem_connectedComponentIn hi₀⟩

end GeneralMultibrot.CanonicalFullContinuum

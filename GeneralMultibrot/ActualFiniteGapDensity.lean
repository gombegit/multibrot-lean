/- Exact finite exceptional-set closure argument for genuine parameter
gap cuts. This is topology only: the dynamical side and finite
itinerary certificates remain explicit. -/
module
public import GeneralMultibrot.TopologyCore
public import Mathlib.Topology.Perfect
@[expose] public section
noncomputable section
open Set Filter Topology Function
namespace GeneralMultibrot.ActualFiniteGapDensity
variable {X:Type*} [TopologicalSpace X] [T1Space X]

/-- A nontrivial continuum has no isolated points. Removing finitely
many exceptional parameters leaves a set dense in it. -/
theorem connected_diff_finite_dense {K F:Set X}
    (hK:IsPreconnected K)(hNon:K.Nontrivial)(hF:F.Finite):
    K⊆closure (K\F):=by
  have hP:=preperfect_iff_nhds.1 (hK.preperfect_of_nontrivial hNon)
  intro x hx
  apply mem_closure_iff.2
  intro O hO hxO
  let B:=F\{x}
  have hBo:IsOpen Bᶜ:=((hF.subset sdiff_subset).isClosed).isOpen_compl
  have hxB:x∈Bᶜ:=by simp [B]
  have hOB:(O∩Bᶜ)∈𝓝 x:=(hO.inter hBo).mem_nhds ⟨hxO,hxB⟩
  obtain ⟨y,hy,hyx⟩:=hP x hx (O∩Bᶜ) hOB
  refine ⟨y,hy.1.1,hy.2,?_⟩
  intro hyF
  exact hy.1.2 ⟨hyF,hyx⟩

/-- A generic finite-horizon failure on an open neighborhood extends
to an exceptional point. If all actual gap boundaries in K belong
to the retained locus, excluded points lie on a STRICT gap side. -/
theorem finite_gap_of_local_generic_failure {K N F:Set X}
    (hK:IsPreconnected K)(hNon:K.Nontrivial)(hF:F.Finite)
    {ι:Type*}[Finite ι](U:ι→Set X)(hU:∀i,IsOpen (U i))
    (hFront:∀i,K∩frontier (U i)⊆N)
    {x:X}(hx:x∈K)(hxN:x∉N)
    {O:Set X}(hO:IsOpen O)(hxO:x∈O)
    (hBad:∀y∈(K\F)∩O,∃ i,y∈U i):
    ∃i,x∈U i:=by
  have hD:=connected_diff_finite_dense hK hNon hF hx
  have hxCl:x∈closure ((K\F)∩O):=by
    apply mem_closure_iff.2
    intro V hV hxV
    obtain ⟨y,hyVO,hyK⟩:=mem_closure_iff.1 hD (V∩O) (hV.inter hO) ⟨hxV,hxO⟩
    exact ⟨y,hyVO.1,hyK,hyVO.2⟩
  have hSub:(K\F)∩O⊆⋃i,closure (U i):=by
    intro y hy
    obtain ⟨i,hi⟩:=hBad y hy
    exact mem_iUnion.2 ⟨i,subset_closure hi⟩
  have hxC:x∈⋃i,closure (U i):=
    closure_minimal hSub (isClosed_iUnion_of_finite fun i=>isClosed_closure) hxCl
  obtain ⟨i,hi⟩:=mem_iUnion.1 hxC
  refine ⟨i,?_⟩
  by_contra hxi
  apply hxN
  exact hFront i ⟨hx,by rw [(hU i).frontier_eq];exact ⟨hi,hxi⟩⟩

/-- If local finite interior survival persists for generic points,
the center itself cannot belong to the open gap side. -/
theorem no_gap_of_local_generic_survival {K F U O:Set X}
    (hK:IsPreconnected K)(hNon:K.Nontrivial)(hF:F.Finite)
    {x:X}(hx:x∈K)(hU:IsOpen U)(hO:IsOpen O)(hxO:x∈O)
    (hGood:∀y∈(K\F)∩O,y∉U):
    x∉U:=by
  intro hxU
  have hD:=connected_diff_finite_dense hK hNon hF hx
  obtain ⟨y,hyUO,hyK⟩:=mem_closure_iff.1 hD (U∩O) (hU.inter hO) ⟨hxU,hxO⟩
  exact hGood y ⟨hyK,hyUO.2⟩ hyUO.1

end GeneralMultibrot.ActualFiniteGapDensity

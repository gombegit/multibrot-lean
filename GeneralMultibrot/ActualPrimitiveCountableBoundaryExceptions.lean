/- Dense regular physical boundary after deleting any countable
exceptional parameter set. The boundary of a nontrivial compact
connected plane copy has no isolated points by the preceding
elementary punctured-ball theorem. Its compact Hausdorff subtype
is Baire; no local connectedness of that copy is used. -/
module
public import GeneralMultibrot.ActualPrimitiveFiniteBoundaryExceptions
public import GeneralMultibrot.ActualParameterCensus
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Baire.Lemmas
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveFiniteBoundaryExceptions
open GeneralMultibrot.ActualParameterCensus
namespace GeneralMultibrot.ActualPrimitiveCountableBoundaryExceptions
set_option maxHeartbeats 2300000

theorem actual_boundary_minus_countable_dense {N E:Set ℂ}
    (hN:IsCompact N)(hConn:IsPreconnected N)(hNon:N.Nontrivial)(hE:E.Countable):
    frontier N⊆closure (frontier N\E):=by
  let F:=frontier N
  have hF:IsCompact F:=hN.of_isClosed_subset isClosed_frontier
    (hN.isClosed.closure_eq ▸ frontier_subset_closure)
  letI : CompactSpace F:=isCompact_iff_compactSpace.1 hF
  let V:ℂ→Set F:=fun c=>{w:F|(w:ℂ)≠c}
  have hVo(c:ℂ):IsOpen (V c):=isOpen_compl_singleton.preimage continuous_subtype_val
  have hVD(c:ℂ):Dense (V c):=by
    intro x
    apply _root_.mem_closure_iff.2
    intro O hO hxO
    by_cases he:(x:ℂ)=c
    swap
    · exact ⟨x,hxO,he⟩
    obtain ⟨r,hr,hB⟩:=Metric.mem_nhds_iff.1 (hO.mem_nhds hxO)
    obtain ⟨y,hyF,hyB,hyne⟩:=actual_nontrivial_closed_connected_boundary_no_isolated
      hN.isClosed hConn hNon x.property hr
    let y':F:=⟨y,hyF⟩
    have hy':y'∈ball x r:=hyB
    exact ⟨y',hB hy',fun h=>hyne (h.trans he.symm)⟩
  have hAll:Dense (⋂c∈E,V c):=dense_biInter_of_isOpen (fun c _=>hVo c) hE (fun c _=>hVD c)
  intro x hx
  apply _root_.mem_closure_iff.2
  intro O hO hxO
  let O':Set F:=Subtype.val⁻¹' O
  have hO'o:IsOpen O':=hO.preimage continuous_subtype_val
  let x':F:=⟨x,hx⟩
  have hx':x'∈O':=hxO
  obtain ⟨y,hyO,hy⟩:=_root_.mem_closure_iff.1 (hAll x') O' hO'o hx'
  have hyE:(y:ℂ)∉E:=fun h=> (mem_iInter₂.1 hy (y:ℂ) h) rfl
  exact ⟨y.val,hyO,y.property,hyE⟩

theorem actual_nonrepeating_boundary_dense {d:ℕ}(hd:2≤d){N E:Set ℂ}
    (hN:IsCompact N)(hConn:IsPreconnected N)(hNon:N.Nontrivial)(hE:E.Countable):
    frontier N⊆closure {c:ℂ|c∈frontier N∧c∉E∧Injective (criticalOrbit d c)}:=by
  have hC: (E∪repeatingCriticalExceptional d).Countable:=hE.union (repeatingCriticalExceptional_countable hd)
  apply (actual_boundary_minus_countable_dense hN hConn hNon hC).trans
  apply closure_mono
  intro c hc
  refine ⟨hc.1,fun he=>hc.2 (Or.inl he),?_⟩
  exact not_not.mp (show ¬¬Injective (criticalOrbit d c) from fun he=>hc.2 (Or.inr he))

theorem actual_nonrepeating_boundary_cover_extends {d:ℕ}(hd:2≤d){N E C:Set ℂ}
    (hN:IsCompact N)(hConn:IsPreconnected N)(hNon:N.Nontrivial)(hE:E.Countable)
    (hC:IsClosed C)
    (hCover:{c:ℂ|c∈frontier N∧c∉E∧Injective (criticalOrbit d c)}⊆C):
    frontier N⊆C:=
  (actual_nonrepeating_boundary_dense hd hN hConn hNon hE).trans (closure_minimal hCover hC)

end GeneralMultibrot.ActualPrimitiveCountableBoundaryExceptions

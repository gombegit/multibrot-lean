/- A genuine strict dynamical ring between the actual Jordan puzzle
pieces is connected. The inner closure is proven full from the
Jordan theorem, rather than inferred from simple connectivity. -/
module
public import GeneralMultibrot.CanonicalPhysicalDomainTopology
public import GeneralMultibrot.ActualGenericPuzzleJordan
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualGenericPuzzleJordan
namespace GeneralMultibrot.ActualNestedJordanRingConnected

theorem actual_nested_Jordan_ring_preconnected {O U:Set ℂ}
    (hO:IsOpen O)(hOc:IsPreconnected O)(hU:TauCeti.IsJordanDomain U)
    (hKO:closure U⊆O):IsPreconnected (O\closure U):=by
  have hJ:=hU.isJordanCurve_frontier
  have hEq:U=TauCeti.filledHull (frontier U)\frontier U:=
    hJ.eq_filledHull_sdiff_of_isOpen_of_isBounded hU.isOpen hU.isBounded
  have hCl:closure U=TauCeti.filledHull (frontier U):=
    (congrArg closure hEq).trans hJ.closure_filledHull_sdiff
  have hFull:IsPreconnected (closure U)ᶜ:=by
    rw [hCl]
    exact (TauCeti.isConnected_compl_filledHull (by simp [Complex.rank_real_complex])
      hJ.isCompact.isBounded).isPreconnected
  obtain ⟨x,hx⟩:=hU.nonempty
  obtain ⟨ε,hε,hB⟩:=Metric.isOpen_iff.1 hU.isOpen x hx
  have hn:(closure U).Nontrivial:=by
    refine ⟨x,subset_closure hx,x+(ε/2:ℝ),subset_closure (hB ?_),?_⟩
    · have he:x+((ε/2:ℝ):ℂ)-x=((ε/2:ℝ):ℂ):=by ring
      rw [Metric.mem_ball,dist_eq_norm,he,Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith
    · intro h
      have h0:((ε/2:ℝ):ℂ)=0:=by linear_combination h.symm
      have hn:(ε/2:ℝ)=0:=by exact_mod_cast h0
      linarith
  obtain ⟨φ,Θ,E⟩:=exterior_pair_exists hU.isCompact_closure
      hU.isConnected.isPreconnected.closure hFull hn
  exact E.conn_sdiff isClosed_closure hO hOc hKO

end GeneralMultibrot.ActualNestedJordanRingConnected

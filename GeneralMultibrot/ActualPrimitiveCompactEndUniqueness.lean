/- Exact uniqueness of the compact endpoint label under the literal
EndTo neighborhood formulation. No inner boundary local connectivity
or punctured continuum connectivity is needed. -/
module
public import GeneralMultibrot.ActualPrimitiveMarkedCollapse
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualPrimitiveMarkedCollapse
namespace GeneralMultibrot.ActualPrimitiveCompactEndUniqueness
set_option autoImplicit false
set_option Elab.async false

theorem actual_compact_local_exterior_nonempty {K U:Set ℂ}(hK:IsCompact K)(hN:K.Nonempty)
    (hU:IsOpen U)(hKU:K⊆U):(U\K).Nonempty:=by
  by_contra h
  have he:K=U:=subset_antisymm hKU (fun z hz=>by
    by_contra hn
    exact h ⟨z,hz,hn⟩)
  have hKO:IsOpen K:=he.symm▸hU
  have he':K=univ:=IsClopen.eq_univ ⟨hK.isClosed,hKO⟩ hN
  exact (NormedSpace.unbounded_univ ℝ ℂ) (he'▸hK.isBounded)

theorem actual_disjoint_compact_end_unique {K A B:Set ℂ}{f:ℂ→ℂ}
    (hK:IsCompact K)(hN:K.Nonempty)(hA:IsCompact A)(hB:IsCompact B)
    (hDis:Disjoint A B)(hFA:EndTo K A f)(hFB:EndTo K B f):False:=by
  obtain ⟨U,V,hU,hV,hAU,hBV,hUV⟩:=normal_separation hA.isClosed hB.isClosed hDis
  obtain ⟨P,hP,hKP,hFP⟩:=hFA U hU hAU
  obtain ⟨Q,hQ,hKQ,hFQ⟩:=hFB V hV hBV
  obtain ⟨z,hz⟩:=actual_compact_local_exterior_nonempty hK hN (hP.inter hQ) (subset_inter hKP hKQ)
  exact disjoint_left.1 hUV (hFP ⟨hz.1.1,hz.2⟩) (hFQ ⟨hz.1.2,hz.2⟩)

end GeneralMultibrot.ActualPrimitiveCompactEndUniqueness

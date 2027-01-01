/- Rank at most one from true local own-class fixedness on a multiplier
leaf. No preservation of multiplier by the output is needed for the
upper rank estimate; no assertion of nonzero rank is made. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveNestedMultiplierRank
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open GeneralMultibrot.ActualPrimitiveNestedMultiplierRank
namespace GeneralMultibrot.ActualPrimitiveMultiplierLeafRankAtMostOne
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem actual_multiplier_leaf_rank_at_most_one
    {E F:Type*}[NormedAddCommGroup E][NormedSpace ℂ E][CompleteSpace E]
      [NormedAddCommGroup F][NormedSpace ℂ F]
    {p:E}{m:E→ℂ}{B:E→F}
    (hm:AnalyticAt ℂ m p)(hB:AnalyticAt ℂ B p)
    (hLeaf:∀ᶠ q in 𝓝 p,m q=m p→B q=0)
    {v:E}(hv:fderiv ℂ m p v≠0):
    ∃α:E→L[ℂ]ℂ,∃w:F,fderiv ℂ B p=α.smulRight w:=by
  let α:=fderiv ℂ m p
  let D:=fderiv ℂ B p
  have hKer:∀a:E,α a=0→D a=0:=fun a ha=>
    actual_nested_multiplier_level_kernel hm hB hLeaf hv ha
  have hα:α v≠0:=hv
  let w: F:=((α v)⁻¹:ℂ) •D v
  refine ⟨α,w,?_⟩
  ext a
  let b:E:=a-((α a)/(α v))•v
  have hb:α b=0:=by
    dsimp[b]
    rw[map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hα,sub_self]
  have hD:=hKer b hb
  have he:D a=((α a)/(α v))•D v:=by
    dsimp[b] at hD
    rw[map_sub,map_smul] at hD
    exact sub_eq_zero.1 hD
  change D a=α a •w
  rw[he,show w=(α v)⁻¹•D v from rfl,smul_smul,div_eq_mul_inv]

end GeneralMultibrot.ActualPrimitiveMultiplierLeafRankAtMostOne

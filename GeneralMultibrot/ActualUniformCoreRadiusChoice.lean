/- Numerical choices once per fixed degree, bounded combinatorics
and width threshold. No dependence upon actual period or parameter. -/
module
public import GeneralMultibrot.ActualRoundCoreContraction
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_uniform_core_radius_choice {Rparent Rchild r₀ Rtarget ε M:ℝ}
    (hp:1<Rparent)(hc:1<Rchild)(hr:1<r₀)(he:0<ε):
    ∃R₀ ρ ρ':ℝ,∃m:ℕ,0<m∧1<R₀∧R₀<Rparent∧1<ρ'∧ρ'<ρ∧ρ<R₀∧ρ<Rchild∧
      ρ<1+ε∧Rtarget≤R₀^m∧M≤R₀^m∧ρ^m<Rchild∧ρ^m<r₀:=by
  obtain ⟨R₀,hR₀,hR₀p⟩:=exists_between hp
  have hLarge:= (tendsto_pow_atTop_atTop_of_one_lt hR₀).eventually_ge_atTop (max Rtarget M)
  have hN:∀ᶠ m:ℕ in atTop,1≤m:=eventually_ge_atTop 1
  obtain ⟨m,hmL,hmN⟩:=(hLarge.and hN).exists
  have hPow:∀ᶠ x:ℝ in 𝓝 (1:ℝ),x^m<min Rchild r₀:=
    ((continuous_id.pow m).continuousAt).eventually (gt_mem_nhds (by simpa using lt_min hc hr))
  have hNear:∀ᶠ x:ℝ in 𝓝 (1:ℝ),x<min (min R₀ Rchild) (1+ε):=
    gt_mem_nhds (lt_min (lt_min hR₀ hc) (by linarith))
  have hGt:∀ᶠ x:ℝ in 𝓝[>] (1:ℝ),1<x:=self_mem_nhdsWithin
  have HH:∀ᶠ x:ℝ in 𝓝[>] (1:ℝ),x^m<min Rchild r₀∧x<min (min R₀ Rchild) (1+ε)∧1<x:=
    (hPow.filter_mono nhdsWithin_le_nhds).and ((hNear.filter_mono nhdsWithin_le_nhds).and hGt)
  obtain ⟨ρ,hρm,hρB,hρ⟩:=HH.exists
  obtain ⟨ρ',hρ',hρ'ρ⟩:=exists_between hρ
  have hb:=lt_min_iff.1 hρB
  have hb':=lt_min_iff.1 hb.1
  have hP:=lt_min_iff.1 hρm
  exact ⟨R₀,ρ,ρ',m,by omega,hR₀,hR₀p,hρ',hρ'ρ,hb'.1,hb'.2,hb.2,
    (le_max_left _ _).trans hmL,(le_max_right _ _).trans hmL,hP.1,hP.2⟩

theorem actual_uniform_chart_radii {d:ℕ}{σ:ℝ}(hσ:σ<1):
    ∃t₀ t T:ℝ,0<t₀∧t₀<t∧t<T∧T<1∧σ<t₀^d:=by
  have hPow:∀ᶠ x:ℝ in 𝓝 (1:ℝ),σ<x^d:=
    ((continuous_id.pow d).continuousAt).eventually (lt_mem_nhds (by simpa using hσ))
  have hPos:∀ᶠ x:ℝ in 𝓝 (1:ℝ),0<x:=lt_mem_nhds zero_lt_one
  have hLt:∀ᶠ x:ℝ in 𝓝[<] (1:ℝ),x<1:=self_mem_nhdsWithin
  obtain ⟨t₀,hP,hP0,hP1⟩:=((hPow.filter_mono nhdsWithin_le_nhds).and
    ((hPos.filter_mono nhdsWithin_le_nhds).and hLt)).exists
  obtain ⟨t,ht,ht1⟩:=exists_between hP1
  obtain ⟨T,hT,hT1⟩:=exists_between ht1
  exact ⟨t₀,t,T,hP0,ht,hT,hT1,hP⟩

end GeneralMultibrot.ActualCircleEnergySeparation

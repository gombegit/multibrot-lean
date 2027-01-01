/- Any two independently chosen actual normalized physical attracting
fixed-point branches have the same multiplier germ in the original
parameter. This includes the degenerate center case, and does not
require transverse scalar derivatives at that center. -/
module
public import GeneralMultibrot.ActualPrimitiveHyperbolicScalarGraphExact
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.ActualPrimitiveHyperbolicGraphMultiplier
open GeneralMultibrot.ActualPrimitiveHyperbolicScalarGraphExact
namespace GeneralMultibrot.ActualPrimitivePhysicalMultiplierBranchOverlap
set_option maxHeartbeats 2800000

theorem actual_normalized_physical_fixed_multiplier {d p:ℕ}{a:ℂ}{A:ℂ→ℂ}
    {V:Set ℂ}(hV:IsOpen V)(q:ℂ→Tan d V)(ξ μ:Tan d V→ℂ)
    (hRet:∀ᶠ c in 𝓝 a,EqOn (fn (q c)) (normalizedReturn d p A c) (closure V))
    (hScale:∀ᶠ c in 𝓝 a,A c≠0)
    (hFix:∀ᶠ c in 𝓝 a,ξ (q c)∈V∧fn (q c) (ξ (q c))=ξ (q c)∧
      μ (q c)=deriv (fn (q c)) (ξ (q c))):
    ∀ᶠ c in 𝓝 a,
      (criticalIter d c)^[p] (ξ (q c)/A c)=ξ (q c)/A c∧
      μ (q c)=cycleMultiplier d c (ξ (q c)/A c) p:=by
  filter_upwards[hRet,hScale,hFix] with c hR hA hF
  obtain ⟨hξV,hξ,hμ⟩:=hF
  have hx:(criticalIter d c)^[p] (ξ (q c)/A c)=ξ (q c)/A c:=by
    have he:=hR (subset_closure hξV)
    change fn (q c) (ξ (q c))=A c*((criticalIter d c)^[p]) (ξ (q c)/A c) at he
    rw[hξ] at he
    apply mul_left_cancel₀ hA
    rw[←he]
    field_simp
  have hμ':μ (q c)=cycleMultiplier d c (ξ (q c)/A c) p:=by
    rw[hμ,←deriv_iterate_eq_cycleMultiplier]
    have he:fn (q c)=ᶠ[𝓝 (ξ (q c))]normalizedReturn d p A c:=
      by
        filter_upwards [hV.mem_nhds hξV] with w hw
        exact hR (subset_closure hw)
    rw[he.deriv_eq,actual_normalized_return_deriv_eq hA]
  exact ⟨hx,hμ'⟩

/-- Both scalar parameter germs are literally the same original
attracting multiplier; even unrelated scales or chart domains are
harmless, and no local submersion at the center is assumed. -/
theorem actual_two_physical_attracting_multiplier_branches_eq {d p:ℕ}(hd:2≤d)(hp:0<p)
    {a:ℂ}{A₁ A₂:ℂ→ℂ}{V₁ V₂:Set ℂ}
    (hV₁:IsOpen V₁)(hV₂:IsOpen V₂)
    (q₁:ℂ→Tan d V₁)(ξ₁ μ₁:Tan d V₁→ℂ)
    (q₂:ℂ→Tan d V₂)(ξ₂ μ₂:Tan d V₂→ℂ)
    (hRet₁:∀ᶠ c in 𝓝 a,EqOn (fn (q₁ c)) (normalizedReturn d p A₁ c) (closure V₁))
    (hRet₂:∀ᶠ c in 𝓝 a,EqOn (fn (q₂ c)) (normalizedReturn d p A₂ c) (closure V₂))
    (hScale₁:∀ᶠ c in 𝓝 a,A₁ c≠0)(hScale₂:∀ᶠ c in 𝓝 a,A₂ c≠0)
    (hFix₁:∀ᶠ c in 𝓝 a,ξ₁ (q₁ c)∈V₁∧fn (q₁ c) (ξ₁ (q₁ c))=ξ₁ (q₁ c)∧
      μ₁ (q₁ c)=deriv (fn (q₁ c)) (ξ₁ (q₁ c)))
    (hFix₂:∀ᶠ c in 𝓝 a,ξ₂ (q₂ c)∈V₂∧fn (q₂ c) (ξ₂ (q₂ c))=ξ₂ (q₂ c)∧
      μ₂ (q₂ c)=deriv (fn (q₂ c)) (ξ₂ (q₂ c)))
    (hAtt₁:∀ᶠ c in 𝓝 a,‖μ₁ (q₁ c)‖<1)(hAtt₂:∀ᶠ c in 𝓝 a,‖μ₂ (q₂ c)‖<1):
    (fun c=>μ₁ (q₁ c))=ᶠ[𝓝 a](fun c=>μ₂ (q₂ c)):=by
  have hP₁:=actual_normalized_physical_fixed_multiplier hV₁ q₁ ξ₁ μ₁ hRet₁ hScale₁ hFix₁
  have hP₂:=actual_normalized_physical_fixed_multiplier hV₂ q₂ ξ₂ μ₂ hRet₂ hScale₂ hFix₂
  filter_upwards[hP₁,hP₂,hAtt₁,hAtt₂] with c h1 h2 hA hB
  rw[h1.2,h2.2]
  exact actual_attracting_return_multiplier_unique hd
    ⟨hp,h1.1⟩ ⟨hp,h2.1⟩ (h1.2 ▸ hA) (h2.2 ▸ hB)

end GeneralMultibrot.ActualPrimitivePhysicalMultiplierBranchOverlap

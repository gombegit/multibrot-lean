/- Three actual compatible adjacent projector restrictions imply
a transverse scalar defining equation on the MIDDLE input slice.
No density of analytic restriction, no rank away from base, and
no assumption of full residual vanishing on a scalar graph.
Independent mathematical inputs: actual outer nontrivial residual,
and rank≤1 of the innermost residual derivative (e.g. by true
noncenter approximation on this same fixed slice). SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveNestedResidualNonzero
public import GeneralMultibrot.ActualPrimitiveNontrivialResidualAnalyticLine
public import GeneralMultibrot.ActualPrimitiveNestedScalarGraphExact
public import GeneralMultibrot.ActualPrimitiveAnalyticGraph
import GeneralMultibrot.ActualPrimitiveThreeNestedLiteralScalar
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.ActualPrimitiveNestedResidualNonzero
open GeneralMultibrot.ActualPrimitiveNontrivialResidualAnalyticLine
open GeneralMultibrot.ActualPrimitiveNestedScalarGraphExact
open GeneralMultibrot.ActualPrimitiveAnalyticGraph
namespace GeneralMultibrot.ActualPrimitiveThreeNestedScalarEquivalence
set_option autoImplicit false
set_option maxHeartbeats 6000000
variable {E₀ E₁ E₂ E₃:Type*}
  [NormedAddCommGroup E₀][NormedSpace ℂ E₀]
  [NormedAddCommGroup E₁][NormedSpace ℂ E₁][CompleteSpace E₁]
  [NormedAddCommGroup E₂][NormedSpace ℂ E₂]
  [NormedAddCommGroup E₃][NormedSpace ℂ E₃]

theorem actual_three_nested_scalar_equivalence
    (ρ₀:E₀→L[ℂ]E₁)(ρ₁:E₁→L[ℂ]E₂)(ρ₂:E₂→L[ℂ]E₃)
    (hρ₁:Injective ρ₁)(hρ₂:Injective ρ₂)
    {p₀:E₀}
    (P₀:E₀→E₁)(P₁:E₁→E₂)(P₂:E₂→E₃)
    (hP₀:AnalyticAt ℂ P₀ p₀)
    (hP₁:AnalyticAt ℂ P₁ (ρ₀ p₀))
    (hP₂:AnalyticAt ℂ P₂ (ρ₁ (ρ₀ p₀)))
    (hBase₀:P₀ p₀=ρ₀ p₀)
    (hBase₁:P₁ (ρ₀ p₀)=ρ₁ (ρ₀ p₀))
    (hBase₂:P₂ (ρ₁ (ρ₀ p₀))=ρ₂ (ρ₁ (ρ₀ p₀)))
    (hComp₀:∀ᶠ q in 𝓝 p₀,P₁ (ρ₀ q)=ρ₁ (P₀ q))
    (hRet₀:∀ᶠ q in 𝓝 p₀,P₁ (P₀ q)=ρ₁ (P₀ q))
    (hComp₁:∀ᶠ q in 𝓝 (ρ₀ p₀),P₂ (ρ₁ q)=ρ₂ (P₁ q))
    (hRet₁:∀ᶠ q in 𝓝 (ρ₀ p₀),P₂ (P₁ q)=ρ₂ (P₁ q))
    (hNon:¬∀ᶠ q in 𝓝 p₀,ρ₀ q-P₀ q=0)
    (hRank:∃α:E₂→L[ℂ]ℂ,∃w:E₃,
      fderiv ℂ (fun q=>ρ₂ q-P₂ q) (ρ₁ (ρ₀ p₀))=α.smulRight w):
    ∃Ψ:E₁→ℂ,AnalyticAt ℂ Ψ (ρ₀ p₀)∧Ψ (ρ₀ p₀)=0∧
      fderiv ℂ Ψ (ρ₀ p₀)≠0∧
      ∀ᶠ q in 𝓝 (ρ₀ p₀),Ψ q=0↔P₁ q=ρ₁ q:=by
  obtain ⟨α, w, _, h⟩ :=
    GeneralMultibrot.ActualPrimitiveThreeNestedLiteralScalar.actual_three_nested_scalar_literal_equivalence
      ρ₀ ρ₁ ρ₂ hρ₁ hρ₂ P₀ P₁ P₂ hP₀ hP₁ hP₂ hBase₀ hBase₁ hBase₂
      hComp₀ hRet₀ hComp₁ hRet₁ hNon hRank
  exact ⟨fun q => α (ρ₁ q - P₁ q), h⟩

end GeneralMultibrot.ActualPrimitiveThreeNestedScalarEquivalence

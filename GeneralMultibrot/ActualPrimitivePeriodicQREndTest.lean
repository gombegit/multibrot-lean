/- Exact local-degree end test in real physical coordinates for the
corrected return. The only distortion is normalized area; the
geometric path and its true derivative are untouched. The full
period includes the seam exactly, and the original gap support
costs e times its one-turn energy. -/
module
public import GeneralMultibrot.ActualPrimitivePeriodicQREndEnergy
public import GeneralMultibrot.ActualPrimitiveQRUnitLength
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric MeasureTheory
open scoped ENNReal Classical
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualPrimitivePseudoQR GeneralMultibrot.ActualPrimitivePeriodicQRMetric
open GeneralMultibrot.PrimitiveActualEndMetric GeneralMultibrot.ActualPrimitiveTrimmedGapMetric
open GeneralMultibrot.ActualPrimitivePeriodicQRBandArea
open GeneralMultibrot.ActualPrimitivePeriodicQREndEnergy GeneralMultibrot.ActualPrimitiveQRUnitLength
namespace GeneralMultibrot.ActualPrimitivePeriodicQREndTest
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option Elab.async false

theorem actual_periodic_QR_end_length_area {a Λ:ℝ}(ha:0<a)(hΛ:0<Λ)
    {e:ℕ}(he:0<e){G:ℂ→ℂ}(hGc:ContDiffOn ℝ 1 G (S 1))
    (hGrad:∀z∈S 1,∃E:ℂ≃L[ℝ]ℂ,HasFDerivAt G (E:ℂ→L[ℝ]ℂ) z∧QR Λ (E:ℂ→L[ℝ]ℂ))
    (hDeck:∀z∈S 1,∀n:ℤ,G (z+(n:ℂ)*(((e:ℝ)*a):ℂ))=G z)
    {C:Set ℝ}(hPer:∀x:ℝ,∀n:ℤ,infDist (x+a*(n:ℝ)) C≤1↔infDist x C≤1)
    {L ε:ℝ}(hL:0≤L)(hε:0≤ε)(hε8:ε≤1/8)(hSmall:8*ε*(L+1)≤1)
    (hEnergy:(∫⁻w,(density a {x|infDist x C≤1} w)^2)≤ENNReal.ofReal L):
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧
      (∫⁻w,ρ w^2 ∂((ENNReal.ofReal Λ)⁻¹ • (volume:Measure ℂ)))≤ENNReal.ofReal ((e:ℝ)*(L+1))∧
      ∀{s t:ℝ}{x y x' y':ℝ→ℝ}{γ v:ℝ→ℂ},s<t→
      (∀u∈Icc s t,HasDerivAt x (x' u) u)→(∀u∈Icc s t,HasDerivAt y (y' u) u)→
      ContinuousOn x' (Icc s t)→ContinuousOn y' (Icc s t)→
      (∀u∈Icc s t,y u∈Ioo 0 1)→y s≤ε→1-ε≤y t→infDist (x t) C≤ε→
      (∀u∈Icc s t,γ u=G (((-(x u):ℝ):ℂ)+(y u:ℂ)*I))→
      (∀u∈Icc s t,HasDerivAt γ (v u) u)→1≤∫⁻u in Ioc s t,ρ (γ u)*‖v u‖ₑ:=by
  obtain ⟨ρ,hρ,hA,hP⟩:=actual_periodic_QR_end_energy ha hΛ he hGc hGrad hDeck hPer hL hε hε8 hSmall hEnergy
  exact ⟨ρ,hρ,hA,actual_QR_unit_length hΛ hGrad hε hε8 hP⟩
end GeneralMultibrot.ActualPrimitivePeriodicQREndTest

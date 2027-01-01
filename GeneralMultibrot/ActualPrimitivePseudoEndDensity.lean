/- The corrected original inverse compact source end has one actual
degree-normalized measurable metric controlling all literal low/far
target lifts. This is the direct replacement for the polynomial
holomorphic end-density theorem. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoEndMetricChart
public import GeneralMultibrot.ActualPrimitivePeriodicQREndTest
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory Metric
open scoped ENNReal
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.PrimitiveActualEndMetric
open GeneralMultibrot.ActualPrimitivePseudoOriginalEndModels
open GeneralMultibrot.ActualPrimitivePseudoEndMetricChart GeneralMultibrot.ActualPrimitivePeriodicQREndTest
namespace GeneralMultibrot.ActualPrimitivePseudoEndDensity
set_option autoImplicit false
set_option maxHeartbeats 3200000

theorem actual_pseudo_end_density {X K:Set ℂ}{Q F:ℂ→ℂ}{k Λ:ℝ}{e:ℕ}
    (E:PseudoEndModel X K Q F k Λ e)(hk:0<k)(hΛ:0<Λ)
    {C:Set ℝ}(hPer:∀x:ℝ,∀n:ℤ,infDist (x+(1/k)*(n:ℝ)) C≤1↔infDist x C≤1)
    {L ε:ℝ}(hL:0≤L)(hε:0≤ε)(hε8:ε≤1/8)(hSmall:8*ε*(L+1)≤1)
    (hEnergy:(∫⁻w,(density (1/k) {x|infDist x C≤1} w)^2)≤ENNReal.ofReal L):
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧
      (∫⁻w,ρ w^2 ∂((ENNReal.ofReal Λ)⁻¹ • (volume:Measure ℂ)))≤ENNReal.ofReal ((e:ℝ)*(L+1))∧
      ∀{s t:ℝ}{ζ ζ' γ v:ℝ→ℂ},s<t→
        (∀u∈Icc s t,HasDerivAt ζ (ζ' u) u)→ContinuousOn ζ' (Icc s t)→
        (∀u∈Icc s t,ζ u∈S k)→(ζ s).im≤ε*k→(1-ε)*k≤(ζ t).im→infDist (-(ζ t).re/k) C≤ε→
        (∀u∈Icc s t,γ u=E.P (E.R (ζ u)))→(∀u∈Icc s t,HasDerivAt γ (v u) u)→
        1≤∫⁻u in Ioc s t,ρ (γ u)*‖v u‖ₑ:=by
  obtain ⟨hGc,hGrad,hDeck⟩:=actual_pseudo_end_metric_chart E hk
  obtain ⟨ρ,hρ,hρA,hρL⟩:=actual_periodic_QR_end_length_area (one_div_pos.2 hk) hΛ
    E.pos hGc hGrad (fun z hz n=>by simpa only[Complex.ofReal_div,Complex.ofReal_one] using hDeck z hz n) hPer hL hε hε8 hSmall hEnergy
  refine ⟨ρ,hρ,hρA,?_⟩
  intro s t ζ ζ' γ v hst hζ hζc hZm hLo hHi hFar hPhys hV
  let x:ℝ→ℝ:=fun u=>-(ζ u).re/k
  let y:ℝ→ℝ:=fun u=>(ζ u).im/k
  let x':ℝ→ℝ:=fun u=>-(ζ' u).re/k
  let y':ℝ→ℝ:=fun u=>(ζ' u).im/k
  have hx(u:ℝ)(hu:u∈Icc s t):HasDerivAt x (x' u) u:=
    (reCLM.hasFDerivAt.comp_hasDerivAt u (hζ u hu)).neg.div_const k
  have hy(u:ℝ)(hu:u∈Icc s t):HasDerivAt y (y' u) u:=
    (imCLM.hasFDerivAt.comp_hasDerivAt u (hζ u hu)).div_const k
  have hxc:ContinuousOn x' (Icc s t):=(continuous_re.comp_continuousOn hζc).neg.div_const k
  have hyc:ContinuousOn y' (Icc s t):=(continuous_im.comp_continuousOn hζc).div_const k
  have hStrip(u:ℝ)(hu:u∈Icc s t):y u∈Ioo 0 1:=⟨div_pos (hZm u hu).1 hk,(div_lt_one hk).2 (hZm u hu).2⟩
  have h0:y s≤ε:=(div_le_iff₀ hk).2 hLo
  have h1:1-ε≤y t:=(le_div_iff₀ hk).2 hHi
  have hMap(u:ℝ)(hu:u∈Icc s t):γ u=physicalEndMap E (((-(x u):ℝ):ℂ)+(y u:ℂ)*I):=by
    rw[hPhys u hu]
    unfold physicalEndMap
    congr 2
    have he:(k:ℂ)≠0:=by exact_mod_cast hk.ne'
    apply Complex.ext
    · simp[x,y,Complex.mul_re]
      field_simp
    · simp[x,y,Complex.mul_im]
      field_simp
  exact hρL hst hx hy hxc hyc hStrip h0 h1 hFar hMap hV
end GeneralMultibrot.ActualPrimitivePseudoEndDensity

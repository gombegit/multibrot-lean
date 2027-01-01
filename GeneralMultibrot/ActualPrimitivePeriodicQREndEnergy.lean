/- Exact local-degree end test in real physical coordinates for the
corrected return. The only distortion is normalized area; the
geometric path and its true derivative are untouched. The full
period includes the seam exactly, and the original gap support
costs e times its one-turn energy. -/
module
public import GeneralMultibrot.ActualPrimitivePeriodicQRBandArea
public import GeneralMultibrot.ActualPrimitiveTrimmedGapMetric
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric MeasureTheory
open scoped ENNReal Classical
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualPrimitivePseudoQR GeneralMultibrot.ActualPrimitivePeriodicQRMetric
open GeneralMultibrot.PrimitiveActualEndMetric GeneralMultibrot.ActualPrimitiveTrimmedGapMetric
open GeneralMultibrot.ActualPrimitivePeriodicQRBandArea
open GeneralMultibrot.ActualPrimitivePseudoQRMetricPush
namespace GeneralMultibrot.ActualPrimitivePeriodicQREndEnergy
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option Elab.async false

def reflectedDensity (C:Set ℝ)(ε:ℝ):ℂ→ℝ≥0∞:=
    (Complex.re ⁻¹' ((fun x:ℝ=>-x)⁻¹'{x|infDist x C≤1})).indicator (fun _=>ENNReal.ofReal ((1-2*ε)⁻¹))

theorem actual_reflected_density_periodic {a:ℝ}{C:Set ℝ}{ε:ℝ}
    (hPer:∀x:ℝ,∀n:ℤ,infDist (x+a*(n:ℝ)) C≤1↔infDist x C≤1)(e:ℕ):
    ∀z:ℂ,∀n:ℤ,reflectedDensity C ε (z+(n:ℂ)*(((e:ℝ)*a):ℂ))=reflectedDensity C ε z:=by
  intro z n
  let D:Set ℂ:=Complex.re ⁻¹' ((fun x:ℝ=>-x)⁻¹'{x|infDist x C≤1})
  let l:ℝ:=(1-2*ε)⁻¹
  have hEq:-(z+(n:ℂ)*(((e:ℝ)*a):ℂ)).re=-z.re+a*((-n*(e:ℤ):ℤ):ℝ):=by
    simp[Complex.mul_re];push_cast;ring
  have hP: (z+(n:ℂ)*(((e:ℝ)*a):ℂ))∈D↔z∈D:=by
    change infDist (-(z+(n:ℂ)*(((e:ℝ)*a):ℂ)).re) C≤1↔infDist (-z.re) C≤1
    rw[hEq,hPer]
  change D.indicator (fun _=>ENNReal.ofReal l) _=D.indicator (fun _=>ENNReal.ofReal l) z
  by_cases hz:z∈D
  · rw[indicator_of_mem (hP.2 hz),indicator_of_mem hz]
  · rw[indicator_of_notMem (fun h=>hz (hP.1 h)),indicator_of_notMem hz]

theorem actual_scaled_omitted_band_energy {a:ℝ}(ha:0<a){e:ℕ}
    {C:Set ℝ}(hPer:∀x:ℝ,∀n:ℤ,infDist (x+a*(n:ℝ)) C≤1↔infDist x C≤1)
    {L ε:ℝ}(hL:0≤L)(hε:0≤ε)(hε8:ε≤1/8)(hSmall:8*ε*(L+1)≤1)
    (hEnergy:(∫⁻w,(density a {x|infDist x C≤1} w)^2)≤ENNReal.ofReal L):
    (∫⁻z in fundamental 1 ((e:ℝ)*a),(reflectedDensity C ε z)^2)≤ENNReal.ofReal ((e:ℝ)*(L+1)):=by
  let H:Set ℝ:={x|infDist x C≤1}
  have hH:MeasurableSet H:=(continuous_infDist_pt C).measurable measurableSet_Iic
  let l:ℝ:=(1-2*ε)⁻¹
  have hl:0≤l:=inv_nonneg.2 (by linarith)
  have hArea:(∫⁻z in fundamental 1 ((e:ℝ)*a),(reflectedDensity C ε z)^2)=ENNReal.ofReal (l^2)*(e:ℝ≥0∞)*volume (Ico 0 a∩H):=
    actual_normalized_fundamental_density ha hl hH hPer e
  have hV:volume (Ico (0:ℝ) a∩H)≤ENNReal.ofReal L:=by
    rw[←density_energy ha hH]
    exact hEnergy
  calc
    _=ENNReal.ofReal (l^2)*(e:ℝ≥0∞)*volume (Ico 0 a∩H):=hArea
    _≤ENNReal.ofReal (l^2)*(e:ℝ≥0∞)*ENNReal.ofReal L:=mul_le_mul_right hV _
    _=ENNReal.ofReal (l^2*L*(e:ℝ)):=by
      rw[show ENNReal.ofReal (l^2)*(e:ℝ≥0∞)*ENNReal.ofReal L=ENNReal.ofReal (l^2)*ENNReal.ofReal L*(e:ℝ≥0∞) by ac_rfl,
        ←ENNReal.ofReal_mul (sq_nonneg l),←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (mul_nonneg (sq_nonneg l) hL)]
    _≤_:=ENNReal.ofReal_le_ofReal (by
      have ht:=mul_le_mul_of_nonneg_right (tiny_trim_energy_budget hL hε hε8 hSmall) (show 0≤(e:ℝ) by positivity)
      simpa only [l,mul_comm (L+1)] using ht)

theorem actual_periodic_QR_end_energy {a Λ:ℝ}(ha:0<a)(hΛ:0<Λ)
    {e:ℕ}(he:0<e){G:ℂ→ℂ}(hGc:ContDiffOn ℝ 1 G (S 1))
    (hGrad:∀z∈S 1,∃E:ℂ≃L[ℝ]ℂ,HasFDerivAt G (E:ℂ→L[ℝ]ℂ) z∧QR Λ (E:ℂ→L[ℝ]ℂ))
    (hDeck:∀z∈S 1,∀n:ℤ,G (z+(n:ℂ)*(((e:ℝ)*a):ℂ))=G z)
    {C:Set ℝ}(hPer:∀x:ℝ,∀n:ℤ,infDist (x+a*(n:ℝ)) C≤1↔infDist x C≤1)
    {L ε:ℝ}(hL:0≤L)(hε:0≤ε)(hε8:ε≤1/8)(hSmall:8*ε*(L+1)≤1)
    (hEnergy:(∫⁻w,(density a {x|infDist x C≤1} w)^2)≤ENNReal.ofReal L):
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧
      (∫⁻w,ρ w^2 ∂((ENNReal.ofReal Λ)⁻¹ • (volume:Measure ℂ)))≤ENNReal.ofReal ((e:ℝ)*(L+1))∧
      ∀z∈S 1, (Complex.re ⁻¹' ((fun x:ℝ=>-x)⁻¹'{x|infDist x C≤1})).indicator (fun _=>ENNReal.ofReal ((1-2*ε)⁻¹)) z≤ρ (G z)*realScale Λ G z :=by
  let r:=reflectedDensity C ε
  have hH:MeasurableSet {x:ℝ|infDist x C≤1}:=(continuous_infDist_pt C).measurable measurableSet_Iic
  have hr:Measurable r:=measurable_const.indicator ((hH.preimage continuous_id.neg.measurable).preimage continuous_re.measurable)
  have hm:0<(e:ℝ)*a:=mul_pos (by exact_mod_cast he) ha
  obtain ⟨ρ,hρ,hArea,hPoint⟩:=actual_periodic_real_QR_metric (k:=1) (m:=(e:ℝ)*a) (Λ:=Λ) (G:=G)
    (by norm_num) hm hΛ hGc hGrad (fun z hz n=>by rw[Complex.ofReal_mul];exact hDeck z hz n) r hr
    (fun z _ n=>by rw[Complex.ofReal_mul];exact actual_reflected_density_periodic (ε:=ε) hPer e z n)
  have hBound:(∫⁻z in fundamental 1 ((e:ℝ)*a),r z^2)≤ENNReal.ofReal ((e:ℝ)*(L+1)):=
    actual_scaled_omitted_band_energy (e:=e) ha hPer hL hε hε8 hSmall hEnergy
  exact ⟨ρ,hρ,hArea.le.trans hBound,hPoint⟩
end GeneralMultibrot.ActualPrimitivePeriodicQREndEnergy

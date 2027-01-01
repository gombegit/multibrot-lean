/- Actual selected class metric for the corrected map. All true real
QR inverse sheets are tested with common normalized physical area;
the exact selected width allowance remains wid+1. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoAlignedMetric
public import GeneralMultibrot.PrimitiveProperHomotopyTails
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitivePseudoAlignedMetric GeneralMultibrot.ActualPrimitivePseudoQR
namespace GeneralMultibrot.ActualPrimitivePseudoSelectedClassMetric
set_option maxHeartbeats 3000000
set_option autoImplicit false
variable {ι:Type}{Y X:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(b:Arc P h)(R:Rec b)
variable (G:ℂ→ℂ)(hG:ContDiffOn ℝ 1 G (S (h b.e)))
variable {Λ:ℝ}(hΛ:0<Λ)(hGn:∀z∈S (h b.e),∃E:ℂ≃L[ℝ]ℂ,HasFDerivAt G (E:ℂ→L[ℝ]ℂ) z∧QR Λ (E:ℂ→L[ℝ]ℂ))
variable (r₀ r₁ δ₀ δ₁:ℝ)(h₀:r₀<δ₀*h b.e)(h₁:r₁<δ₁*h b.f)
    (hδ:δ₀+δ₁<1)(hCost:2*(δ₀+δ₁)*(b.wid+1)≤1)
variable (g:J→X)
variable (hLift:∀g':J→X,PHom g g'→∃w:C(J,ℂ),(∀t,w t∈S (h b.e))∧
        (∀t,G (w t)=(g' t:ℂ))∧(∀ε>0,∃s>0,∀t:J,(t:ℝ)<s→(w t).im<r₀+ε)∧
        ∀ε>0,∃s>0,∀t:J,1-s<(t:ℝ)→(b.T (w t)).im<r₁+ε)
include H R hG hΛ hGn h₀ h₁ hδ hCost hLift in
/-- Every smooth actual normalized gap in this one source class has
length at least 1 in one physical plane metric with the exact selected
area bound. Arbitrarily small end-height excess suffices; no false
endpoint continuity of the conformal coordinate is presumed. -/
theorem actual_pseudo_selected_source_class_metric:
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻z,ρ z^2 ∂((ENNReal.ofReal Λ)⁻¹ • (volume:Measure ℂ)))≤ENNReal.ofReal (b.wid+1)∧
      ∀(g':J→X)(hHom:PHom g g')(f v:ℝ→ℂ),(∀t:J,f t=(g' t:ℂ))→
        (∀u∈Ioo (0:ℝ) 1,HasDerivAt f (v u) u)→
        1≤∫⁻u in Ioo (0:ℝ) 1,ρ (f u)*‖v u‖ₑ:=by
  obtain ⟨ρ,hρ,hArea,hLength⟩:=actual_marked_class_test_for_QR_immersion H b R G hG hΛ hGn hδ
  have hArea':(∫⁻z,ρ z^2 ∂((ENNReal.ofReal Λ)⁻¹ • (volume:Measure ℂ)))≤ENNReal.ofReal (b.wid+1):=by
    refine hArea.trans (ENNReal.ofReal_le_ofReal ?_)
    have hW:0≤b.wid:=by rw[R.wid];exact R.q.pos.le
    have h1:0<1-δ₀-δ₁:=by linarith
    rw[div_le_iff₀ (by positivity)]
    have hPos:0≤(δ₀+δ₁)^2*(b.wid+1):=by positivity
    nlinarith
  refine ⟨ρ,hρ,hArea',?_⟩
  intro g' hHom f v hF hD
  obtain ⟨w,hw,hW,hLo,hHi⟩:=hLift g' hHom
  obtain ⟨s,hs,hS⟩:=hLo (δ₀*h b.e-r₀) (sub_pos.2 h₀)
  obtain ⟨t,ht,hT⟩:=hHi (δ₁*h b.f-r₁) (sub_pos.2 h₁)
  let c:ℝ:=min s (1/4)/2
  let d:ℝ:=1-min t (1/4)/2
  have hc:0<c:=by dsimp [c];positivity
  have hds:0<1-d:=by dsimp [d];linarith [lt_min ht (show (0:ℝ)<1/4 by norm_num)]
  have hcs:c<s:=by dsimp [c];linarith [min_le_left s (1/4:ℝ)]
  have hcd:c<d:=by dsimp [c,d];linarith [min_le_right s (1/4:ℝ),min_le_right t (1/4:ℝ)]
  have hdt:1-t<d:=by dsimp [d];linarith [min_le_left t (1/4:ℝ)]
  have hd:d<1:=by linarith
  have hSub:Icc c d⊆J:=fun u hu=>⟨hc.trans_le hu.1,hu.2.trans_lt hd⟩
  let W:ℝ→ℂ:=fun u=>if hu:u∈J then w ⟨u,hu⟩ else 0
  have hWCont:ContinuousOn W (Icc c d):=by
    rw [continuousOn_iff_continuous_domRestrict]
    let j:Icc c d→J:=fun x=>⟨x,hSub x.property⟩
    have hj:Continuous j:=continuous_subtype_val.subtype_mk _
    exact (w.continuous.comp hj).congr (fun u=>by change w (j u)=W u;dsimp [W];rw [dif_pos (hSub u.property)])
  have hWL(u:ℝ)(hu:u∈Icc c d):W u∈S (h b.e):=by dsimp [W];rw [dif_pos (hSub hu)];exact hw _
  have hProj(u:ℝ)(hu:u∈Icc c d):G (W u)=f u:=by dsimp [W];rw [dif_pos (hSub hu)];exact (hW _).trans (hF ⟨u,hSub hu⟩).symm
  have hcJ:c∈J:=hSub ⟨le_rfl,hcd.le⟩
  have hdJ:d∈J:=hSub ⟨hcd.le,le_rfl⟩
  have hC:(W c).im/h b.e≤δ₀:=by
    dsimp [W];rw [dif_pos hcJ,div_le_iff₀ (H.pos _)]
    have he:=hS ⟨c,hcJ⟩ hcs
    change (w ⟨c,hcJ⟩).im<r₀+(δ₀*h b.e-r₀) at he
    linarith
  have hD':(b.T (W d)).im/h b.f≤δ₁:=by
    dsimp [W];rw [dif_pos hdJ,div_le_iff₀ (H.pos _)]
    have he:=hT ⟨d,hdJ⟩ hdt
    change (b.T (w ⟨d,hdJ⟩)).im<r₁+(δ₁*h b.f-r₁) at he
    linarith
  have hDD:∀u∈Ioo c d,HasDerivAt f (v u) u:=fun u hu=>hD u ⟨hc.trans hu.1,hu.2.trans hd⟩
  have hL:=hLength c d W f v hcd.le hWCont hWL hProj hDD (Or.inl ⟨hC,hD'⟩)
  have hMono:(∫⁻u in Ioo c d,ρ (f u)*ENNReal.ofReal ‖v u‖)≤∫⁻u in Ioo (0:ℝ) 1,ρ (f u)*ENNReal.ofReal ‖v u‖:=
    lintegral_mono_set (Ioo_subset_Ioo hc.le hd.le)
  simpa only [ofReal_norm] using hL.trans hMono

end GeneralMultibrot.ActualPrimitivePseudoSelectedClassMetric

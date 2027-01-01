/-
Private general-degree Multibrot AL5.3(b). Whole physical canonical
rectangle corner families, across every marked light side class, have
uniform width. An actual global projected rectangle may be noninjective;
its local holomorphic immersion and genuine W3 suffice. The right
corner test is the mirror of the already verified left corner metric.
-/
module
public import GeneralMultibrot.CanonicalActualPhysicalSideWidth
public import GeneralMultibrot.ActualWidthSubadditivity

@[expose] public section
open Set Filter Topology Function MeasureTheory Complex
open scoped ENNReal
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.FoliatedRectangleFlow (Bx isOpen_Bx)
open GeneralMultibrot.ParametricWidth (Curve width length)
open GeneralMultibrot.RectangularTrimming
noncomputable section
namespace GeneralMultibrot.CanonicalActualCornerPhysicalWidth
set_option maxHeartbeats 1700000

/-- Actual path touching the right two-unit endpoint window incurs
unit length in the right three-unit test metric. -/
theorem right_end_trim {B:ℝ}{g:ℝ→ℂ}(hg:DifferentiableOn ℝ g PathI)
    (hm:MapsTo g PathI (Ioo 0 B ×ℂ Ioo 0 1))
    (hbot:∀t>0,∃y∈PathI,(g y).im<t)(htop:∀t<1,∃y∈PathI,t<(g y).im)
    (hright:∀t<B-2,∃y∈PathI,t<(g y).re):
    1≤length (smoothCurve g hg.continuousOn) (flatMetric (Icc (B-3) B ×ℂ Ioo 0 1)):=by
  let Z:Set ℂ:=Icc (B-3) B ×ℂ Ioo 0 1
  have hZ:MeasurableSet Z:=by
    change MeasurableSet ((re ⁻¹'Icc (B-3) B)∩(im ⁻¹'Ioo 0 1))
    exact (isClosed_Icc.measurableSet.preimage continuous_re.measurable).inter (measurableSet_Ioo.preimage continuous_im.measurable)
  have hRe:=continuous_re.comp_continuousOn hg.continuousOn
  have hIm:=continuous_im.comp_continuousOn hg.continuousOn
  by_cases hOut:∃y∈PathI,(g y).re<B-3
  · apply unit_of_coordinate hg hZ reCLM (fun z=>abs_re_le_norm z) (a:=B-3)
    intro t ht
    obtain ⟨v,hv,hvt⟩:=hOut
    obtain ⟨y,hy,hyt⟩:=hright t (by linarith [ht.2])
    obtain ⟨w,hw,he⟩:=isPreconnected_Ioo.intermediate_value hv hy hRe ⟨(hvt.trans ht.1).le,hyt.le⟩
    refine ⟨w,⟨hw,⟨?_,(hm hw).2⟩⟩,he⟩
    change (g w).re∈Icc (B-3) B
    change (g w).re=t at he
    rw [he];exact ⟨ht.1.le,by linarith [ht.2]⟩
  · apply unit_of_coordinate hg hZ imCLM (fun z=>abs_im_le_norm z) (a:=0)
    intro t ht
    obtain ⟨y,hy,hyt⟩:=hbot t ht.1
    obtain ⟨v,hv,hvt⟩:=htop t (by simpa using ht.2)
    obtain ⟨w,hw,he⟩:=isPreconnected_Ioo.intermediate_value hy hv hIm ⟨hyt.le,hvt.le⟩
    exact ⟨w,⟨hw,⟨⟨le_of_not_gt (fun h=>hOut ⟨w,hw,h⟩),(hm hw).1.2.le⟩,(hm hw).2⟩⟩,he⟩

/-- The entire corner subfamily for either side of an actual canonical
rectangle has physical width at most three. There is no need to count
its infinitely many endpoint-side intervals accumulating at corners. -/
theorem actual_physical_corner_half_width {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}{H:Sys Y N P h}{a:Arc P h}(M:MarkedFlower H a)
    (right:Bool)(Γ:Set (Curve PathI ℂ))
    (hΓ:∀γ∈Γ,∃(f:ℝ→ℂ)(fd:DifferentiableOn ℝ f PathI)(fm:MapsTo f PathI (S (h a.e))),
      γ=smoothCurve (P a.e∘f) ((H.af a.e).diff.continuousOn.comp fd.continuousOn fm)∧
      ∃u v:ℝ,Tendsto f (𝓝[>] 0) (𝓝 (u:ℂ))∧Tendsto (a.T∘f) (𝓝[<] 1) (𝓝 (v:ℂ))∧
      (if right then M.R.W-1≤M.lower u∨M.R.W-1≤M.upper v else M.lower u≤1∨M.upper v≤1)):
    width volume Γ≤3:=by
  let U:=Bx M.R.W
  let Z:Set ℂ:=if right then Icc (M.R.W-3) M.R.W ×ℂ Ioo 0 1 else Icc 0 3 ×ℂ Ioo 0 1
  have hU:IsOpen U:=isOpen_Bx _
  have :PolishSpace U:=hU.polishSpace
  have hZ:MeasurableSet Z:=by
    dsimp [Z];split <;> (change MeasurableSet ((re ⁻¹'Icc _ _)∩(im ⁻¹'Ioo 0 1));exact (measurableSet_Icc.preimage continuous_re.measurable).inter (measurableSet_Ioo.preimage continuous_im.measurable))
  let Q:=P a.e∘M.R.Φ
  have Qd:DifferentiableOn ℂ Q U:=(H.af _).diff.comp M.R.q.d M.R.q.m
  have Φinj:InjOn M.R.Φ U:=fun z hz w hw he=>by rw [←M.R.q.l _ hz,←M.R.q.l _ hw,he]
  have Qne:∀z∈U,deriv Q z≠0:=by
    intro z hz
    rw [show deriv Q z=deriv (P a.e) (M.R.Φ z)*deriv M.R.Φ z from
      (((H.af _).diff.differentiableAt ((isOpen_S _).mem_nhds (M.R.q.m hz))).hasDerivAt.comp z
        (M.R.q.d.differentiableAt (hU.mem_nhds hz)).hasDerivAt).deriv]
    exact mul_ne_zero ((H.af _).deriv_ne _ (M.R.q.m hz))
      (TauCeti.deriv_ne_zero_of_injOn M.R.q.d hU Φinj hz)
  refine (actual_smooth_overflow_window hU hZ Qd Qne Γ ?_).trans_eq ?_
  · intro γ hγ
    obtain ⟨f,fd,fm,hγf,u,v,hbot,htop,hCorner⟩:=hΓ γ hγ
    let g:=M.R.Ψ∘f
    have gd:DifferentiableOn ℝ g PathI:=(M.R.q.d'.restrictScalars ℝ).comp fd fm
    have gm:MapsTo g PathI U:=M.R.q.m'.comp fm
    have hfg:EqOn (P a.e∘f) (Q∘g) PathI:=fun t ht=>by
      change P a.e (f t)=P a.e (M.R.Φ (M.R.Ψ (f t)))
      rw [M.R.q.r _ (fm ht)]
    have hEv0:∀ᶠt:ℝ in 𝓝[>] (0:ℝ),t∈PathI:=Ioo_mem_nhdsGT one_pos
    have hEv1:∀ᶠt:ℝ in 𝓝[<] (1:ℝ),t∈PathI:=Ioo_mem_nhdsLT one_pos
    have hb:Tendsto g (𝓝[>] 0) (𝓝 (M.lower u:ℂ)):=(M.lowerLim u).comp (tendsto_nhdsWithin_iff.mpr ⟨hbot,hEv0.mono fun t ht=>fm ht⟩)
    have ht:Tendsto (a.T∘f) (𝓝[<] 1) (𝓝[S (h a.f)] (v:ℂ)):=tendsto_nhdsWithin_iff.mpr ⟨htop,hEv1.mono fun t ht=>a.L.m (fm ht)⟩
    have ht':Tendsto g (𝓝[<] 1) (𝓝 ((M.upper v:ℂ)+Complex.I)):=by
      refine ((M.upperLim v).comp ht).congr' ?_
      filter_upwards [hEv1] with t ht
      change M.R.Ψ (a.T' (a.T (f t)))=M.R.Ψ (f t)
      rw [a.L.l _ (fm ht)]
    have hB:∀t>0,∃s∈PathI,(g s).im<t:=(ev_lo (by simpa [Function.comp_def] using continuous_im.continuousAt.tendsto.comp hb)).1
    have hT:∀t<1,∃s∈PathI,t<(g s).im:=(ev_hi (by simpa [Function.comp_def] using continuous_im.continuousAt.tendsto.comp ht')).2
    refine ⟨g,gd,gm,hγf.trans (smoothCurve_eqOn hfg),?_⟩
    cases right with
    | false=>
      simp only [Bool.false_eq_true,if_false] at hCorner
      change 1≤length (smoothCurve g gd.continuousOn) (flatMetric (Icc (0:ℝ) 3 ×ℂ Ioo 0 1))
      apply left_end_trim gd gm hB hT
      intro t ht
      rcases hCorner with h|h
      · exact (ev_lo (by simpa [Function.comp_def] using continuous_re.continuousAt.tendsto.comp hb)).1 _ (by linarith)
      · exact (ev_hi (by simpa [Function.comp_def] using continuous_re.continuousAt.tendsto.comp ht')).1 _ (by linarith)
    | true=>
      simp only [if_true] at hCorner
      change 1≤length (smoothCurve g gd.continuousOn) (flatMetric (Icc (M.R.W-3) M.R.W ×ℂ Ioo 0 1))
      apply right_end_trim gd gm hB hT
      intro t ht
      rcases hCorner with h|h
      · exact (ev_lo (by simpa [Function.comp_def] using continuous_re.continuousAt.tendsto.comp hb)).2 _ (by linarith)
      · exact (ev_hi (by simpa [Function.comp_def] using continuous_re.continuousAt.tendsto.comp ht')).2 _ (by linarith)
  · cases right with
    | false=>
      change volume (Icc (0:ℝ) 3 ×ℂ Ioo 0 1)=3
      rw [strip_vol measurableSet_Icc,Real.volume_Icc]
      norm_num
    | true=>
      change volume (Icc (M.R.W-3) M.R.W ×ℂ Ioo 0 1)=3
      rw [strip_vol measurableSet_Icc,Real.volume_Icc]
      have h:M.R.W-(M.R.W-3)=3:=by ring
      rw [h]
      norm_num

end GeneralMultibrot.CanonicalActualCornerPhysicalWidth

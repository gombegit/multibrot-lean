/-
Private general-degree Multibrot AL5.2. A genuine actual
intrinsic HP side rectangle converts to its own genuine
marked opposite-side rectangle in the source universal strip,
with exactly the same width and the actual far-side mark.
This connects the actual width transfer to finite intrinsic
side-class counts, without passing to projected widths.
-/
module
public import GeneralMultibrot.CanonicalActualIntrinsicWideClassCount
public import GeneralMultibrot.CanonicalActualFarMarkIdentity
public import GeneralMultibrot.CanonicalCrossSurfaceFarMarking
public import GeneralMultibrot.CanonicalPhysicalMarkedMonotonicity

@[expose] public section
open Set Filter Topology Complex Metric Function
open scoped Real
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalActualFarMarkIdentity
noncomputable section
namespace GeneralMultibrot.CanonicalActualIntrinsicHPToSide
set_option maxHeartbeats 1800000

theorem actual_intrinsic_HP_to_opposite_side {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(a:Arc P h){l u c d:ℝ}(hlu:l<u)(hcd:c<d)
    {r:ℝ→ℝ}
    (hr:∀x:ℝ,Tendsto a.T' (𝓝[S (h a.f)] (x:ℂ)) (𝓝[S (h a.e)] ((r x:ℂ)+h a.e*I)))
    {W:ℝ}{F G:ℂ→ℂ}
    (R:MarkedHPRectangle W (lowerMark (h a.e) '' Ioo l u) (farMark (h a.e) r '' Ioo c d) F G):
    ActualSideRectangle a l u c d W (sl (h a.e)∘F):=by
  obtain ⟨r',_,_,_,hr',hInv⟩:=actual_far_boundary_both H a
  have he:r=r':=actual_far_boundary_mark_eq (H.pos a.f) hr hr'
  rw [←he] at hInv
  have fd:DifferentiableOn ℂ (sl (h a.e)∘F) (Bx W):=(sl_diff _).comp R.d R.m
  have fm:MapsTo (sl (h a.e)∘F) (Bx W) (S (h a.e)):=(sl_maps (H.pos _)).comp R.m
  have fi:InjOn (sl (h a.e)∘F) (Bx W):=by
    intro z hz w hw heq
    have hv:=congrArg (se (h a.e)) heq
    change se (h a.e) (sl (h a.e) (F z))=se (h a.e) (sl (h a.e) (F w)) at hv
    rw [se_sl (H.pos _) (R.m hz),se_sl (H.pos _) (R.m hw)] at hv
    rw [←R.l _ hz,←R.l _ hw,hv]
  refine ⟨R.pos,hlu,hcd,fd,fi,fm,?_,?_⟩
  · intro s hs
    obtain ⟨_,⟨x,hx,rfl⟩,hxL⟩:=R.start s hs
    have hpos:0<lowerMark (h a.e) x:=Real.exp_pos _
    have hl: Tendsto (fun y:ℝ=>sl (h a.e) (F (s+y*I))) (𝓝[>] (0:ℝ))
        (𝓝 ((h a.e/π*Real.log (lowerMark (h a.e) x):ℝ):ℂ)):=(sl_pos_limit (h:=h a.e) hpos).comp hxL
    have eq:h a.e/π*Real.log (lowerMark (h a.e) x)=x:=by
      rw [lowerMark,Real.log_exp]
      field_simp [(H.pos a.e).ne',Real.pi_ne_zero]
    rw [eq] at hl
    exact ⟨x,hx,hl⟩
  · intro s hs
    obtain ⟨_,⟨y,hy,rfl⟩,hyL⟩:=R.fin s hs
    let E:=Real.exp (π*r y/h a.e)
    have hE:0<E:=Real.exp_pos _
    have hHP:Tendsto (fun t:ℝ=>F (s+t*I)) (𝓝[<] (1:ℝ)) (𝓝[upperHP] ((-E:ℝ):ℂ)):=by
      refine tendsto_nhdsWithin_iff.mpr ⟨hyL,?_⟩
      filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht using R.m (CanonicalQuadCore.bx_pt hs ht)
    have hTop: Tendsto (fun t:ℝ=>sl (h a.e) (F (s+t*I))) (𝓝[<] (1:ℝ))
        (𝓝 (((h a.e/π*Real.log E:ℝ):ℂ)+h a.e*I)):=(sl_neg_limit (h:=h a.e) (H.pos _) hE).comp hHP
    have eq:h a.e/π*Real.log E=r y:=by
      dsimp [E]
      rw [Real.log_exp]
      field_simp [(H.pos a.e).ne',Real.pi_ne_zero]
    rw [eq] at hTop
    have hTopS:Tendsto (fun t:ℝ=>sl (h a.e) (F (s+t*I))) (𝓝[<] (1:ℝ))
        (𝓝[S (h a.e)] ((r y:ℂ)+h a.e*I)):=by
      refine tendsto_nhdsWithin_iff.mpr ⟨hTop,?_⟩
      filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht using fm (CanonicalQuadCore.bx_pt hs ht)
    exact ⟨y,hy,((hInv y).comp hTopS).mono_right nhdsWithin_le_nhds⟩

end GeneralMultibrot.CanonicalActualIntrinsicHPToSide

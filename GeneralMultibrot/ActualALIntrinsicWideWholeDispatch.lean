/- Exact intrinsic side width ≤ the chosen whole canonical flower
width. Both genuine ideal-side limits are transported by its actual
full rectangle inverse. In contrast to the overlap estimate with
its additive 2, this is an exact width bound; no corner/area loss
is taken in the dispatch to the same chosen wide-sheet atlas.
Source pending fresh revalidation. -/
module
public import GeneralMultibrot.CanonicalActualIntrinsicPruningSet
public import GeneralMultibrot.CanonicalActualIntrinsicHPToSide
public import GeneralMultibrot.CanonicalFullMarkedFlower
public import GeneralMultibrot.HolomorphicRectangleWidth

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualIntrinsicHPToSide GeneralMultibrot.CanonicalQuadIntegral
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2200000

theorem actual_AL_intrinsic_side_width_le_whole
    {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {H:Sys Y N P h}{a:Arc P h}(M:MarkedFlower H a)
    {l u l' u' W:ℝ}{F:ℂ→ℂ}(D:ActualSideRectangle a l u l' u' W F):
    W≤M.R.W:=by
  let G:=M.R.Ψ∘F
  have Gd:DifferentiableOn ℂ G (Bx W):=M.R.q.d'.comp D.diff D.maps
  have Gm:MapsTo G (Bx W) (Bx M.R.W):=M.R.q.m'.comp D.maps
  apply GeneralMultibrot.HolomorphicRectangleWidth.noninjective_holomorphic_width D.pos M.R.q.pos Gd Gm
  · intro s hs
    obtain ⟨x,hx,Hx⟩:=D.bot s hs
    have Hx':Tendsto (fun y:ℝ=>F (s+y*I)) (𝓝[>] 0) (𝓝[S (h a.e)] (x:ℂ)):=
      tendsto_nhdsWithin_iff.mpr ⟨Hx,(show ∀ᶠ y:ℝ in 𝓝[>] (0:ℝ),y∈Ioo 0 1 from Ioo_mem_nhdsGT one_pos).mono
        (fun y hy=>D.maps (CanonicalIdeal.bx_pt hs hy))⟩
    have hB:= (M.lowerLim x).comp Hx'
    simpa only [G,Function.comp_def,ofReal_im] using (continuous_im.tendsto _).comp hB
  · intro s hs
    obtain ⟨x,hx,Hx⟩:=D.top s hs
    have He:∀ᶠ y:ℝ in 𝓝[<] (1:ℝ),y∈Ioo 0 1:=Ioo_mem_nhdsLT one_pos
    have Hx':Tendsto (fun y:ℝ=>a.T (F (s+y*I))) (𝓝[<] 1) (𝓝[S (h a.f)] (x:ℂ)):=
      tendsto_nhdsWithin_iff.mpr ⟨Hx,He.mono (fun y hy=>a.L.m (D.maps (CanonicalIdeal.bx_pt hs hy)))⟩
    have hTop:Tendsto (fun y:ℝ=>G (s+y*I)) (𝓝[<] 1) (𝓝 ((M.upper x:ℂ)+I)):=by
      refine ((M.upperLim x).comp Hx').congr' ?_
      filter_upwards [He] with y hy
      change M.R.Ψ (a.T' (a.T (F (s+y*I))))=M.R.Ψ (F (s+y*I))
      rw [a.L.l _ (D.maps (CanonicalIdeal.bx_pt hs hy))]
    simpa only [add_im,ofReal_im,I_im,zero_add,Function.comp_def] using (continuous_im.tendsto _).comp hTop

/-- True intrinsic-wide class in one fixed physical marked system
belongs to a canonical whole rectangle genuinely wider than 5.
The original oriented arc may be the chosen orientation OR its
literal reverse; both give the same actual width. -/
theorem actual_AL_intrinsic_wide_canonical_dispatch
    {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h){b m:ℕ}(l u:ι→Fin b→ℝ)
    (a:Fin m→Arc P h)(M:∀k,FullMarkedFlower H (a k))
    (hComplete:∀a':Arc P h,2<a'.wid→∃k,a'.Rel H.pos (a k))
    (D:SideDatum P h b)
    (hWide:Sum.inl (Quotient.mk (actualSideSetoid P h b) D)∈ActualGlobalIntrinsicWide l u):
    ∃k:Fin m,5<(M k).M.R.W∧D.arc.Rel H.pos (a k):=by
  rcases hWide with hWide|hPer
  · obtain ⟨q,hq,he⟩:=hWide
    have heq:q=Quotient.mk (actualSideSetoid P h b) D:=Sum.inl.inj he
    obtain ⟨D',hD',r,W,F,G,hW,hr,HRect⟩:=hq
    have hEq:Quotient.mk (actualSideSetoid P h b) D'=Quotient.mk _ D:=hD'.trans heq
    obtain ⟨he,hf,hl,hu,n,m',hn,hm,hT⟩:=Quotient.exact hEq
    have hArc:D'.arc.Eqv D.arc:=⟨he,hf,n,m',hT⟩
    have hMid:W/2∈Ioo 0 W:=⟨half_pos HRect.rect.pos,half_lt_self HRect.rect.pos⟩
    obtain ⟨_,⟨x,hx,_⟩,_⟩:=HRect.rect.start _ hMid
    obtain ⟨_,⟨y,hy,_⟩,_⟩:=HRect.rect.fin _ hMid
    have hSide:=actual_intrinsic_HP_to_opposite_side H D'.arc (hx.1.trans hx.2) (hy.1.trans hy.2) hr HRect.rect
    obtain ⟨M'⟩:=exists_marked_flower H D'.arc
    have hW':W≤M'.R.W:=actual_AL_intrinsic_side_width_le_whole M' hSide
    have hA:5<D'.arc.wid:=by rw [M'.R.wid];linarith
    have hSame:D'.arc.wid=D.arc.wid:=
      Arc.Rel.wid H quadMap (Or.inl hArc)
    have hD:5<D.arc.wid:=hSame ▸ hA
    obtain ⟨k,hk⟩:=hComplete D.arc (by linarith)
    have hSame':D.arc.wid=(a k).wid:=Arc.Rel.wid H quadMap hk
    refine ⟨k,?_,hk⟩
    rw [←(M k).M.R.wid,←hSame'];exact hD
  · obtain ⟨q,_,he⟩:=hPer
    cases he

end GeneralMultibrot.ActualALMeasuredSelection

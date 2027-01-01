/- The same true source and target canonical Rec rectangles, after
an exact two-end covering square, have the needed image height
limits. Uniform lifted lower-height preservation is sufficient; no
fictitious boundary extension of a real QR strip map is assumed. -/
module
public import GeneralMultibrot.ActualPrimitiveStripRelativeHeight
public import GeneralMultibrot.HolomorphicRectangleWidth
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Metric
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualPrimitiveStripRelativeHeight
open GeneralMultibrot.FoliatedRectangleFlow (Bx isOpen_Bx)
namespace GeneralMultibrot.ActualPrimitiveProjectedRectangleEnds
set_option maxHeartbeats 3500000
variable {ι κ:Type}{Y Z:Set ℂ}{N:ι→Filter ℂ}{M:κ→Filter ℂ}
variable {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
variable (H:Sys Y N P h)(K:Sys Z M Q k)(a:Arc P h)(b:Arc Q k)
variable (A:Rec a)(B:Rec b)(T U:ℂ→ℂ)
variable (Tm:MapsTo T (S (h a.e)) (S (k b.e)))
variable (Um:MapsTo U (S (h a.f)) (S (k b.f)))
variable (hSquare:∀z∈S (h a.e),b.T (T z)=U (a.T z))
variable (Tlow:∀η>0,∃δ>0,∀z∈S (h a.e),z.im<δ→(T z).im<η)
variable (Ulow:∀η>0,∃δ>0,∀z∈S (h a.f),z.im<δ→(U z).im<η)
def rectangleMap:ℂ→ℂ:=B.Ψ∘T∘A.Φ
include Tm in
theorem rectangleMap_maps:MapsTo (rectangleMap a b A B T) (Bx A.W) (Bx B.W):=B.q.m'.comp (Tm.comp A.q.m)
include K Tm Tlow in
theorem actual_project_rectangle_bottom(x:ℝ)(hx:x∈Ioo 0 A.W):
    Tendsto (fun y:ℝ=>(rectangleMap a b A B T ((x:ℂ)+y*I)).im) (𝓝[>] 0) (𝓝 0):=by
  obtain ⟨u,hU⟩:=A.q.start x hx
  have hIm:Tendsto (fun y:ℝ=>(A.Φ ((x:ℂ)+y*I)).im) (𝓝[>] 0) (𝓝 0):=by
    simpa [Function.comp_def] using continuous_im.continuousAt.tendsto.comp hU
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨δ,hδ,hD⟩:=Tlow (ε*k b.e) (mul_pos hε (K.pos _))
  filter_upwards [(pt_ev hx).1,hIm.eventually (Iio_mem_nhds hδ)] with y hy hy'
  let z:=A.Φ ((x:ℂ)+y*I)
  have hz:z∈S (h a.e):=A.q.m hy
  have hT:=hD z hz hy'
  have hB:0<(B.Ψ (T z)).im:=(B.q.m' (Tm hz)).2.1
  change dist (B.Ψ (T z)).im 0<ε
  rw [Real.dist_eq,sub_zero,abs_of_pos hB]
  exact ((actual_quad_relative_height K b B).1 _ (Tm hz)).trans_lt ((div_lt_iff₀ (K.pos _)).2 hT)
include H K Tm Um hSquare Ulow in
theorem actual_project_rectangle_top(x:ℝ)(hx:x∈Ioo 0 A.W):
    Tendsto (fun y:ℝ=>(rectangleMap a b A B T ((x:ℂ)+y*I)).im) (𝓝[<] 1) (𝓝 1):=by
  obtain ⟨u,hu,hU⟩:=A.q.fin x hx
  have huJ:u∈a.J:=A.J_eq.symm ▸ hu
  obtain ⟨_,_,_,_,C⟩:=H.cf a.L a.N
  obtain ⟨v,hv⟩:=C.lim_up a.L.m huJ
  have hs:Tendsto (fun y:ℝ=>A.Φ ((x:ℂ)+y*I)) (𝓝[<] 1) (𝓝[S (h a.e)] ((u:ℂ)+h a.e*I)):=
    tendsto_nhdsWithin_iff.mpr ⟨hU,((pt_ev hx).2).mono fun y hy=>A.q.m hy⟩
  have ht:Tendsto (fun y:ℝ=>a.T (A.Φ ((x:ℂ)+y*I))) (𝓝[<] 1) (𝓝 (v:ℂ)):=hv.comp hs
  have hIm:Tendsto (fun y:ℝ=>(a.T (A.Φ ((x:ℂ)+y*I))).im) (𝓝[<] 1) (𝓝 0):=by
    simpa [Function.comp_def] using continuous_im.continuousAt.tendsto.comp ht
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨δ,hδ,hD⟩:=Ulow (ε*k b.f) (mul_pos hε (K.pos _))
  filter_upwards [(pt_ev hx).2,hIm.eventually (Iio_mem_nhds hδ)] with y hy hy'
  let z:=A.Φ ((x:ℂ)+y*I)
  have hz:z∈S (h a.e):=A.q.m hy
  have hU:=hD (a.T z) (a.L.m hz) hy'
  have hB:(B.Ψ (T z)).im<1:=(B.q.m' (Tm hz)).2.2
  change dist (B.Ψ (T z)).im 1<ε
  rw [Real.dist_eq,abs_of_neg (sub_neg.2 hB),neg_sub]
  have hRel:1-(B.Ψ (T z)).im≤(U (a.T z)).im/k b.f:=by
    rw [←hSquare _ hz]
    exact (actual_quad_relative_height K b B).2 _ (Tm hz)
  exact hRel.trans_lt ((div_lt_iff₀ (K.pos _)).2 hU)
include H K A B Tm Um hSquare Tlow Ulow in
theorem actual_projected_holomorphic_arc_width(hT:DifferentiableOn ℂ T (S (h a.e))):a.wid≤b.wid:=by
  have hG:DifferentiableOn ℂ (rectangleMap a b A B T) (Bx A.W):=
    B.q.d'.comp (hT.comp A.q.d A.q.m) (Tm.comp A.q.m)
  rw [A.wid,B.wid]
  exact GeneralMultibrot.HolomorphicRectangleWidth.noninjective_holomorphic_width A.q.pos B.q.pos hG
    (rectangleMap_maps a b A B T Tm)
    (actual_project_rectangle_bottom K a b A B T Tm Tlow)
    (actual_project_rectangle_top H K a b A B T U Tm Um hSquare Ulow)
end GeneralMultibrot.ActualPrimitiveProjectedRectangleEnds
#print axioms GeneralMultibrot.ActualPrimitiveProjectedRectangleEnds.actual_projected_holomorphic_arc_width

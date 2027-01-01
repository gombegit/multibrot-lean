/- Exact same-side class reflection of compressed literal paths;
the equality of both real marked intervals is retained, not
weakened to a generic flower-trivial or neighboring-hop class. -/
module
public import GeneralMultibrot.ActualALReflectEmbeddedHop
public import GeneralMultibrot.CanonicalActualALRealizationStep
@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualALReflectEmbeddedHop GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.ActualFilledAccessMarkTransport
noncomputable section
namespace GeneralMultibrot.ActualALReflectEmbeddedSideTrivial
set_option maxHeartbeats 1700000

theorem actual_reflect_embedded_side_trivial {ι:Type*}{b:ℕ}{X Y:Set ℂ}{N N':ι→Filter ℂ}
    {P Q:ι→ℂ→ℂ}{h k:ι→ℝ}{J:ℂ→ℂ}(hX:IsOpen X)
    (H:Sys X N P h)(K:Sys Y N' Q k)
    (E:∀i,EndTransport (P i) (Q i) J (h i) (k i))
    (hJi:InjOn J X)(hTi:∀i,InjOn (E i).T (S (h i)))
    (l u l' u':ι→Fin b→ℝ)(hL:∀i j,(E i).k (l i j)=l' i j)(hU:∀i j,(E i).k (u i j)=u' i j)
    (γ δ:C(I,ℂ))(hγ:∀t∈Ioo (0:I) 1,γ t∈X)(hδ:∀t∈Ioo (0:I) 1,J (γ t)=δ t)
    (hRep:actualSideTrivialRep (P:=Q) (h:=k) l' u' δ):
    actualSideTrivialRep (P:=P) (h:=h) l u γ:=by
  obtain ⟨i,a,n,β,hx,hy,hβ⟩:=hRep
  let T:=E i
  obtain ⟨x,hx'⟩:=T.ks (β.path 0).re
  obtain ⟨y,hy'⟩:=T.ks (β.path 1).re
  obtain ⟨α,h0,h1,hα⟩:=actual_reflect_embedded_proper_lower hX (H.af i) (K.af i) T hJi (hTi i)
    γ δ hγ hδ β hβ hx' hy'
  have hL':T.k (l i a+n)=l' i a+n:=by rw[real_boundary_int_shift T,hL]
  have hU':T.k (u i a+n)=u' i a+n:=by rw[real_boundary_int_shift T,hU]
  refine ⟨i,a,n,α,?_,?_,hα⟩
  · rw[h0,ofReal_re]
    exact ⟨T.km.lt_iff_lt.mp (by rw[hL',hx'];exact hx.1),T.km.lt_iff_lt.mp (by rw[hU',hx'];exact hx.2)⟩
  · rw[h1,ofReal_re]
    exact ⟨T.km.lt_iff_lt.mp (by rw[hL',hy'];exact hy.1),T.km.lt_iff_lt.mp (by rw[hU',hy'];exact hy.2)⟩

end GeneralMultibrot.ActualALReflectEmbeddedSideTrivial

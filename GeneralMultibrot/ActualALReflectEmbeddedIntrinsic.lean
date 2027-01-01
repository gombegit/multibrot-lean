/- Exact inverse dictionary for compressed literal sewn paths.
It identifies the entire original oriented global class, not
only some model class with compatible width or endpoints. -/
module
public import GeneralMultibrot.ActualALReflectEmbeddedFar
public import GeneralMultibrot.ActualALTopologicalClassPath
@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualALReflectEmbeddedFar GeneralMultibrot.ActualALReflectEmbeddedHop
open GeneralMultibrot.ActualALTopologicalEndTransport GeneralMultibrot.ActualALTopologicalClassDictionary
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
open GeneralMultibrot.CanonicalActualIntrinsicPruningSet GeneralMultibrot.ActualFilledAccessMarkTransport
noncomputable section
namespace GeneralMultibrot.ActualALReflectEmbeddedIntrinsic
set_option maxHeartbeats 2500000

def analyticTopologicalEndTransport {P Q J:ℂ→ℂ}{h k:ℝ}
    (E:EndTransport P Q J h k):TopologicalEndTransport P Q J h k:=
    ⟨E.T,E.k,E.d.continuousOn,E.m,E.c,E.per,E.kc,E.km,E.ks,E.kp,E.low⟩

theorem actual_reflected_arc_image_eq {ι:Type*}{X Y:Set ℂ}{N N':ι→Filter ℂ}
    {P Q:ι→ℂ→ℂ}{h k:ι→ℝ}{J:ℂ→ℂ}(H:Sys X N P h)(K:Sys Y N' Q k)
    (E:∀i,EndTransport (P i) (Q i) J (h i) (k i))
    (hTi:∀i,InjOn (E i).T (S (h i))){b:ℕ}
    (a:Arc P h)(B:SideDatum Q k b)(he:a.e=B.arc.e)(hf:a.f=B.arc.f)
    (hSq:∀z∈S (h B.arc.e),B.arc.T ((E B.arc.e).T z)=(E B.arc.f).T (a.T z)):
    let U:=fun i=>analyticTopologicalEndTransport (E i)
    let hFib:=fun i z hz w hw (_:P i z=P i w) he=>hTi i hz hw he
    let A:SideDatum P h b:=⟨a,B.left,B.right,B.lx,B.rx⟩
    actualIntrinsicImage H K U hFib (Sum.inl (Quotient.mk (actualSideSetoid P h b) A))=
      Sum.inl (Quotient.mk (actualSideSetoid Q k b) B):=by
  intro U hFib A
  let AA:=actualSideImage H K U hFib A
  have hE:AA.arc.e=B.arc.e:=he
  have hF:AA.arc.f=B.arc.f:=hf
  have hs:∀z∈S (h B.arc.e),AA.arc.T ((E B.arc.e).T z)=(E B.arc.f).T (a.T z):=by
    intro z hz
    have hh:AA.arc.T ((U a.e).T z)=(U a.f).T (a.T z):=
      (actualArcImage H K U hFib a).sq z (he.symm▸hz)
    change AA.arc.T ((E a.e).T z)=(E a.f).T (a.T z) at hh
    rw[he,hf] at hh
    exact hh
  have hSame:∀z∈S (k B.arc.e),AA.arc.T z=B.arc.T z:=by
    let z₀:ℂ:=(h B.arc.e/2:ℝ)*Complex.I
    have hPos:0<h B.arc.e:=he ▸ H.pos a.e
    have hz₀:z₀∈S (h B.arc.e):=by simp[z₀,S,hPos]
    refine (K.af B.arc.f).uniq (GeneralMultibrot.CanonicalStripAutomorphism.convex_S _).isPreconnected
      (by simpa [hE] using AA.arc.L.d.continuousOn) B.arc.L.d.continuousOn
      (by simpa [hE,hF] using AA.arc.L.m) ?_ ((E B.arc.e).m hz₀) ((hs _ hz₀).trans (hSq _ hz₀).symm)
    intro z hz
    have hc:=AA.arc.L.c z (hE.symm▸hz)
    rw[hE,hF] at hc
    exact hc.trans (B.arc.L.c _ hz).symm
  change Sum.inl (Quotient.mk (actualSideSetoid Q k b) AA)=Sum.inl (Quotient.mk (actualSideSetoid Q k b) B)
  apply congrArg Sum.inl
  apply Quotient.sound
  refine ⟨hE,hF,rfl,rfl,0,0,by simp[AA,A,actualSideImage],by simp[AA,A,actualSideImage],?_⟩
  intro z hz
  simpa using (hSame z (hE▸hz)).symm

theorem actual_reflect_embedded_intrinsic {ι:Type*}{X Y:Set ℂ}{N N':ι→Filter ℂ}
    {P Q:ι→ℂ→ℂ}{h k:ι→ℝ}{J:ℂ→ℂ}(hX:IsOpen X)
    (H:Sys X N P h)(K:Sys Y N' Q k)
    (E:∀i,EndTransport (P i) (Q i) J (h i) (k i))
    (hJi:InjOn J X)(hTi:∀i,InjOn (E i).T (S (h i)))
    {b:ℕ}(l u l' u':ι→Fin b→ℝ)(hL:∀e j,(E e).k (l e j)=l' e j)
    (hU:∀e j,(E e).k (u e j)=u' e j)
    (γ δ:C(I,ℂ))(hγ:∀t∈Ioo (0:I) 1,γ t∈X)(hδ:∀t∈Ioo (0:I) 1,J (γ t)=δ t)
    (c:IntrinsicClass Q k b)(hc:actualIntrinsicPathRep l' u' c δ):
    let U:=fun i=>analyticTopologicalEndTransport (E i)
    let hFib:=fun i z hz w hw (_:P i z=P i w) he=>hTi i hz hw he
    ∃c':IntrinsicClass P h b,actualIntrinsicImage H K U hFib c'=c∧actualIntrinsicPathRep l u c' γ:=by
  intro U hFib
  have hL'(i:ι)(j:Fin b)(n:ℤ):(E i).k (l i j+n)=l' i j+n:=by rw[real_boundary_int_shift,hL]
  have hU'(i:ι)(j:Fin b)(n:ℤ):(E i).k (u i j+n)=u' i j+n:=by rw[real_boundary_int_shift,hU]
  cases c with
  | inl q=>
    obtain ⟨B,hB,β,hx,hβ,v,hv,hLim⟩:=hc
    obtain ⟨x,hx'⟩:=(E B.arc.e).ks (β.path 0).re
    obtain ⟨y,hy'⟩:=(E B.arc.f).ks v
    obtain ⟨a,he,hf,hSq,α,h0,hα,hFar⟩:=actual_reflect_embedded_far hX H K E hJi hTi γ δ hγ hδ B.arc β hβ hx'
      (hy'.symm ▸ hLim)
    let A:SideDatum P h b:=⟨a,B.left,B.right,B.lx,B.rx⟩
    let α':ProperIdealPath (h a.e) 0 (h a.e) univ univ:=
      ⟨α.path,fun t ht=>by rw[he];exact α.interior t ht,α.start,⟨α.finish.1,by rw[he];exact α.finish.2⟩⟩
    refine ⟨Sum.inl (Quotient.mk (actualSideSetoid P h b) A),?_,A,rfl,α',?_,?_,y,?_,?_⟩
    · rw[←hB]
      exact actual_reflected_arc_image_eq H K E hTi a B he hf hSq
    · change (α.path 0).re∈Ioo (l a.e B.left+B.lx) (u a.e B.left+B.lx)
      rw[h0,ofReal_re,he]
      exact ⟨(E _).km.lt_iff_lt.mp (by rw[hL',hx'];exact hx.1),
        (E _).km.lt_iff_lt.mp (by rw[hU',hx'];exact hx.2)⟩
    · intro t ht;simpa[α',A,he] using hα t ht
    · change y∈Ioo (l a.f B.right+B.rx) (u a.f B.right+B.rx)
      rw[hf]
      exact ⟨(E _).km.lt_iff_lt.mp (by rw[hL',hy'];exact hv.1),
        (E _).km.lt_iff_lt.mp (by rw[hU',hy'];exact hv.2)⟩
    · simpa[α',A,he,hf] using hFar
  | inr D=>
    obtain ⟨n,β,hx,hy,hβ⟩:=hc
    obtain ⟨x,hx'⟩:=(E D.endId).ks (β.path 0).re
    obtain ⟨y,hy'⟩:=(E D.endId).ks (β.path 1).re
    obtain ⟨α,h0,h1,hα⟩:=actual_reflect_embedded_proper_lower hX (H.af D.endId) (K.af D.endId)
      (E D.endId) hJi (hTi _) γ δ hγ hδ β hβ hx' hy'
    refine ⟨Sum.inr D,rfl,n,α,?_,?_,hα⟩
    · rw[h0,ofReal_re]
      exact ⟨(E _).km.lt_iff_lt.mp (by rw[hL',hx'];exact hx.1),
        (E _).km.lt_iff_lt.mp (by rw[hU',hx'];exact hx.2)⟩
    · rw[h1,ofReal_re]
      exact ⟨(E _).km.lt_iff_lt.mp (by rw[hL',hy'];exact hy.1),
        (E _).km.lt_iff_lt.mp (by rw[hU',hy'];exact hy.2)⟩

end GeneralMultibrot.ActualALReflectEmbeddedIntrinsic

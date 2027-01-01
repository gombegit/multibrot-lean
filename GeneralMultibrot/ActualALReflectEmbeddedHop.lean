/- Reflect an actual complete lower-lower sewn path back to an
embedded physical restriction when the ENTIRE projected path is
inside that restriction. A true local marked inverse at the two
ideal ends and the genuine small-domain path lift fix both deck
coordinates. A lower boundary modulo-one coincidence is not enough. -/
module
public import GeneralMultibrot.ActualALEndTransportInverseGerm
public import GeneralMultibrot.CanonicalActualGapOrdinaryLift
public import GeneralMultibrot.CanonicalActualHopMarkCount
public import GeneralMultibrot.CanonicalActualIntrinsicPathImage

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualALEndTransportInverseGerm
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualHopMarkCount
open GeneralMultibrot.ActualFilledAccessMarkTransport
noncomputable section
namespace GeneralMultibrot.ActualALReflectEmbeddedHop
set_option maxHeartbeats 2400000

theorem actual_reflect_embedded_proper_lower {X Y:Set ℂ}{N N':Filter ℂ}{P Q J:ℂ→ℂ}{h k:ℝ}
    (hX:IsOpen X)(A:AF X N P h)(B:AF Y N' Q k)(E:EndTransport P Q J h k)
    (hJi:InjOn J X)(hTi:InjOn E.T (S h))
    (γ δ:C(I,ℂ))(hγ:∀t∈Ioo (0:I) 1,γ t∈X)
    (hδ:∀t∈Ioo (0:I) 1,J (γ t)=δ t)
    (β:ProperIdealPath k 0 0 univ univ)(hβ:∀t∈Ioo (0:I) 1,Q (β.path t)=δ t)
    {x y:ℝ}(hx:E.k x=(β.path 0).re)(hy:E.k y=(β.path 1).re):
    ∃α:ProperIdealPath h 0 0 univ univ,α.path 0=(x:ℂ)∧α.path 1=(y:ℂ)∧
      ∀t∈Ioo (0:I) 1,P (α.path t)=γ t:=by
  let γ₀:Path (γ 0) (γ 1):=⟨γ,rfl,rfl⟩
  let g:ℝ→ℂ:=γ₀.extend
  let v:ℝ→ℂ:=(actualProperPath β).extend
  have hg:Continuous g:=γ₀.continuous_extend
  have hgc:MapsTo g (Ioo 0 1) X:=by
    intro t ht;dsimp[g];rw[Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩];exact hγ _ ht
  have hv:Continuous v:=(actualProperPath β).continuous_extend
  have hvm:MapsTo v (Ioo 0 1) (S k):=by
    intro t ht;dsimp[v];rw[Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩];exact β.interior _ ht
  have hProj(t:ℝ)(ht:t∈Ioo 0 1):Q (v t)=J (g t):=by
    dsimp[v,g];rw[Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact (hβ _ ht).trans (hδ _ ht).symm
  have hv0:Tendsto v (𝓝[>] (0:ℝ)) (𝓝[S k] (E.k x:ℂ)):=by
    rw[hx];exact actual_proper_lower_start_limit β
  have hv1:Tendsto v (𝓝[<] (1:ℝ)) (𝓝[S k] (E.k y:ℂ)):=by
    rw[hy];exact actual_proper_lower_finish_limit β
  obtain ⟨hG,hInv0⟩:=actual_end_transport_inverse_germ A.h_pos E hTi x
  have hInv1:=(actual_end_transport_inverse_germ A.h_pos E hTi y).2
  have hTimes:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),t∈Ioo (0:ℝ) 1:=Ioo_mem_nhdsGT one_pos
  obtain ⟨t₀,ht₀,hz⟩:=(hTimes.and (hv0.eventually hG)).exists
  obtain ⟨z₀,hz₀,hEq⟩:=hz
  have hzP:P z₀=g t₀:=hJi (A.maps hz₀) (hgc ht₀)
    ((E.c _ hz₀).symm.trans ((congrArg Q hEq).trans (hProj _ ht₀)))
  obtain ⟨ζ,hζc,hζm,hζP,hζ0⟩:=actual_AF_open_access_lift_at hX A hg.continuousOn hgc ht₀ hz₀ hzP
  have hComm:∀t∈Ioo (0:ℝ) 1,E.T (ζ t)=v t:=B.uniq isPreconnected_Ioo
    (E.d.continuousOn.comp hζc hζm) hv.continuousOn (E.m.comp hζm)
    (fun t ht=>by rw[E.c _ (hζm ht),hζP t ht,hProj t ht]) ht₀ (by rw[hζ0,hEq])
  let I₀:=invFunOn E.T (S h)
  have hI(t:ℝ)(ht:t∈Ioo 0 1):I₀ (v t)=ζ t:=by
    rw[←hComm t ht];exact hTi.leftInvOn_invFunOn (hζm ht)
  have hz0:Tendsto ζ (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)):=by
    apply (hInv0.comp hv0).congr'
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht;exact hI t ht
  have hz1:Tendsto ζ (𝓝[<] (1:ℝ)) (𝓝 (y:ℂ)):=by
    apply (hInv1.comp hv1).congr'
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht;exact hI t ht
  let η:=Path.ofContinuousOnIoo one_pos hζc hz0 hz1
  have hη(t:I)(ht:t∈Ioo (0:I) 1):η t=ζ t:=by
    simpa [η,AffineMap.lineMap_apply_ring] using Path.ofContinuousOnIoo_apply_of_mem_Ioo one_pos hζc hz0 hz1 ht
  let α:ProperIdealPath h 0 0 univ univ:=
    ⟨η.toContinuousMap,fun t ht=>by change η t∈S h;rw[hη t ht];exact hζm ht,
      ⟨mem_univ _,by change (η 0).im=0;rw[η.source];simp⟩,⟨mem_univ _,by change (η 1).im=0;rw[η.target];simp⟩⟩
  refine ⟨α,η.source,η.target,?_⟩
  intro t ht;change P (η t)=γ t;rw[hη t ht,hζP _ ht];dsimp[g];rw[Path.extend_apply _ t.2];rfl

/-- A genuine trivial or hop class in the sewn system reflects to
the original complete marked intervals under the actual embedding.
All real integer translations, not just their circular images, agree. -/
theorem actual_reflect_embedded_hop {ι:Type*}{b:ℕ}{X Y:Set ℂ}{N N':ι→Filter ℂ}
    {P Q:ι→ℂ→ℂ}{h k:ι→ℝ}{J:ℂ→ℂ}(hX:IsOpen X)
    (H:Sys X N P h)(K:Sys Y N' Q k)
    (E:∀i,EndTransport (P i) (Q i) J (h i) (k i))(hJi:InjOn J X)(hTi:∀i,InjOn (E i).T (S (h i)))
    (l u l' u':ι→Fin b→ℝ)(hL:∀i j,(E i).k (l i j)=l' i j)(hU:∀i j,(E i).k (u i j)=u' i j)
    (γ δ:C(I,ℂ))(hγ:∀t∈Ioo (0:I) 1,γ t∈X)(hδ:∀t∈Ioo (0:I) 1,J (γ t)=δ t)
    (hRep:actualTrivialOrHopRep (P:=Q) (h:=k) l' u' δ):
    actualTrivialOrHopRep (P:=P) (h:=h) l u γ:=by
  obtain ⟨i,a,b',n,m,β,hx,hy,hβ,hHop⟩:=hRep
  let T:=E i
  obtain ⟨x,hx'⟩:=T.ks ((β.path 0).re)
  obtain ⟨y,hy'⟩:=T.ks ((β.path 1).re)
  obtain ⟨α,ha0,ha1,hα⟩:=actual_reflect_embedded_proper_lower hX (H.af i) (K.af i) T hJi (hTi i)
    γ δ hγ hδ β hβ hx' hy'
  have hLi(j:Fin b)(s:ℤ):T.k (l i j+s)=l' i j+s:=by rw[real_boundary_int_shift T,hL]
  have hUi(j:Fin b)(s:ℤ):T.k (u i j+s)=u' i j+s:=by rw[real_boundary_int_shift T,hU]
  refine ⟨i,a,b',n,m,α,?_,?_,hα,?_⟩
  · rw[ha0,ofReal_re]
    exact ⟨T.km.lt_iff_lt.mp (by rw[hLi,hx'];exact hx.1),T.km.lt_iff_lt.mp (by rw[hUi,hx'];exact hx.2)⟩
  · rw[ha1,ofReal_re]
    exact ⟨T.km.lt_iff_lt.mp (by rw[hLi,hy'];exact hy.1),T.km.lt_iff_lt.mp (by rw[hUi,hy'];exact hy.2)⟩
  · rcases hHop with ⟨h0,h1⟩|h0|h0
    · exact Or.inl ⟨T.km.injective (by rw[hLi,hLi,h0]),T.km.injective (by rw[hUi,hUi,h1])⟩
    · exact Or.inr (Or.inl (T.km.injective (by rw[hUi,hLi,h0])))
    · exact Or.inr (Or.inr (T.km.injective (by rw[hUi,hLi,h0])))

end GeneralMultibrot.ActualALReflectEmbeddedHop

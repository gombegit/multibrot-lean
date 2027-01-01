/- Exactly the same completed nontrivial proper path may be
represented by another datum in its actual two-deck quotient.
Shift the entire ideal path and the far limit, rather than
repicking a geometrically different path. Actual global transport
then preserves BOTH inner ends and the oriented marked class.
Reconstructed source pending fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALInnerTimeClass
public import GeneralMultibrot.CanonicalActualIntrinsicPathImage
public import GeneralMultibrot.CanonicalActualFarProperPathTransport

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList GeneralMultibrot.CanonicalActualPaddedSideMarks
open GeneralMultibrot.CanonicalActualWideTransportMembership
open GeneralMultibrot.CanonicalActualFarProperPathTransport GeneralMultibrot.CanonicalActualSewnSmallGapTransfer
open GeneralMultibrot.ActualFilledAccessMarkTransport (real_boundary_int_shift)
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2600000

theorem actual_AL_nontrivial_rep_exact_datum
    {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h){b:ℕ}(l u:ι→Fin b→ℝ)
    (D:SideDatum P h b)(γ:C(I,ℂ))
    (hRep:actualIntrinsicPathRep l u (Sum.inl (Quotient.mk (actualSideSetoid P h b) D)) γ):
    ∃β:ProperIdealPath (h D.arc.e) 0 (h D.arc.e) univ univ,
      (β.path 0).re∈Ioo (l D.arc.e D.left+D.lx) (u D.arc.e D.left+D.lx)∧
      (∀t∈Ioo (0:I) 1,P D.arc.e (β.path t)=γ t)∧
      ∃y∈Ioo (l D.arc.f D.right+D.rx) (u D.arc.f D.right+D.rx),
        Tendsto D.arc.T (𝓝[S (h D.arc.e)] (β.path 1)) (𝓝[S (h D.arc.f)] (y:ℂ)):=by
  obtain ⟨E,hE,β,hβ0,hβ,y,hy,hFar⟩:=hRep
  obtain ⟨he,hf,hl,hr,n,m,hn,hm,hSq⟩:=Quotient.exact hE
  let ξ:ProperIdealPath (h D.arc.e) 0 (h D.arc.e) univ univ:=
    ⟨⟨fun t=>β.path t+n,β.path.continuous.add continuous_const⟩,
      fun t ht=>he ▸ CanonicalIdeal.add_mem (β.interior t ht) n,
      ⟨mem_univ _,by simp [β.start.2]⟩,
      ⟨mem_univ _,by simp [β.finish.2,←he]⟩⟩
  refine ⟨ξ,?_,?_,y+m,?_,?_⟩
  · change (β.path 0+n).re∈_
    rw [←he,←hl,←hn,add_re,intCast_re]
    push_cast
    exact ⟨by linarith [hβ0.1],by linarith [hβ0.2]⟩
  · intro t ht
    change P D.arc.e (β.path t+n)=γ t
    rw [←he,(H.af E.arc.e).per (β.interior t ht) n,hβ t ht]
  · rw [←hf,←hr,←hm]
    push_cast
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  · have hSub:Tendsto (fun z:ℂ=>z-(n:ℂ)) (𝓝[S (h D.arc.e)] (ξ.path 1))
        (𝓝[S (h E.arc.e)] (β.path 1)):=by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · have hc:=((show Continuous (fun z:ℂ=>z-(n:ℂ)) from continuous_id.sub continuous_const).continuousAt
          (x:=ξ.path 1)).tendsto.mono_left
          (show 𝓝[S (h D.arc.e)] (ξ.path 1)≤𝓝 (ξ.path 1) from nhdsWithin_le_nhds)
        simpa [ξ] using hc
      · filter_upwards [self_mem_nhdsWithin] with z hz
        have hz':z∈S (h E.arc.e):=he.symm ▸ hz
        simpa [sub_eq_add_neg] using CanonicalIdeal.add_mem hz' (-n)
    have hLim:Tendsto (fun z:ℂ=>E.arc.T (z-(n:ℂ))+(m:ℂ))
        (𝓝[S (h D.arc.e)] (ξ.path 1)) (𝓝 ((y+m:ℝ):ℂ)):=by
      push_cast
      exact ((hFar.mono_right nhdsWithin_le_nhds).comp hSub).add_const _
    have hEq:∀ᶠ z in 𝓝[S (h D.arc.e)] (ξ.path 1),E.arc.T (z-(n:ℂ))+(m:ℂ)=D.arc.T z:=by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have h':z-(n:ℂ)∈S (h E.arc.e):=by
        simpa [sub_eq_add_neg] using CanonicalIdeal.add_mem (he.symm ▸ hz) (-n)
      simpa using (hSq (z-(n:ℂ)) h').symm
    refine tendsto_nhdsWithin_iff.mpr ⟨hLim.congr' hEq,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact D.arc.L.m hz

theorem actual_AL_nontrivial_wide_path_image_inner {p:ℕ}{Y Y':Set ℂ}{N N':(Option (Fin p))→Filter ℂ}
    {P Q:(Option (Fin p))→ℂ→ℂ}{h k:(Option (Fin p))→ℝ}{J:ℂ→ℂ}(H:Sys Y N P h)(K:Sys Y' N' Q k)
    (I₀:Set (Option (Fin p)))(E:∀i∈I₀,EndTransport (P i) (Q i) J (h i) (k i))
    (hfib:∀(i:(Option (Fin p)))(hi:i∈I₀) z,z∈S (h i)→∀w∈S (h i),P i z=P i w→(E i hi).T z=(E i hi).T w→z=w)
    {b:ℕ}(l u l' u':(Option (Fin p))→Fin b→ℝ)
    (hL:∀e (he:e∈I₀) j,(E e he).k (l e j)=l' e j)
    (hU:∀e (he:e∈I₀) j,(E e he).k (u e j)=u' e j)
    (D:SideDatum P h b)(he:D.arc.e∈I₀)(hf:D.arc.f∈I₀)
    (hInner:D.arc.e≠none∧D.arc.f≠none)
    {r:ℝ→ℝ}(hr:∀x:ℝ,Tendsto D.arc.T' (𝓝[S (h D.arc.f)] (x:ℂ))
      (𝓝[S (h D.arc.e)] ((r x:ℂ)+h D.arc.e*Complex.I)))
    {W:ℝ}{F G:ℂ→ℂ}(hW:5<W)
    (A:FullMarkedHPRectangle W
      (lowerMark (h D.arc.e) '' Ioo (l D.arc.e D.left+D.lx) (u D.arc.e D.left+D.lx))
      (farMark (h D.arc.e) r '' Ioo (l D.arc.f D.right+D.rx) (u D.arc.f D.right+D.rx)) F G)
    (γ δ:C(I,ℂ))(hδ:∀t∈Ioo (0:I) 1,δ t=J (γ t))
    (β:ProperIdealPath (h D.arc.e) 0 (h D.arc.e) univ univ)
    (hx:(β.path 0).re∈Ioo (l D.arc.e D.left+D.lx) (u D.arc.e D.left+D.lx))
    (hβ:∀t∈Ioo (0:I) 1,P D.arc.e (β.path t)=γ t)
    {y:ℝ}(hy:y∈Ioo (l D.arc.f D.right+D.rx) (u D.arc.f D.right+D.rx))
    (hyLim:Tendsto D.arc.T (𝓝[S (h D.arc.e)] (β.path 1)) (𝓝[S (h D.arc.f)] (y:ℂ))):
    ∃c∈ActualGlobalIntrinsicWide (P:=Q) (h:=k) l' u',(∃q,c=Sum.inl q)∧InnerMarkedClass c∧actualIntrinsicPathRep l' u' c δ:=by
  obtain ⟨D',hDe,hDf,hDleft,hDright,hDlx,hDrx,hSq,hWide⟩:=
    actual_wide_nontrivial_global_membership H K I₀ E hfib l u l' u' hL hU D he hf hr hW A
  obtain ⟨r',_,_,_,hr',hInv'⟩:=actual_far_boundary_both K D'.arc
  have hr'':∀x:ℝ,Tendsto D'.arc.T' (𝓝[S (k D.arc.f)] (x:ℂ)) (𝓝[S (k D.arc.e)] ((r' x:ℂ)+k D.arc.e*Complex.I)):=by
    simpa [hDe,hDf] using hr'
  have hEnd:=actual_proper_far_coordinate_eq hr β hyLim
  obtain ⟨ξ,hξ0,hξ1,hξ⟩:=actual_transport_proper_far_path H K D.arc D'.arc hDe hDf
    (E _ he) (E _ hf) hSq hr hr'' β hEnd
  have hξx:(ξ.path 0).re∈Ioo (l' D.arc.e D.left+D.lx) (u' D.arc.e D.left+D.lx):=by
    rw [hξ0,ofReal_re]
    have h0: (E D.arc.e he).k (l D.arc.e D.left+D.lx)=l' D.arc.e D.left+D.lx:=by rw [real_boundary_int_shift,hL]
    have h1: (E D.arc.e he).k (u D.arc.e D.left+D.lx)=u' D.arc.e D.left+D.lx:=by rw [real_boundary_int_shift,hU]
    exact ⟨h0 ▸ (E D.arc.e he).km hx.1,h1 ▸ (E D.arc.e he).km hx.2⟩
  have hy':(E D.arc.f hf).k y∈Ioo (l' D.arc.f D.right+D.rx) (u' D.arc.f D.right+D.rx):=by
    have h0:(E D.arc.f hf).k (l D.arc.f D.right+D.rx)=l' D.arc.f D.right+D.rx:=by rw [real_boundary_int_shift,hL]
    have h1:(E D.arc.f hf).k (u D.arc.f D.right+D.rx)=u' D.arc.f D.right+D.rx:=by rw [real_boundary_int_shift,hU]
    exact ⟨h0 ▸ (E D.arc.f hf).km hy.1,h1 ▸ (E D.arc.f hf).km hy.2⟩
  let ξ' : ProperIdealPath (k D'.arc.e) 0 (k D'.arc.e) univ univ :=
    ⟨ξ.path,fun t ht=>by rw [hDe];exact ξ.interior t ht,ξ.start,
      ⟨ξ.finish.1,by rw [hDe];exact ξ.finish.2⟩⟩
  refine ⟨Sum.inl (Quotient.mk _ D'),hWide,⟨_,rfl⟩,⟨D',rfl,?_,?_⟩,D',rfl,ξ',?_,?_,(E D.arc.f hf).k y,?_,?_⟩
  · simpa [hDe] using hInner.1
  · simpa [hDf] using hInner.2
  · simpa [ξ',hDe,hDleft,hDlx] using hξx
  · intro t ht
    have h:=hξ t ht
    rw [hβ t ht,←hδ t ht] at h
    simpa [ξ',hDe] using h
  · simpa [hDf,hDright,hDrx] using hy'
  · have hEnd':ξ'.path 1=(r' ((E D.arc.f hf).k y):ℂ)+k D'.arc.e*Complex.I:=by simpa [ξ',hDe] using hξ1
    rw [hEnd']
    exact hInv' ((E D.arc.f hf).k y)


end GeneralMultibrot.ActualALMeasuredSelection

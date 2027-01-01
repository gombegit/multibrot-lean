/- Exact proper avoidance witness on ANY chosen datum of the
same genuine oriented quotient class. Both real deck offsets,
the actual far strip limit, and every literal projected
physical point are pinned, not just endpoint landing vertices.
Recovered source awaiting fresh checking. -/
module
public import GeneralMultibrot.ActualALOrientedClassAvoidance
public import GeneralMultibrot.CanonicalActualSideEquivPin

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualIntrinsicPruningSet GeneralMultibrot.CanonicalActualIntrinsicPathImage
open GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2600000

theorem actual_AL_pin_proper_nontrivial {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h){b:ℕ}(l u:ι→Fin b→ℝ)
    (D E:SideDatum P h b)(hDE:D.Equiv E)
    (α:ProperIdealPath (h E.arc.e) 0 (h E.arc.e) univ univ)
    (hα0:(α.path 0).re∈Ioo (l E.arc.e E.left+E.lx) (u E.arc.e E.left+E.lx))
    {y:ℝ}(hy:y∈Ioo (l E.arc.f E.right+E.rx) (u E.arc.f E.right+E.rx))
    (hFar:Tendsto E.arc.T (𝓝[S (h E.arc.e)] (α.path 1)) (𝓝[S (h E.arc.f)] (y:ℂ))):
    ∃δ:ProperIdealPath (h D.arc.e) 0 (h D.arc.e) univ univ,
      (δ.path 0).re∈Ioo (l D.arc.e D.left+D.lx) (u D.arc.e D.left+D.lx)∧
      (∀t∈Ioo (0:I) 1,P D.arc.e (δ.path t)=P E.arc.e (α.path t))∧
      ∃v∈Ioo (l D.arc.f D.right+D.rx) (u D.arc.f D.right+D.rx),
        Tendsto D.arc.T (𝓝[S (h D.arc.e)] (δ.path 1)) (𝓝[S (h D.arc.f)] (v:ℂ)):=by
  obtain ⟨ee,ef,el,er,n,m,hn,hm,hShift⟩:=hDE
  have hHe:h D.arc.e=h E.arc.e:=congrArg h ee
  have hHf:h D.arc.f=h E.arc.f:=congrArg h ef
  let δ:ProperIdealPath (h D.arc.e) 0 (h D.arc.e) univ univ:=
    ⟨⟨fun t=>α.path t+(-n:ℤ),α.path.continuous.add continuous_const⟩,
      fun t ht=>hHe.symm ▸ CanonicalIdeal.add_mem (α.interior t ht) (-n),
      ⟨mem_univ _,by simp [α.start.2]⟩,
      ⟨mem_univ _,by simp [hHe,α.finish.2]⟩⟩
  have hδ(t:I):δ.path t=α.path t+(-n:ℤ):=rfl
  have hNr:(D.lx:ℝ)+(n:ℝ)=(E.lx:ℝ):=by exact_mod_cast hn
  have hMr:(D.rx:ℝ)+(m:ℝ)=(E.rx:ℝ):=by exact_mod_cast hm
  have hStart:(δ.path 0).re∈Ioo (l D.arc.e D.left+D.lx) (u D.arc.e D.left+D.lx):=by
    rw [hδ,ee,el]
    push_cast
    simp only [Complex.add_re,Complex.neg_re]
    simp
    exact ⟨by linarith [hα0.1],by linarith [hα0.2]⟩
  let v:=y-(m:ℝ)
  have hv:v∈Ioo (l D.arc.f D.right+D.rx) (u D.arc.f D.right+D.rx):=by
    rw [ef,er]
    exact ⟨by dsimp [v];linarith [hy.1],by dsimp [v];linarith [hy.2]⟩
  have hTr:Tendsto (fun z:ℂ=>z+n) (𝓝[S (h D.arc.e)] (δ.path 1))
      (𝓝[S (h E.arc.e)] (α.path 1)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hlim : Tendsto (fun z:ℂ=>z+n) (𝓝[S (h D.arc.e)] (δ.path 1)) (𝓝 (δ.path 1+(n:ℂ))) :=
        ((by fun_prop:Continuous (fun z:ℂ=>z+n)).continuousAt (x:=δ.path 1)).tendsto.mono_left nhdsWithin_le_nhds
      have ht:δ.path 1+(n:ℂ)=α.path 1:=by rw [hδ];push_cast;ring
      rwa [ht] at hlim
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact hHe ▸ CanonicalIdeal.add_mem hz n
  have hF:Tendsto D.arc.T (𝓝[S (h D.arc.e)] (δ.path 1)) (𝓝 (v:ℂ)):=by
    have hlim:=((hFar.comp hTr).mono_right nhdsWithin_le_nhds).sub_const (m:ℂ)
    refine (show Tendsto (fun z:ℂ=>E.arc.T (z+n)-(m:ℂ)) (𝓝[S (h D.arc.e)] (δ.path 1)) (𝓝 (v:ℂ))
        from by simpa [v,Function.comp_def] using hlim).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [hShift z hz]
    ring
  refine ⟨δ,hStart,?_,v,hv,tendsto_nhdsWithin_iff.mpr ⟨hF,
    eventually_mem_nhdsWithin.mono fun z hz=>D.arc.L.m hz⟩⟩
  intro t ht
  rw [hδ,ee]
  exact (H.af E.arc.e).per (α.interior t ht) (-n)

theorem actual_AL_proper_avoidance_for_datum {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h){b:ℕ}(l u:ι→Fin b→ℝ)
    (D:SideDatum P h b){V:Set ℂ}
    (hA:actualIntrinsicProperAvoiding l u (Sum.inl (Quotient.mk (actualSideSetoid P h b) D)) V):
    ∃δ:ProperIdealPath (h D.arc.e) 0 (h D.arc.e) univ univ,
      (δ.path 0).re∈Ioo (l D.arc.e D.left+D.lx) (u D.arc.e D.left+D.lx)∧
      (∀t∈Ioo (0:I) 1,P D.arc.e (δ.path t)∈V)∧
      ∃v∈Ioo (l D.arc.f D.right+D.rx) (u D.arc.f D.right+D.rx),
        Tendsto D.arc.T (𝓝[S (h D.arc.e)] (δ.path 1)) (𝓝[S (h D.arc.f)] (v:ℂ)):=by
  obtain ⟨E,hE,α,hα,hAv,y,hy,hFar⟩:=hA
  obtain ⟨δ,hδ,hPhys,v,hv,hF⟩:=actual_AL_pin_proper_nontrivial H l u D E
    (Quotient.exact hE.symm) α hα hy hFar
  exact ⟨δ,hδ,fun t ht=>(hPhys t ht).symm ▸ hAv t ht,v,hv,hF⟩

/-- Lower-lower witnesses normalized to the original relative
integer turn by one common initial shift. -/
theorem actual_AL_pin_proper_peripheral {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h){b:ℕ}(l u:ι→Fin b→ℝ)
    (D:PeripheralDatum ι b)(n:ℤ)
    (α:ProperIdealPath (h D.endId) 0 0 univ univ)
    (h0:(α.path 0).re∈Ioo (l D.endId D.left+n) (u D.endId D.left+n))
    (h1:(α.path 1).re∈Ioo (l D.endId D.right+(n+D.turn:ℤ)) (u D.endId D.right+(n+D.turn:ℤ))):
    ∃δ:ProperIdealPath (h D.endId) 0 0 univ univ,
      (δ.path 0).re∈Ioo (l D.endId D.left) (u D.endId D.left)∧
      (δ.path 1).re∈Ioo (l D.endId D.right+D.turn) (u D.endId D.right+D.turn)∧
      ∀t∈Ioo (0:I) 1,P D.endId (δ.path t)=P D.endId (α.path t):=by
  let δ:ProperIdealPath (h D.endId) 0 0 univ univ:=
    ⟨⟨fun t=>α.path t+(-n:ℤ),α.path.continuous.add continuous_const⟩,
      fun t ht=>CanonicalIdeal.add_mem (α.interior t ht) (-n),
      ⟨mem_univ _,by simp [α.start.2]⟩,⟨mem_univ _,by simp [α.finish.2]⟩⟩
  have he(t:I):(δ.path t).re=(α.path t).re-(n:ℝ):=by
    simp [δ,sub_eq_add_neg]
  refine ⟨δ,?_,?_,fun t ht=>(H.af D.endId).per (α.interior t ht) (-n)⟩
  · rw [he]
    exact ⟨by linarith [h0.1],by linarith [h0.2]⟩
  · rw [he]
    push_cast at h1
    exact ⟨by linarith [h1.1],by linarith [h1.2]⟩

end GeneralMultibrot.ActualALMeasuredSelection

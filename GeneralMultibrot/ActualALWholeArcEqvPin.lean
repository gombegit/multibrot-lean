/- Pin a proper vertical of one whole Arc into another
verified equivalent whole Arc using the exact two integer
turns. The literal physical path is preserved. This
identifies the two WHOLE ordinary end intervals in the same
universal cover; no chosen near real point is required.
Recovered source pending fresh checking. -/
module
public import GeneralMultibrot.CanonicalActualIntrinsicPathImage
public import GeneralMultibrot.CanonicalActualALClassType
public import GeneralMultibrot.ActualALWholeOrdinaryIntervals

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalActualALClassType GeneralMultibrot.CanonicalActualIntrinsicPathImage
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2800000

theorem actual_AL_pin_whole_arc_equiv {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h)(D E:Arc P h)(hEq:D.Eqv E)
    (β:ProperIdealPath (h E.e) 0 (h E.e) univ E.J):
    ∃γ:ProperIdealPath (h D.e) 0 (h D.e) univ D.J,
      ∀t∈Ioo (0:I) 1,P D.e (γ.path t)=P E.e (β.path t):=by
  rcases D with ⟨i,j,T,T',L,hN⟩
  rcases E with ⟨i',j',U,U',M,hN'⟩
  obtain ⟨hi,hj,n,m,hComm⟩:=hEq
  change i=i' at hi
  change j=j' at hj
  subst i'
  subst j'
  let D:Arc P h:=⟨i,j,T,T',L,hN⟩
  let E:Arc P h:=⟨i,j,U,U',M,hN'⟩
  have hβJ:(β.path 1).re∈E.J:=β.finish.1
  obtain ⟨_,_,_,_,C⟩:=H.cf M hN'
  obtain ⟨u,hu⟩:=C.lim_up M.m hβJ
  have hRe:β.path 1=((β.path 1).re:ℂ)+(h i:ℂ)*Complex.I:=by apply Complex.ext <;> simp [β.finish.2]
  rw [←hRe] at hu
  have hu' : Tendsto U (𝓝[S (h i)] (β.path 1)) (𝓝[S (h j)] (u:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu,eventually_mem_nhdsWithin.mono fun _ hz=>M.m hz⟩
  let τ:ProperIdealPath (h i) 0 (h i) univ univ:=
    ⟨⟨fun t=>β.path t-n,β.path.continuous.sub continuous_const⟩,
      fun t ht=>by simpa [sub_eq_add_neg] using add_mem (β.interior t ht) (-n),
      ⟨mem_univ _,by simp [β.start.2]⟩,⟨mem_univ _,by simp [β.finish.2]⟩⟩
  have hAlg(z:ℂ)(hz:z∈S (h i)):T (z-n)=U z-m:=by
    have hz':z-n∈S (h i):=by simpa [sub_eq_add_neg] using add_mem hz (-n)
    have he:=hComm (z-n) hz'
    change U (z-n+n)=T (z-n)+m at he
    rw [sub_add_cancel] at he
    linear_combination -he
  have hShift:Tendsto (fun z:ℂ=>z+n) (𝓝[S (h i)] (τ.path 1)) (𝓝[S (h i)] (β.path 1)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,eventually_mem_nhdsWithin.mono fun _ hz=>add_mem hz n⟩
    have h:τ.path 1+(n:ℂ)=β.path 1:=by change β.path 1-n+n=β.path 1;ring
    rw [←h]
    exact ((by fun_prop:Continuous (fun z:ℂ=>z+n)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hT:Tendsto T (𝓝[S (h i)] (τ.path 1)) (𝓝[S (h j)] (((u-(m:ℝ)):ℝ):ℂ)):=by
    have hMinus:Tendsto (fun z:ℂ=>z-m) (𝓝[S (h j)] (u:ℂ)) (𝓝[S (h j)] (((u-(m:ℝ)):ℝ):ℂ)):=by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,eventually_mem_nhdsWithin.mono fun _ hz=>by
        simpa [sub_eq_add_neg] using add_mem hz (-m)⟩
      push_cast
      exact ((by fun_prop:Continuous (fun z:ℂ=>z-m)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    refine (hMinus.comp (hu'.comp hShift)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have he:=hAlg (z+n) (add_mem hz n)
    simpa using he.symm
  obtain ⟨r,_,_,hr,hInv,_⟩:=actual_far_boundary_both H D
  have hEnd:τ.path 1=(r (u-(m:ℝ)):ℂ )+(h i:ℂ)*Complex.I:=actual_proper_far_coordinate_eq (a:=D) hInv τ hT
  have hJ:(τ.path 1).re∈D.J:=by rw [hEnd];simpa using hr (mem_univ (u-(m:ℝ)))
  let γ:ProperIdealPath (h D.e) 0 (h D.e) univ D.J:=⟨τ.path,τ.interior,τ.start,⟨hJ,τ.finish.2⟩⟩
  refine ⟨γ,?_⟩
  intro t ht
  change P i (β.path t-n)=P i (β.path t)
  simpa [sub_eq_add_neg] using (H.af i).per (β.interior t ht) (-n)

end GeneralMultibrot.ActualALMeasuredSelection

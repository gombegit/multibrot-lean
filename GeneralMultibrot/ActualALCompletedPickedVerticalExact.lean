/- Convert the actual simple repicked physical HP vertical
back to its chosen near strip, keeping the original exact
upper proper coordinate. The HP path/physical completion is
not picked again. Thus the tested path's disjointness and
same geometry remain literal. Recovered source awaiting
fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALGeneralHPCompletion
public import GeneralMultibrot.CanonicalActualALClassType
public import GeneralMultibrot.ActualALProperPathCommonHP

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2700000

theorem actual_AL_complete_picked_vertical_exact {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h){base:ι}{x y:ℝ}
    {U:HPOrdinaryPoint H base x}{V:HPOrdinaryPoint H base y}
    {T T':ℂ→ℂ}(L:Lift (P U.e) (P V.e) (h U.e) (h V.e) T T')
    (hComm:∀z∈S (h V.e),U.T' (V.T z)=T' z)
    {p q z:ℂ}(C:CompletedGeneralHPPath H U V p q)
    (hz:z.im=h U.e)(hEnd:Tendsto T' (𝓝[S (h V.e)] (V.mark:ℂ)) (𝓝 z)):
    ∃α:ProperIdealPath (h U.e) 0 (h U.e) univ univ,
      α.path 0=(U.mark:ℂ)∧α.path 1=z∧
      (∀t∈Ioo (0:I) 1,P U.e (α.path t)=C.γ t)∧
      Tendsto (T∘(actualProperPath α).extend) (𝓝[<] (1:ℝ)) (𝓝[S (h V.e)] (V.mark:ℂ)):=by
  let a:ℝ→ℂ:=U.T'∘sl (h base)∘C.ω.extend
  let b:ℝ→ℂ:=V.T'∘sl (h base)∘C.ω.extend
  have hω:MapsTo C.ω.extend (Ioo (0:ℝ) 1) upperHP:=by
    intro t ht;rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩];exact (C.inHP _ ht).1
  have ha:MapsTo a (Ioo (0:ℝ) 1) (S (h U.e)):=fun t ht=>U.L.m' (sl_maps (H.pos _) (hω ht))
  have hb:MapsTo b (Ioo (0:ℝ) 1) (S (h V.e)):=fun t ht=>V.L.m' (sl_maps (H.pos _) (hω ht))
  have hac:ContinuousOn a (Ioo 0 1):=(U.L.d'.continuousOn.comp (sl_diff _).continuousOn (sl_maps (H.pos _))).comp
    C.ω.continuous_extend.continuousOn hω
  have hAB:∀t∈Ioo (0:ℝ) 1,a t=T' (b t):=by
    intro t ht
    change U.T' (sl (h base) (C.ω.extend t))=T' (V.T' (sl (h base) (C.ω.extend t)))
    rw [←hComm _ (V.L.m' (sl_maps (H.pos _) (hω ht))),V.L.r _ (sl_maps (H.pos _) (hω ht))]
  have haEnd:Tendsto a (𝓝[<] (1:ℝ)) (𝓝 z):=by
    refine (hEnd.comp C.low₁).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht using (hAB t ht).symm
  obtain ⟨α,h0,h1,hα⟩:=actual_complete_strip_path (e:=0) (f:=h U.e) hac ha
    (C.low₀.mono_right nhdsWithin_le_nhds) haEnd (by simp) hz
  have hαP:∀t∈Ioo (0:I) 1,P U.e (α.path t)=C.γ t:=by
    intro t ht
    rw [C.literal t ht,hα t ht]
    change P U.e (U.T' (sl (h base) (C.ω.extend (t:ℝ))))=P base (sl (h base) (C.ω t))
    rw [Path.extend_apply _ t.2]
    exact U.L.symm.c _ (sl_maps (H.pos _) (C.inHP t ht).1)
  have hF:Tendsto (T∘(actualProperPath α).extend) (𝓝[<] (1:ℝ)) (𝓝[S (h V.e)] (V.mark:ℂ)):=by
    refine C.low₁.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    change b t=T ((actualProperPath α).extend t)
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    change b t=T (α.path ⟨t,ht.1.le,ht.2.le⟩)
    rw [hα ⟨t,ht.1.le,ht.2.le⟩ ht]
    exact ((congrArg T (hAB t ht)).trans (L.r _ (hb ht))).symm
  exact ⟨α,h0,h1,hαP,hF⟩

end GeneralMultibrot.ActualALMeasuredSelection

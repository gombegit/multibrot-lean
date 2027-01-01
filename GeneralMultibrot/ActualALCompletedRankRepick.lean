/- A rank vertical with genuine finite physical ray crossings
can be re-picked at the actual accessible INNER side mark while
keeping the SAME actual upper proper coordinate/physical cap.
The radial-first insertion is in a genuine cut-free inner collar.
The new completed rank path need not be simple; its exact
proper class and crossing bound are the invariant quantities.
Recovered source pending fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALRadialFirstRankSlide
public import GeneralMultibrot.ActualALOuterGreenMarks
public import GeneralMultibrot.CanonicalActualALClassType

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualALClassType
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2400000

/-- Exact new completed rank representative with the same
physical outer mark and no additional physical crossings. -/
theorem actual_AL_completed_rank_repick {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {H:ℝ}(hH:0<H){Y K C:Set ℂ}{P Q T T':ℂ→ℂ}{h k:ℝ}
    (A:AF Y (𝓝ˢ K) P h)(L:Lift P Q h k T T')
    (O:OuterGreenMark hd c H Q k)(hC:IsClosed C)(hKC:Disjoint K C)
    (α:ProperIdealPath h 0 h univ univ){y:ℝ}
    (hFar:Tendsto T (𝓝[S h] (α.path 1)) (𝓝[S k] (y:ℂ)))
    (hFin:{t:I|t∈Ioo (0:I) 1∧P (α.path t)∈C}.Finite)
    {x:ℝ}{p:ℂ}(hRad:Tendsto (fun t:ℝ=>P ((x:ℂ)+(t:ℂ)*Complex.I)) (𝓝[>] (0:ℝ)) (𝓝 p)):
    ∃β:ProperIdealPath h 0 h univ univ,∃γ:Path p (physicalStrip hd c (H,O.b y)),
      β.path 0=(x:ℂ)∧β.path 1=α.path 1∧
      (∀t∈Ioo (0:I) 1,γ t=P (β.path t))∧
      {t:I|t∈Ioo (0:I) 1∧γ t∈C}.Finite∧
      {t:I|t∈Ioo (0:I) 1∧γ t∈C}.ncard≤{t:I|t∈Ioo (0:I) 1∧P (α.path t)∈C}.ncard:=by
  obtain ⟨δ,hδ,hLow⟩:=actual_cut_free_physical_low A hC hKC
  have hFin':ProperFiniteCutTimes (fun z:S h=>P z) C α:=by
    unfold ProperFiniteCutTimes
    rwa [actual_proper_strip_cut_times_eq]
  obtain ⟨β,h0,h1,hFinβ,hCount,⟨v,hv,hvEq⟩,_⟩:=
    actual_AL_cut_free_radial_first_slide convex_univ α hFin' hδ (fun z hz=>hLow _ z.2 hz) x
  have hMaps:MapsTo (actualProperPath β).extend (Ioo 0 1) (S h):=by
    intro t ht;rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩];exact β.interior _ ht
  let f:=P∘(actualProperPath β).extend
  have hf:ContinuousOn f (Ioo 0 1):=A.diff.continuousOn.comp (actualProperPath β).continuous_extend.continuousOn hMaps
  have hScale:Tendsto (fun t:ℝ=>4*t*v) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((by fun_prop:Continuous (fun t:ℝ=>4*t*v)).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos (mul_pos (by norm_num : (0:ℝ)<4) ht) hv
  have hStart:Tendsto f (𝓝[>] (0:ℝ)) (𝓝 p):=by
    refine (hRad.comp hScale).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1/4 by norm_num)] with t ht
    have ht1:t≤1:=ht.2.le.trans (by norm_num)
    change P ((x:ℂ)+((4*t*v:ℝ):ℂ)*Complex.I)=P ((actualProperPath β).extend t)
    rw [Path.extend_apply _ ⟨ht.1.le,ht1⟩]
    let u : I := ⟨t,ht.1.le,ht1⟩
    change P ((x:ℂ)+((4*t*v:ℝ):ℂ)*Complex.I)=P (β.path u)
    exact congrArg P (hvEq u ht.2.le).symm
  have hEnd:Tendsto f (𝓝[<] (1:ℝ)) (𝓝 (physicalStrip hd c (H,O.b y))):=by
    have hβLim : Tendsto (actualProperPath β).extend (𝓝[<] (1:ℝ)) (𝓝[S h] (α.path 1)) := by
      rw [←h1]
      exact actual_AL_terminal_strip_limit β
    have hT:=hFar.comp hβLim
    refine ((actual_AL_outer_mark_physical_limit hd hc hH O y).comp hT).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    exact L.c _ (hMaps ht)
  let γ:=Path.ofContinuousOnIoo one_pos hf hStart hEnd
  have hγ:∀t∈Ioo (0:I) 1,γ t=P (β.path t):=by
    intro t ht
    have he:=Path.ofContinuousOnIoo_apply_of_mem_Ioo one_pos hf hStart hEnd ht
    simpa [γ,f,Function.comp_def,AffineMap.lineMap_apply_ring,Path.extend_apply _ t.2,actualProperPath] using he
  have hCutEq:{t:I|t∈Ioo (0:I) 1∧γ t∈C}={t:I|t∈Ioo (0:I) 1∧β.path t∈stripCut (fun z:S h=>P z) C}:=by
    rw [actual_proper_strip_cut_times_eq]
    ext t;constructor
    · rintro ⟨ht,hC⟩;exact ⟨ht,hγ t ht ▸ hC⟩
    · rintro ⟨ht,hC⟩;exact ⟨ht,(hγ t ht).symm ▸ hC⟩
  unfold ProperFiniteCutTimes at hFinβ
  rw [←hCutEq] at hFinβ hCount
  rw [actual_proper_strip_cut_times_eq] at hCount
  exact ⟨β,γ,h0,h1,hγ,hFinβ,hCount⟩

end GeneralMultibrot.ActualALMeasuredSelection

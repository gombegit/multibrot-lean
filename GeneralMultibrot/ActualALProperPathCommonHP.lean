/- Actual original proper marked class representatives in a
common universal half-plane. This preserves literal projected
physical paths and complete actual near/far limits through
the one true commuting lift square; the proper path need not
be simple. -/
module
public import GeneralMultibrot.CanonicalActualReverseProperEnd
public import GeneralMultibrot.CanonicalActualWideCommonHP
public import GeneralMultibrot.CanonicalActualPathGeodesicStraightening

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.ActualALProperPathCommonHP
set_option maxHeartbeats 1900000

theorem actual_proper_marked_to_common_HP {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h){i j base:ι}
    {T T' U U' V V':ℂ→ℂ}(L:Lift (P i) (P j) (h i) (h j) T T')
    (L₀:Lift (P i) (P base) (h i) (h base) U U')
    (L₁:Lift (P j) (P base) (h j) (h base) V V')
    (hComm:∀z∈S (h i),V (T z)=U z)
    {e:ℝ}{J K:Set ℝ}(α:ProperIdealPath (h i) 0 e J K)
    {y:ℝ}(hFar:Tendsto (T∘(actualProperPath α).extend) (𝓝[<] (1:ℝ)) (𝓝[S (h j)] (y:ℂ))):
    ∃γ:Path (hpEndMark H L₀ (α.path 0).re:ℂ) (hpEndMark H L₁ y:ℂ),
      (∀t∈Ioo (0:I) 1,γ t∈upperHP)∧
      (∀t∈Ioo (0:I) 1,γ t=se (h base) (U (α.path t)))∧
      ∀t∈Ioo (0:I) 1,physicalHP (P base) (h base) (γ t)=P i (α.path t):=by
  let f:ℝ→ℂ:=se (h base)∘U∘(actualProperPath α).extend
  have hMaps:MapsTo (actualProperPath α).extend (Ioo 0 1) (S (h i)):=by
    intro t ht;rw[Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩];exact α.interior _ ht
  have hfc:ContinuousOn f (Ioo 0 1):=((se_diff _).continuous.continuousOn.comp L₀.d.continuousOn L₀.m).comp
    (actualProperPath α).continuous_extend.continuousOn hMaps
  have h0:Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (hpEndMark H L₀ (α.path 0).re:ℂ)):=
    (hpEndOrdinaryPoint H L₀ (α.path 0).re).lim.comp (actual_proper_lower_start_limit α)
  have h1:Tendsto f (𝓝[<] (1:ℝ)) (𝓝 (hpEndMark H L₁ y:ℂ)):=by
    have he:=(hpEndOrdinaryPoint H L₁ y).lim.comp hFar
    refine he.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    change se (h base) (V (T ((actualProperPath α).extend t)))=se (h base) (U ((actualProperPath α).extend t))
    rw[hComm _ (hMaps ht)]
  let γ:=Path.ofContinuousOnIoo one_pos hfc h0 h1
  have hγ(t:I)(ht:t∈Ioo (0:I) 1):γ t=se (h base) (U (α.path t)):=by
    have he:=Path.ofContinuousOnIoo_apply_of_mem_Ioo one_pos hfc h0 h1 ht
    simpa[γ,f,actualProperPath,AffineMap.lineMap_apply_ring,Path.extend_apply _ t.2] using he
  refine ⟨γ,?_,hγ,?_⟩
  · intro t ht
    rw[hγ t ht]
    exact se_maps (H.pos _) (L₀.m (α.interior t ht))
  · intro t ht
    rw[hγ t ht]
    change P base (sl (h base) (se (h base) (U (α.path t))))=P i (α.path t)
    rw[sl_se (H.pos _) (L₀.m (α.interior t ht)),L₀.c _ (α.interior t ht)]

end GeneralMultibrot.ActualALProperPathCommonHP

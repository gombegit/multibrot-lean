/- Actual full-system geodesic completion for arbitrary end filters, including the outer end. Physical endpoint identification is separate, never an assumed compact outer hole. Recovered source pending fresh checks. -/
module
public import GeneralMultibrot.ActualALWideHPCompletion
public import GeneralMultibrot.CanonicalActualLeafALEndpoints
public import GeneralMultibrot.CanonicalActualGapMarkedClass

@[expose] public section
open Set Filter Topology Function Complex Bornology unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2300000

variable {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h){base:ι}{x y:ℝ}
    (U:HPOrdinaryPoint H base x)(V:HPOrdinaryPoint H base y)

structure CompletedGeneralHPPath (l r:ℂ) where
  ω:Path (x:ℂ) (y:ℂ)
  injectiveHP:Injective ω
  inHP:∀t∈Ioo (0:I) 1,ω t∈hpGeodesic x y
  fullHP:ω '' Ioo (0:I) 1=hpGeodesic x y
  γ:Path l r
  literal:∀t∈Ioo (0:I) 1,γ t=physicalHP (P base) (h base) (ω t)
  interior:∀t∈Ioo (0:I) 1,γ t∈Y
  injectiveInterior:InjOn γ (Ioo (0:I) 1)
  fullPhys:γ '' Ioo (0:I) 1=physicalHP (P base) (h base) '' hpGeodesic x y
  low₀:Tendsto (U.T'∘sl (h base)∘ω.extend) (𝓝[>] (0:ℝ)) (𝓝[S (h U.e)] (U.mark:ℂ))
  low₁:Tendsto (V.T'∘sl (h base)∘ω.extend) (𝓝[<] (1:ℝ)) (𝓝[S (h V.e)] (V.mark:ℂ))

theorem actual_AL_completed_general_HP_path (hY:IsBounded Y)
    (hxy:x≠y)(hi:InjOn (physicalHP (P base) (h base)) (hpGeodesic x y))
    {l r:ℂ}
    (hRad₀:Tendsto (fun t:ℝ=>P U.e ((U.mark:ℂ)+t*Complex.I)) (𝓝[>] 0) (𝓝 l))
    (hRad₁:Tendsto (fun t:ℝ=>P V.e ((V.mark:ℂ)+t*Complex.I)) (𝓝[>] 0) (𝓝 r)):
    Nonempty (CompletedGeneralHPPath H U V l r):=by
  obtain ⟨ω,hωI,hω,hωfull⟩:=actual_AL_oriented_HP_geodesic hxy
  obtain ⟨h₀,h₁⟩:=actual_AL_HP_path_end_filters ω hω
  have h₀':Tendsto ω.extend (𝓝[>] (0:ℝ)) (𝓝[upperHP] (x:ℂ)):=
    h₀.mono_right (nhdsWithin_mono _ (fun _ hz=>hz.1))
  have h₁':Tendsto ω.extend (𝓝[<] (1:ℝ)) (𝓝[upperHP] (y:ℂ)):=
    h₁.mono_right (nhdsWithin_mono _ (fun _ hz=>hz.1))
  let f:=physicalHP (P base) (h base)
  let g:=f∘ω.extend
  have hHP:MapsTo ω.extend (Ioo (0:ℝ) 1) upperHP:=by
    intro t ht;rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩];exact (hω _ ht).1
  have hgc:ContinuousOn g (Ioo (0:ℝ) 1):=
    (((H.af base).diff.comp (sl_diff _) (sl_maps (H.pos base))).continuousOn).comp
      ω.continuous_extend.continuousOn hHP
  have hp:= (actual_accessible_geodesic_landing H hY hxy U hRad₀).comp h₀
  have hq0:=actual_accessible_geodesic_landing H hY hxy.symm V hRad₁
  rw [hpGeodesic_symm y x] at hq0
  have hq:=hq0.comp h₁
  let γ:=Path.ofContinuousOnIoo one_pos hgc hp hq
  have he:∀t∈Ioo (0:I) 1,γ t=f (ω t):=by
    intro t ht
    have hE:=Path.ofContinuousOnIoo_apply_of_mem_Ioo (show (0:ℝ)<1 from one_pos) hgc hp hq ht
    simpa [γ,g,AffineMap.lineMap_apply_ring,Path.extend_apply _ t.property] using hE
  have hFull:γ '' Ioo (0:I) 1=f '' hpGeodesic x y:=by
    rw [←hωfull,image_image]
    exact image_congr he
  exact ⟨⟨ω,hωI,hω,hωfull,γ,he,fun t ht=>by rw [he t ht]; exact (H.af base).maps (sl_maps (H.pos base) (hω t ht).1),
    fun s hs t ht h=>hωI (hi (hω s hs) (hω t ht) ((he s hs).symm.trans (h.trans (he t ht)))),
    hFull,U.inverse_limit.comp h₀',V.inverse_limit.comp h₁'⟩⟩

end GeneralMultibrot.ActualALMeasuredSelection

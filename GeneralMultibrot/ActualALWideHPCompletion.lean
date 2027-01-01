/- Accessible picked ordinary points, both literal HP inverse
coordinates and the SAME oriented completed physical geodesic.
It is simple on the open parameter interval; two different ideal
ends need not land at distinct physical points.
Recovery source pending kernel check. -/
module
public import GeneralMultibrot.ActualALAllWideGeodesics
public import GeneralMultibrot.CanonicalActualLeafALEndpoints
public import GeneralMultibrot.CanonicalActualGapMarkedClass

@[expose] public section
open Set Filter Topology Function Complex Bornology unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2300000

/-- Genuine semicircle path in whichever of the two orientations
the original intrinsic class requested; parameter injectivity retained. -/
theorem actual_AL_oriented_HP_geodesic {x y:ℝ}(hxy:x≠y):
    ∃γ:Path (x:ℂ) (y:ℂ),Injective γ∧
      (∀t∈Ioo (0:I) 1,γ t∈hpGeodesic x y)∧γ '' Ioo (0:I) 1=hpGeodesic x y:=by
  rcases lt_or_gt_of_ne hxy with h|h
  · exact actual_hp_geodesic_path h
  · obtain ⟨γ,hI,hm,he⟩:=actual_hp_geodesic_path h
    rw [hpGeodesic_symm x y]
    have hSym(t:I)(ht:t∈Ioo (0:I) 1):unitInterval.symm t∈Ioo (0:I) 1:=by
      change 0<1-(t:ℝ)∧1-(t:ℝ)<1
      exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
    refine ⟨γ.symm,hI.comp unitInterval.symm_bijective.injective,fun t ht=>hm _ (hSym t ht),?_⟩
    ext z;constructor
    · rintro ⟨t,ht,rfl⟩
      exact hm _ (hSym t ht)
    · intro hz
      obtain ⟨t,ht,rfl⟩:=show z∈γ '' Ioo (0:I) 1 from he.symm ▸ hz
      exact ⟨unitInterval.symm t,hSym t ht,by simp⟩

theorem actual_AL_HP_path_end_filters {x y:ℝ}(ω:Path (x:ℂ) (y:ℂ))
    (hm:∀t∈Ioo (0:I) 1,ω t∈hpGeodesic x y):
    Tendsto ω.extend (𝓝[>] (0:ℝ)) (𝓝[hpGeodesic x y] (x:ℂ))∧
      Tendsto ω.extend (𝓝[<] (1:ℝ)) (𝓝[hpGeodesic x y] (y:ℂ)):=by
  have hm'(t:ℝ)(ht:t∈Ioo (0:ℝ) 1):ω.extend t∈hpGeodesic x y:=by
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact hm _ ht
  constructor
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_,(show ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),t∈Ioo 0 1 from Ioo_mem_nhdsGT one_pos).mono hm'⟩
    have h:=ω.continuous_extend.continuousAt (x:=(0:ℝ)).tendsto.mono_left
      (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    rwa [Path.extend_zero] at h
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_,(show ∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),t∈Ioo 0 1 from Ioo_mem_nhdsLT one_pos).mono hm'⟩
    have h:=ω.continuous_extend.continuousAt (x:=(1:ℝ)).tendsto.mono_left
      (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
    rwa [Path.extend_one] at h

variable {ι:Type*}{Y:Set ℂ}{K:ι→Set ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y (fun i=>𝓝ˢ (K i)) P h){base:ι}{x y:ℝ}
    (U:HPOrdinaryPoint H base x)(V:HPOrdinaryPoint H base y)

structure CompletedOrientedHPPath (l r:ℂ) where
  ω:Path (x:ℂ) (y:ℂ)
  injectiveHP:Injective ω
  inHP:∀t∈Ioo (0:I) 1,ω t∈hpGeodesic x y
  fullHP:ω '' Ioo (0:I) 1=hpGeodesic x y
  γ:Path l r
  literal:∀t∈Ioo (0:I) 1,γ t=physicalHP (P base) (h base) (ω t)
  interior:∀t∈Ioo (0:I) 1,γ t∈Y
  ends:l∈K U.e∧r∈K V.e
  injectiveInterior:InjOn γ (Ioo (0:I) 1)
  fullPhys:γ '' Ioo (0:I) 1=physicalHP (P base) (h base) '' hpGeodesic x y
  low₀:Tendsto (U.T'∘sl (h base)∘ω.extend) (𝓝[>] (0:ℝ)) (𝓝[S (h U.e)] (U.mark:ℂ))
  low₁:Tendsto (V.T'∘sl (h base)∘ω.extend) (𝓝[<] (1:ℝ)) (𝓝[S (h V.e)] (V.mark:ℂ))

theorem actual_AL_completed_oriented_HP_path (hY:IsBounded Y)(hK:∀i,IsCompact (K i))
    (hxy:x≠y)(hi:InjOn (physicalHP (P base) (h base)) (hpGeodesic x y))
    {l r:ℂ}
    (hRad₀:Tendsto (fun t:ℝ=>P U.e ((U.mark:ℂ)+(t:ℂ)*Complex.I)) (𝓝[>] 0) (𝓝 l))
    (hRad₁:Tendsto (fun t:ℝ=>P V.e ((V.mark:ℂ)+(t:ℂ)*Complex.I)) (𝓝[>] 0) (𝓝 r)):
    Nonempty (CompletedOrientedHPPath H U V l r):=by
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
  have hEnd₀:Tendsto g (𝓝[>] (0:ℝ)) (𝓝ˢ (K U.e)):=by
    intro O hO
    exact h₀'.eventually (U.physical_approach hO)
  have hEnd₁:Tendsto g (𝓝[<] (1:ℝ)) (𝓝ˢ (K V.e)):=by
    intro O hO
    exact h₁'.eventually (V.physical_approach hO)
  have hFull:γ '' Ioo (0:I) 1=f '' hpGeodesic x y:=by
    rw [←hωfull,image_image]
    exact image_congr he
  exact ⟨⟨ω,hωI,hω,hωfull,γ,he,fun t ht=>by rw [he t ht]; exact (H.af base).maps (sl_maps (H.pos base) (hω t ht).1),
    ⟨actual_compact_end_limit_mem (hK _) hp hEnd₀,actual_compact_end_limit_mem (hK _) hq hEnd₁⟩,
    fun s hs t ht h=>hωI (hi (hω s hs) (hω t ht) ((he s hs).symm.trans (h.trans (he t ht)))),
    hFull,U.inverse_limit.comp h₀',V.inverse_limit.comp h₁'⟩⟩

end GeneralMultibrot.ActualALMeasuredSelection

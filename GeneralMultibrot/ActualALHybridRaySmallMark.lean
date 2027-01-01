/- Actual hybrid comparison of two global marked ray accesses in a
particular little flower. Both genuine smaller ordinary access
limits are derived from the original physical landed arcs.
They agree by the finite-energy nested-exterior crosscut argument,
not from presumed local connectivity of either Julia set. -/
module
public import GeneralMultibrot.ActualALNestedAccessUnique
public import GeneralMultibrot.ActualALHybridCircleExtension
public import GeneralMultibrot.CanonicalLandedArcMark
@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ExteriorWinding (exterior)
open GeneralMultibrot.ActualALNestedAccessUnique GeneralMultibrot.ActualALHybridCircleExtension
noncomputable section
namespace GeneralMultibrot.ActualALHybridRaySmallMark
set_option maxHeartbeats 2200000

theorem actual_nested_physical_access_eq {K L:Set ℂ}{φ θ ψ ξ:ℂ→ℂ}
    (A:ExteriorPair K φ θ)(B:ExteriorPair L ψ ξ)(hLK:L⊆K)
    (hK:IsCompact K)(hL:IsCompact L)
    {γ η:ℝ→ℂ}(hγ:Continuous γ)(hη:Continuous η)
    (hγL:γ 0∈L)(hηL:η 0∈L)
    (hγout:∀t∈Ioc (0:ℝ) 1,γ t∈Kᶜ)(hηout:∀t∈Ioc (0:ℝ) 1,η t∈Kᶜ)
    {q:ℂ}(hq:‖q‖=1)
    (hγq:Tendsto (θ∘γ) (𝓝[>] 0) (𝓝 q))(hηq:Tendsto (θ∘η) (𝓝[>] 0) (𝓝 q)):
    ∃w:ℂ,‖w‖=1∧Tendsto (ξ∘γ) (𝓝[>] 0) (𝓝 w)∧Tendsto (ξ∘η) (𝓝[>] 0) (𝓝 w):=by
  obtain ⟨u,hu,hU,_⟩:=actual_landed_arc_direction B hL hγ hγL (fun t ht he=>hγout t ht (hLK he))
  obtain ⟨v,hv,hV,_⟩:=actual_landed_arc_direction B hL hη hηL (fun t ht he=>hηout t ht (hLK he))
  let α:ℝ→ℂ:=fun t=>θ (γ (min t 1))
  let β:ℝ→ℂ:=fun t=>θ (η (min t 1))
  have hm:∀t>0,min t 1∈Ioc (0:ℝ) 1:=fun t ht=>⟨lt_min ht one_pos,min_le_right _ _⟩
  have hα:ContinuousOn α (Ioi 0):=A.theta_diff.continuousOn.comp (hγ.comp (continuous_id.min continuous_const)).continuousOn
    (fun t ht=>hγout _ (hm t ht))
  have hβ:ContinuousOn β (Ioi 0):=A.theta_diff.continuousOn.comp (hη.comp (continuous_id.min continuous_const)).continuousOn
    (fun t ht=>hηout _ (hm t ht))
  have hαout:∀t>0,α t∈exterior:=fun t ht=>A.theta_maps (hγout _ (hm t ht))
  have hβout:∀t>0,β t∈exterior:=fun t ht=>A.theta_maps (hηout _ (hm t ht))
  have hEqγ:(θ∘γ)=ᶠ[𝓝[>] (0:ℝ)]α:=by
    filter_upwards [nhdsWithin_le_nhds (s:=Ioi (0:ℝ)) (gt_mem_nhds one_pos)] with t ht
    change θ (γ t)=θ (γ (min t 1));rw[min_eq_left ht.le]
  have hEqη:(θ∘η)=ᶠ[𝓝[>] (0:ℝ)]β:=by
    filter_upwards [nhdsWithin_le_nhds (s:=Ioi (0:ℝ)) (gt_mem_nhds one_pos)] with t ht
    change θ (η t)=θ (η (min t 1));rw[min_eq_left ht.le]
  have hΦγ:(ξ∘γ)=ᶠ[𝓝[>] (0:ℝ)]((ξ∘φ)∘α):=by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (s:=Ioi (0:ℝ)) (gt_mem_nhds one_pos)] with t ht ht1
    change ξ (γ t)=ξ (φ (θ (γ (min t 1))))
    rw[min_eq_left ht1.le,A.right _ (hγout t ⟨ht,ht1.le⟩)]
  have hΦη:(ξ∘η)=ᶠ[𝓝[>] (0:ℝ)]((ξ∘φ)∘β):=by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (s:=Ioi (0:ℝ)) (gt_mem_nhds one_pos)] with t ht ht1
    change ξ (η t)=ξ (φ (θ (η (min t 1))))
    rw[min_eq_left ht1.le,A.right _ (hηout t ⟨ht,ht1.le⟩)]
  have he:=actual_nested_continuum_access_unique A B hLK hq hα hβ hαout hβout
    (hγq.congr' hEqγ) (hηq.congr' hEqη) (hU.congr' hΦγ) (hV.congr' hΦη)
  exact ⟨u,hu,hU,he.symm▸hV⟩

theorem actual_hybrid_small_ray_phase {K L K₀ L₀:Set ℂ}{φ θ ψ ξ φ₀ θ₀ ψ₀ ξ₀:ℂ→ℂ}
    (A:ExteriorPair K φ θ)(B:ExteriorPair L ψ ξ)
    (A₀:ExteriorPair K₀ φ₀ θ₀)(B₀:ExteriorPair L₀ ψ₀ ξ₀)
    (hK₀:K₀⊆K)(hL₀:L₀⊆L)(hL:IsCompact L)(hL₀c:IsCompact L₀)
    {J:ℂ≃ₜℂ}(hJ:J '' K=L)(hJ₀:J '' K₀=L₀)
    (C:OrdinaryCircleTransport (ξ∘J∘φ) (θ∘J.symm∘ψ))
    (C₀:OrdinaryCircleTransport (ξ₀∘J∘φ₀) (θ₀∘J.symm∘ψ₀))
    {γ η:ℝ→ℂ}(hγ:Continuous γ)(hη:Continuous η)
    (hγ0:γ 0∈K₀)(hη0:η 0∈L₀)
    (hγout:∀t∈Ioc (0:ℝ) 1,γ t∈Kᶜ)(hηout:∀t∈Ioc (0:ℝ) 1,η t∈Lᶜ)
    {q w:ℂ}(hq:‖q‖=1)(hw:‖w‖=1)
    (hγq:Tendsto (θ∘γ) (𝓝[>] 0) (𝓝 q))
    (hγw:Tendsto (θ₀∘γ) (𝓝[>] 0) (𝓝 w))
    (hηq:Tendsto (ξ∘η) (𝓝[>] 0) (𝓝 (C.b q))):
    Tendsto (ξ₀∘η) (𝓝[>] 0) (𝓝 (C₀.b w)):=by
  have hJout:∀t∈Ioc (0:ℝ) 1,J (γ t)∈Lᶜ:=by
    intro t ht he
    obtain ⟨z,hz,hz'⟩:=hJ.symm ▸ he
    exact hγout t ht (J.injective hz' ▸ hz)
  have hJlim:Tendsto (ξ∘J∘γ) (𝓝[>] (0:ℝ)) (𝓝 (C.b q)):=by
    have hT:Tendsto (θ∘γ) (𝓝[>] (0:ℝ)) (𝓝[exterior] q):=tendsto_nhdsWithin_iff.mpr ⟨hγq,by
      filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht;exact A.theta_maps (hγout t ht)⟩
    apply ((C.lim q hq).comp hT).congr'
    filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
    change ξ (J (φ (θ (γ t))))=ξ (J (γ t))
    rw[A.right _ (hγout t ht)]
  have hq':‖C.b q‖=1:=mem_sphere_zero_iff_norm.mp (C.maps (mem_sphere_zero_iff_norm.mpr hq))
  obtain ⟨w',hw',hJsmall,hηsmall⟩:=actual_nested_physical_access_eq B B₀ hL₀ hL hL₀c
    (J.continuous.comp hγ) hη (hJ₀ ▸ mem_image_of_mem J hγ0) hη0 hJout hηout hq' hJlim hηq
  have hJs:Tendsto (ξ₀∘J∘γ) (𝓝[>] (0:ℝ)) (𝓝 (C₀.b w)):=by
    have hT:Tendsto (θ₀∘γ) (𝓝[>] (0:ℝ)) (𝓝[exterior] w):=tendsto_nhdsWithin_iff.mpr ⟨hγw,by
      filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
      exact A₀.theta_maps (fun he=>hγout t ht (hK₀ he))⟩
    apply ((C₀.lim w hw).comp hT).congr'
    filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
    change ξ₀ (J (φ₀ (θ₀ (γ t))))=ξ₀ (J (γ t))
    rw[A₀.right _ (fun he=>hγout t ht (hK₀ he))]
  exact (tendsto_nhds_unique hJsmall hJs) ▸ hηsmall

end GeneralMultibrot.ActualALHybridRaySmallMark

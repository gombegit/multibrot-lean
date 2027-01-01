/-
Private general-degree Multibrot. Converse of the actual ordinary
side-to-physical-petal marking: any completed physical access at a
noncusp point of a true occupied sector has its intrinsic phase on
precisely that entire circular side. Actual distinct landing points
exclude both cusp marks, without continuity of the exterior chart
on an arbitrary Julia boundary.
-/
module
public import GeneralMultibrot.CanonicalActualRayOrdinarySides
public import GeneralMultibrot.CanonicalLandedArcMark
public import GeneralMultibrot.CanonicalActualMarkRayCoverTransport

@[expose] public section
open Set Filter Topology Metric Complex Function
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ExteriorWinding (exterior)
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback
set_option maxHeartbeats 1800000

/-- Actual noncusp access in the true physical left sector belongs to
the full true left ordinary side. This works for arbitrary continuous
completed accesses, not just canonical radial representatives. -/
theorem actual_access_phase_of_physical_side {K : Set ℂ} {φ θ : ℂ→ℂ}
    (E : ExteriorPair K φ θ) (hK : IsCompact K)
    {r₁ r₂ γ : ℝ→ℂ} (hc₁ : Continuous r₁) (hc₂ : Continuous r₂) (hc : Continuous γ)
    (hO₁ : ∀ t∈Ioc 0 1,r₁ t∈Kᶜ) (hO₂ : ∀ t∈Ioc 0 1,r₂ t∈Kᶜ)
    (hO : ∀ t∈Ioc 0 1,γ t∈Kᶜ)
    (hne₁ : γ 0≠r₁ 0) (hne₂ : γ 0≠r₂ 0)
    {q₁ q₂ q : ℂ} (h1 : ‖q₁‖=1) (h2 : ‖q₂‖=1) (hq : ‖q‖=1)
    (hl₁ : Tendsto (θ∘r₁) (𝓝[>] (0:ℝ)) (𝓝 q₁))
    (hl₂ : Tendsto (θ∘r₂) (𝓝[>] (0:ℝ)) (𝓝 q₂))
    (hl : Tendsto (θ∘γ) (𝓝[>] (0:ℝ)) (𝓝 q))
    {S T U V : Set ℂ}
    (hST : S∪T=sphere (0:ℂ) 1\{q₁,q₂})
    (hU : IsOpen U) (hUV : Disjoint U V) (hγU : γ 0∈U)
    (hOther : ∀ w∈T,∀ z : ℝ→ℂ,Tendsto z (𝓝[>] 0) (𝓝 w)→
      (∀ᶠ t in 𝓝[>] (0:ℝ),z t∈exterior)→∀ᶠ t in 𝓝[>] (0:ℝ),φ (z t)∈V) :
    q∈S := by
  have hq₁ : q≠q₁ := actual_landed_arcs_distinct_direction E hc hc₁ hO hO₁ hq h1 hl hl₁ hne₁ hK
  have hq₂ : q≠q₂ := actual_landed_arcs_distinct_direction E hc hc₂ hO hO₂ hq h2 hl hl₂ hne₂ hK
  have hqST : q∈S∪T := hST.symm ▸
    (show q∈sphere (0:ℂ) 1\{q₁,q₂} from ⟨mem_sphere_zero_iff_norm.mpr hq,
      fun h=>h.elim hq₁ hq₂⟩)
  exact hqST.resolve_right fun hqT=>by
    have hExt : ∀ᶠ t : ℝ in 𝓝[>] 0,γ t∈Kᶜ := by
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
      exact hO t ⟨ht.1,ht.2.le⟩
    have hB := hOther q hqT (θ∘γ) hl (hExt.mono fun _ ht=>E.theta_maps ht)
    have hV : ∀ᶠ t : ℝ in 𝓝[>] 0,γ t∈V := by
      filter_upwards [hB,hExt] with t ht he
      simpa [Function.comp_apply,E.right _ he] using ht
    have hU' : ∀ᶠ t : ℝ in 𝓝[>] 0,γ t∈U :=
      (hc.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds |>.eventually (hU.mem_nhds hγU)
    obtain ⟨t,ht,ht'⟩ := (hU'.and hV).exists
    exact disjoint_left.mp hUV ht ht'

/-- Conversely a true physical right-sector access belongs to its
true ordinary right side. -/
theorem actual_access_phase_of_other_physical_side {K : Set ℂ} {φ θ : ℂ→ℂ}
    (E : ExteriorPair K φ θ) (hK : IsCompact K)
    {r₁ r₂ γ : ℝ→ℂ} (hc₁ : Continuous r₁) (hc₂ : Continuous r₂) (hc : Continuous γ)
    (hO₁ : ∀ t∈Ioc 0 1,r₁ t∈Kᶜ) (hO₂ : ∀ t∈Ioc 0 1,r₂ t∈Kᶜ)
    (hO : ∀ t∈Ioc 0 1,γ t∈Kᶜ) (hne₁ : γ 0≠r₁ 0) (hne₂ : γ 0≠r₂ 0)
    {q₁ q₂ q : ℂ} (h1 : ‖q₁‖=1) (h2 : ‖q₂‖=1) (hq : ‖q‖=1)
    (hl₁ : Tendsto (θ∘r₁) (𝓝[>] (0:ℝ)) (𝓝 q₁))
    (hl₂ : Tendsto (θ∘r₂) (𝓝[>] (0:ℝ)) (𝓝 q₂))
    (hl : Tendsto (θ∘γ) (𝓝[>] (0:ℝ)) (𝓝 q))
    {S T U V : Set ℂ} (hST : S∪T=sphere (0:ℂ) 1\{q₁,q₂})
    (hV : IsOpen V) (hUV : Disjoint U V) (hγV : γ 0∈V)
    (hOther : ∀ w∈S,∀ z : ℝ→ℂ,Tendsto z (𝓝[>] 0) (𝓝 w)→
      (∀ᶠ t in 𝓝[>] (0:ℝ),z t∈exterior)→∀ᶠ t in 𝓝[>] (0:ℝ),φ (z t)∈U) :
    q∈T :=
  actual_access_phase_of_physical_side E hK hc₁ hc₂ hc hO₁ hO₂ hO hne₁ hne₂
    h1 h2 hq hl₁ hl₂ hl (by rw [union_comm];exact hST) hV hUV.symm hγV hOther

end GeneralMultibrot.CanonicalFullContinuum

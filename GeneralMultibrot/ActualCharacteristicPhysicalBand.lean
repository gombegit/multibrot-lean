/- The closed angular band of actual rays, excluding height zero,
retains its two boundary rays. Affine narrowing and any literal
forward return are exact physical maps, not merely angular classes. -/
module
public import GeneralMultibrot.ActualPhaseAValueSectorReservoir
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualTubeSheetSelection
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2200000

def physicalRayBand {d:ℕ}(hd:2≤d)(c:ℂ)(H A B:ℝ):Set ℂ:=
  physicalStrip hd c '' (Ioo 0 H×ˢIcc A B)

theorem actual_physical_ray_band_preconnected {d:ℕ}(hd:2≤d){c:ℂ}
    (hc:c∈multibrotSet d)(H A B:ℝ):
    IsPreconnected (physicalRayBand hd c H A B):=
  (isPreconnected_Ioo.prod isPreconnected_Icc).image _
    ((continuousOn_physicalStrip hd hc).mono fun _ h=>h.1.1)

theorem actual_physical_ray_band_height {d:ℕ}(hd:2≤d){c:ℂ}
    (hc:c∈multibrotSet d){H A B:ℝ}:
    ∀z∈physicalRayBand hd c H A B,0<greenPotential d c z∧greenPotential d c z<H:=by
  rintro z ⟨⟨s,u⟩,⟨hs,hu⟩,rfl⟩
  rw[physicalStrip_green hd hc hs.1]
  exact hs

theorem actual_physical_ray_band_landing {d:ℕ}(hd:2≤d){c v:ℂ}
    {H A B θ:ℝ}(hH:0<H)(hθ:θ∈landingAngles d hd c v)(hθB:θ∈Icc A B):
    v∈closure (physicalRayBand hd c H A B):=by
  have hL:Tendsto (fun t=>physicalStrip hd c (t,θ)) (𝓝[>]0) (𝓝 v):=by
    simp only[physicalStrip_eq_angle_ray];exact hθ
  refine mem_closure_of_tendsto hL ?_
  filter_upwards[Ioo_mem_nhdsGT hH] with t ht
  exact ⟨(t,θ),⟨ht,hθB⟩,rfl⟩

theorem actual_physical_ray_band_iterate {d n:ℕ}(hd:2≤d){c:ℂ}
    (hc:c∈multibrotSet d){H A B:ℝ}:
    ((criticalIter d c)^[n]) '' physicalRayBand hd c H A B=
      physicalRayBand hd c ((d:ℝ)^n*H) ((d:ℝ)^n*A) ((d:ℝ)^n*B):=by
  have hD:0<(d:ℝ)^n:=by positivity
  ext z
  constructor
  · rintro ⟨w,⟨⟨s,u⟩,⟨hs,hu⟩,rfl⟩,rfl⟩
    refine ⟨((d:ℝ)^n*s,(d:ℝ)^n*u),⟨⟨mul_pos hD hs.1,mul_lt_mul_of_pos_left hs.2 hD⟩,
      ⟨mul_le_mul_of_nonneg_left hu.1 hD.le,mul_le_mul_of_nonneg_left hu.2 hD.le⟩⟩,?_⟩
    exact (physicalStrip_iterate hd hc hs.1 n).symm
  · rintro ⟨⟨s,u⟩,⟨hs,hu⟩,rfl⟩
    have hS:0<s/(d:ℝ)^n:=div_pos hs.1 hD
    refine ⟨physicalStrip hd c (s/(d:ℝ)^n,u/(d:ℝ)^n),⟨(s/(d:ℝ)^n,u/(d:ℝ)^n),⟨
      ⟨hS,(div_lt_iff₀ hD).2 (by simpa only[mul_comm H] using hs.2)⟩,⟨
      (le_div_iff₀ hD).2 (by simpa only[mul_comm A] using hu.1),
      (div_le_iff₀ hD).2 (by simpa only[mul_comm B] using hu.2)⟩⟩,rfl⟩,?_⟩
    rw[physicalStrip_iterate hd hc hS n]
    congr 1 <;> field_simp

theorem actual_physical_ray_band_in_closed_sector {d:ℕ}(hd:2≤d){c a:ℂ}(hc:c∈multibrotSet d)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hA:A∈landingAngles d hd c a)(hB:B∈landingAngles d hd c a)
    {H:ℝ}:
    physicalRayBand hd c H A B⊆inside hd c a A B∪cut hd c a A B:=by
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>]0) (𝓝 a):=by
    simp only[physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>]0) (𝓝 a):=by
    simp only[physicalStrip_eq_angle_ray];exact hB
  have hSide:=dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  rintro z ⟨⟨s,u⟩,⟨hs,hu⟩,rfl⟩
  change s∈Ioo 0 H at hs
  change u∈Icc A B at hu
  rcases hu.1.eq_or_lt with h|h
  · subst u
    exact Or.inr (Or.inl ⟨s,hs.1.le,by simp[completedRay,extendLanding,hs.1]⟩)
  rcases hu.2.eq_or_lt with h'|h'
  · subst u
    exact Or.inr (Or.inr ⟨s,hs.1.le,by simp[completedRay,extendLanding,hs.1]⟩)
  · exact Or.inl (hSide.2.2.2.2.1 ⟨(s,u),⟨hs.1,⟨h,h'⟩⟩,rfl⟩)

theorem actual_physical_ray_band_turn {d:ℕ}(hd:2≤d){c:ℂ}(H A B:ℝ)(k:ℤ):
    physicalRayBand hd c H (A+k) (B+k)=physicalRayBand hd c H A B:=by
  ext z
  constructor
  · rintro ⟨⟨s,u⟩,⟨hs,hu⟩,rfl⟩
    refine ⟨(s,u-k),⟨hs,⟨by linarith[hu.1],by linarith[hu.2]⟩⟩,?_⟩
    calc
      physicalStrip hd c (s,u-k)=physicalStrip hd c (s,u-k+k):=(physical_turn hd c s (u-k) k).symm
      _=physicalStrip hd c (s,u):=by congr 1;congr 1;ring
  · rintro ⟨⟨s,u⟩,⟨hs,hu⟩,rfl⟩
    refine ⟨(s,u+k),⟨hs,⟨by linarith[hu.1],by linarith[hu.2]⟩⟩,?_⟩
    exact physical_turn hd c s u k

theorem actual_physical_raw_band_return {d n:ℕ}(hd:2≤d){c a:ℂ}(hc:c∈multibrotSet d)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hA:A∈landingAngles d hd c a)(hB:B∈landingAngles d hd c a)
    {H U V:ℝ}{k:ℤ}(hU:(d:ℝ)^n*U=A+k)(hV:(d:ℝ)^n*V=B+k):
    MapsTo ((criticalIter d c)^[n]) (physicalRayBand hd c H U V)
      (inside hd c a A B∪cut hd c a A B):=by
  have h:((criticalIter d c)^[n]) '' physicalRayBand hd c H U V⊆inside hd c a A B∪cut hd c a A B:=by
    rw[actual_physical_ray_band_iterate hd hc,hU,hV,actual_physical_ray_band_turn hd _ A B k]
    exact actual_physical_ray_band_in_closed_sector hd hc hAB hB1 hA hB
  intro z hz
  exact h ⟨z,hz,rfl⟩

end GeneralMultibrot.ActualNormalizedFilledEnd

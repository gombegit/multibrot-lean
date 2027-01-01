/- A true physical child in a filled cap remains a compact full
nontrivial continuum in the normalized disk. The punctured-disk
connectedness is taken from the actual one-hole strip before
normalization, not from arbitrary compact-set image fullness. -/
module
public import GeneralMultibrot.ActualNormalizedFilledEnd
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.BoundedLocalBranches
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2100000

theorem actual_normalized_filled_child_topology {Y K T:Set ℂ}(A:FilledEnd Y K)
    {p:ℂ}(D:DiskCoordinates A.D p)(hTK:T⊆K)(hT:IsCompact T)(hTc:IsPreconnected T)
    (hTf:IsPreconnected Tᶜ)(hTn:T.Nontrivial):
    let Z:=D.ψ '' (A.H '' T)
    IsCompact Z∧IsPreconnected Z∧IsPreconnected Zᶜ∧Z.Nontrivial∧Z⊆ball (0:ℂ) 1:=by
  intro Z
  let U:=ball (0:ℂ) 1
  let B:=A.H '' T
  have hBD:B⊆A.D:=((image_mono hTK).trans A.HC.le).trans A.CD
  have hBc:IsCompact B:=hT.image A.H.continuous
  have hBcon:IsPreconnected B:=hTc.image _ A.H.continuous.continuousOn
  have hBfull:IsPreconnected Bᶜ:=by
    dsimp[B]
    rw [←A.H.image_compl]
    exact hTf.image _ A.H.continuous.continuousOn
  have hBn:B.Nontrivial:=by
    obtain ⟨x,hx,y,hy,hne⟩:=hTn
    exact ⟨A.H x,mem_image_of_mem _ hx,A.H y,mem_image_of_mem _ hy,fun he=>hne (A.H.injective he)⟩
  have hZc:IsCompact Z:=hBc.image_of_continuousOn (D.ψd.continuousOn.mono hBD)
  have hZcon:IsPreconnected Z:=hBcon.image _ (D.ψd.continuousOn.mono hBD)
  have hZn:Z.Nontrivial:=by
    obtain ⟨x,hx,y,hy,hne⟩:=hBn
    exact ⟨D.ψ x,mem_image_of_mem _ hx,D.ψ y,mem_image_of_mem _ hy,
      fun he=>hne (D.ψb.injOn (hBD hx) (hBD hy) he)⟩
  have hZU:Z⊆U:=(image_mono hBD).trans D.ψb.mapsTo.image_subset
  obtain ⟨R⟩:=actual_ring_coordinates_exists A.Dopen A.Dsimply A.Dbounded hBc hBcon hBfull hBn hBD
  have hApre:A.D\B=R.P '' S R.h:=by
    apply subset_antisymm ?_ R.chart.af.maps.image_subset
    intro z hz
    obtain ⟨w,hw,he⟩:=R.chart.af.surj _ hz
    exact ⟨w,hw,he⟩
  have hAconn:IsPreconnected (A.D\B):=by
    rw[hApre]
    exact (CanonicalStripAutomorphism.convex_S R.h).isPreconnected.image _ R.chart.af.diff.continuousOn
  have hImg:D.ψ '' (A.D\B)=U\Z:=by
    ext z;constructor
    · rintro ⟨w,hw,rfl⟩
      refine ⟨D.ψb.mapsTo hw.1,?_⟩
      rintro ⟨v,hv,he⟩
      exact hw.2 (D.ψb.injOn (hBD hv) hw.1 he ▸ hv)
    · rintro ⟨hz,hzB⟩
      obtain ⟨w,hw,he⟩:=D.ψb.surjOn hz
      exact ⟨w,⟨hw,fun h=>hzB ⟨w,h,he⟩⟩,he⟩
  have hRing:IsPreconnected (U\Z):=hImg ▸ hAconn.image _ (D.ψd.continuousOn.mono sdiff_subset)
  obtain ⟨x,hx,hMax⟩:=hZc.exists_isMaxOn hZn.nonempty continuous_norm.continuousOn
  have hx1:‖x‖<1:=mem_ball_zero_iff.1 (hZU hx)
  let r:ℝ:=(1+‖x‖)/2
  have hr:0<r:=by dsimp[r];positivity
  have hr1:r<1:=by dsimp[r];linarith
  have hZr:Z⊆ball (0:ℂ) r:=fun w hw=>mem_ball_zero_iff.2
    ((hMax hw).trans_lt (by dsimp[r];linarith))
  have hUnion:Zᶜ=(U\Z)∪(ball (0:ℂ) r)ᶜ:=by
    ext w
    constructor
    · intro hw
      by_cases hU:w∈U
      · exact Or.inl ⟨hU,hw⟩
      · exact Or.inr (fun h=>hU (ball_subset_ball hr1.le h))
    · rintro (h|h)
      · exact h.2
      · exact fun hw=>h (hZr hw)
  have hxR:(r:ℂ)∈(U\Z):=by
    refine ⟨mem_ball_zero_iff.2 (by simpa [Complex.norm_real,Real.norm_of_nonneg hr.le] using hr1),?_⟩
    intro h
    have H:=mem_ball_zero_iff.1 (hZr h)
    simpa [Complex.norm_real,Real.norm_of_nonneg hr.le] using H
  have hxO:(r:ℂ)∈(ball (0:ℂ) r)ᶜ:=by
    intro h
    have H:=mem_ball_zero_iff.1 h
    simpa [Complex.norm_real,Real.norm_of_nonneg hr.le] using H
  have hZfull:IsPreconnected Zᶜ:=by
    rw[hUnion]
    exact hRing.union _ hxR hxO (UnboundedShorten.compl_ball_preconnected hr)
  exact ⟨hZc,hZcon,hZfull,hZn,hZU⟩

end GeneralMultibrot.ActualNormalizedFilledEnd

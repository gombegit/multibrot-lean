/- The actual filled annulus chart gives exactly the original physical
height after Riemann normalization. Its compact cap then has both
uniform size bounds, not merely bounds in an unrelated model. -/
module
public import GeneralMultibrot.ActualCompleteStripHeightUniqueness
public import GeneralMultibrot.ActualFilledCapSize
public import GeneralMultibrot.ActualFilledEndDataCore
public import GeneralMultibrot.UnboundedShortenClosedLoop
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.AnnularTurnLift GeneralMultibrot.AnnularCollarCover
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.BoundedLocalBranches
open GeneralMultibrot.ActualCompleteStripHeightUniqueness
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2000000

theorem actual_ring_height_of_round_chart {D K:Set ℂ}
    (A:RingCoordinates D K)(hD:IsOpen D)(hK:IsCompact K)
    {h:ℝ}(hh:0<h){J:ℂ→ℂ}(hJd:DifferentiableOn ℂ J (roundAnnulus h))
    (hJb:BijOn J (roundAnnulus h) (D\K)):
    A.h=h:=by
  obtain ⟨Q,Qcov,Qs,Qf,_⟩:=A.vertical_view hD hK
  have hJne:∀w∈roundAnnulus h,deriv J w≠0:=
    fun w hw=>ProperExterior.deriv_ne_zero_of_injOn (roundAnnulus_open h) hJd hJb.injOn hw
  obtain ⟨B,hBf⟩:=strip_cover_of_conformal_annulus hh hJd hJne hJb
  have hBs:∀y∈D\K,∃z∈verticalStrip h,(J∘annularExp) z=y:=by
    intro y hy
    obtain ⟨w,hw,rfl⟩:=hJb.surjOn hy
    rw [←annularExp_image] at hw
    obtain ⟨z,hz,rfl⟩:=hw
    exact ⟨z,hz,rfl⟩
  exact actual_complete_strip_height_eq Qcov B Qs hBs Qf hBf

/-- Normalization of the true cap in the genuine filled end
using the specified cap point as the normalized origin. -/
theorem actual_normalized_filled_end {Y K:Set ℂ}(A:FilledEnd Y K)
    (hKc:IsPreconnected K)(hKn:K.Nontrivial){p:ℂ}(hp:p∈A.C)
    (D:DiskCoordinates A.D p):
    ∃ B:RingCoordinates (ball (0:ℂ) 1) (D.ψ '' A.C),
      B.h=A.h ∧ IsCompact (D.ψ '' A.C) ∧ IsPreconnected (D.ψ '' A.C) ∧
      (D.ψ '' A.C).Nontrivial ∧ D.ψ '' A.C⊆ball (0:ℂ) 1 ∧ (0:ℂ)∈D.ψ '' A.C:=by
  let C:=D.ψ '' A.C
  let U:=ball (0:ℂ) 1
  have hCc:IsCompact C:=A.Ccompact.image_of_continuousOn (D.ψd.continuousOn.mono A.CD)
  have hACc:IsPreconnected A.C:=by
    rw [←A.HC]
    exact hKc.image _ A.H.continuous.continuousOn
  have hCconn:IsPreconnected C:=hACc.image _ (D.ψd.continuousOn.mono A.CD)
  have hACn:A.C.Nontrivial:=by
    rw [←A.HC]
    obtain ⟨x,hx,y,hy,hne⟩:=hKn
    exact ⟨A.H x,mem_image_of_mem _ hx,A.H y,mem_image_of_mem _ hy,
      fun he=>hne (A.H.injective he)⟩
  have hCn:C.Nontrivial:=by
    obtain ⟨x,hx,y,hy,hne⟩:=hACn
    exact ⟨D.ψ x,mem_image_of_mem _ hx,D.ψ y,mem_image_of_mem _ hy,
      fun he=>hne (D.ψb.injOn (A.CD hx) (A.CD hy) he)⟩
  have hCU:C⊆U:=by rintro _ ⟨z,hz,rfl⟩; exact D.ψb.mapsTo (A.CD hz)
  have h0:(0:ℂ)∈C:=⟨p,hp,D.ψ0⟩
  have hψRing:BijOn D.ψ (A.D\A.C) (U\C):=by
    refine ⟨?_,D.ψb.injOn.mono sdiff_subset,?_⟩
    · intro z hz
      exact ⟨D.ψb.mapsTo hz.1,fun h=>by
        obtain ⟨w,hw,he⟩:=h
        have hzw:=D.ψb.injOn hz.1 (A.CD hw) he.symm
        exact hz.2 (hzw.symm ▸ hw)⟩
    · intro z hz
      obtain ⟨w,hw,hwe⟩:=D.ψb.surjOn hz.1
      exact ⟨w,⟨hw,fun h=>hz.2 ⟨w,h,hwe⟩⟩,hwe⟩
  let J:=D.ψ∘A.J
  have hJd:DifferentiableOn ℂ J (roundAnnulus A.h):=
    D.ψd.comp A.Jdiff (A.Jbij.mapsTo.mono_right sdiff_subset)
  have hJb:BijOn J (roundAnnulus A.h) (U\C):=hψRing.comp A.Jbij
  have hhh:0<A.h:=A.U.af.h_pos
  have hAnn:IsPreconnected (roundAnnulus A.h):=by
    rw [←annularExp_image]
    exact (strip_convex A.h).isPreconnected.image _ (by unfold annularExp;fun_prop)
  have hRing:IsPreconnected (U\C):=by
    rw [←hJb.image_eq]
    exact hAnn.image _ hJd.continuousOn
  obtain ⟨x,hx,hmax⟩:=hCc.exists_isMaxOn ⟨0,h0⟩ continuous_norm.continuousOn
  have hRlt:‖x‖<1:=mem_ball_zero_iff.1 (hCU hx)
  let r:ℝ:=(1+‖x‖)/2
  have hr:0<r:=by dsimp[r];positivity
  have hr1:r<1:=by dsimp[r];linarith
  have hCr:C⊆ball (0:ℂ) r:=by
    intro w hw
    apply mem_ball_zero_iff.2
    exact (hmax hw).trans_lt (by dsimp[r];linarith)
  have hUnion:Cᶜ=(U\C)∪(ball (0:ℂ) r)ᶜ:=by
    ext w
    constructor
    · intro hw
      by_cases hU:w∈U
      · exact Or.inl ⟨hU,hw⟩
      · exact Or.inr (fun h=>hU (ball_subset_ball hr1.le h))
    · rintro (h|h)
      · exact h.2
      · exact fun hw=>h (hCr hw)
  have hxR:(r:ℂ)∈(U\C):=by
    refine ⟨mem_ball_zero_iff.2 (by simpa [Complex.norm_real,Real.norm_of_nonneg hr.le] using hr1),?_⟩
    intro h
    have H:=mem_ball_zero_iff.1 (hCr h)
    simpa [Complex.norm_real,Real.norm_of_nonneg hr.le] using H
  have hxO:(r:ℂ)∈(ball (0:ℂ) r)ᶜ:=by
    intro h
    have H:=mem_ball_zero_iff.1 h
    simpa [Complex.norm_real,Real.norm_of_nonneg hr.le] using H
  have hCf:IsPreconnected Cᶜ:=by
    rw [hUnion]
    exact hRing.union _ hxR hxO (UnboundedShorten.compl_ball_preconnected hr)
  obtain ⟨B⟩:=actual_ring_coordinates_exists (U:=U) isOpen_ball
    ((convex_ball (0:ℂ) 1).isSimplyConnected ⟨0,mem_ball_self one_pos⟩)
    isBounded_ball hCc hCconn hCf hCn hCU
  exact ⟨B,actual_ring_height_of_round_chart B isOpen_ball hCc hhh hJd hJb,hCc,hCconn,hCn,hCU,h0⟩

end GeneralMultibrot.ActualNormalizedFilledEnd

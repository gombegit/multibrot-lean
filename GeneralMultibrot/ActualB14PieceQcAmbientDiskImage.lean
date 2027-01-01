/-  A global ambient correction preserving a marked circle also
preserves its actual bounded disk and exterior. This follows from
filled hull and does not identify a region by its winding vector. -/
module
public import GeneralMultibrot.ActualAKLSLocalNetworkGlobalQC
public import GeneralMultibrot.ActualB13LiteralAnnularPie
public import GeneralMultibrot.TauCeti.Analysis.Normed.Module.FilledHull
@[expose] public section
noncomputable section
open Set Metric Complex Topology Function
open TauCeti GeneralMultibrot.ActualAKLSLocalNetworkGlobalQC
open GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualB14PieceQc

/-- Preservation of the entire closed disk and open disk is forced
by the actual physical marked rim and plane homeomorphism. -/
theorem actual_ambient_marked_disk_image (H A B:ℂ≃ₜℂ){s:ℝ}(hs:0≤s)
    (h:∀w,‖w‖=s→H (A.symm w)=B.symm w):
    H '' {z:ℂ|‖A z‖≤s}={z:ℂ|‖B z‖≤s}∧
    H '' {z:ℂ|‖A z‖<s}={z:ℂ|‖B z‖<s}:=by
  have hS:H '' (A.symm '' sphere (0:ℂ) s)=B.symm '' sphere (0:ℂ) s:=by
    ext z
    constructor
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
      rw[h w (mem_sphere_zero_iff_norm.1 hw)]
      exact mem_image_of_mem _ hw
    · rintro ⟨w,hw,rfl⟩
      exact ⟨A.symm w,mem_image_of_mem _ hw,h w (mem_sphere_zero_iff_norm.1 hw)⟩
  have heA:{z:ℂ|‖A z‖≤s}=A.symm '' closedBall 0 s:=by
    ext z;rw[←A.symm.preimage_symm];exact mem_closedBall_zero_iff.symm
  have heB:{z:ℂ|‖B z‖≤s}=B.symm '' closedBall 0 s:=by
    ext z;rw[←B.symm.preimage_symm];exact mem_closedBall_zero_iff.symm
  have heAc:{z:ℂ|‖A z‖<s}=A.symm '' ball 0 s:=by
    ext z;rw[←A.symm.preimage_symm];exact mem_ball_zero_iff.symm
  have heBc:{z:ℂ|‖B z‖<s}=B.symm '' ball 0 s:=by
    ext z;rw[←B.symm.preimage_symm];exact mem_ball_zero_iff.symm
  have hClosed:H '' (A.symm '' closedBall 0 s)=B.symm '' closedBall 0 s:=by
    rw[←filledHull_sphere _ hs,actual_homeomorph_image_filledHull,
      actual_homeomorph_image_filledHull,hS,←actual_homeomorph_image_filledHull,filledHull_sphere _ hs]
  refine ⟨by rwa[heA,heB],?_⟩
  rw[heAc,heBc]
  have hInt:=congrArg interior hClosed
  rw[←H.image_interior,←A.symm.image_interior,←B.symm.image_interior,interior_closedBall' _ _] at hInt
  exact hInt

/-- The inverted outer collar gives the same actual unit rim
constraint as the un-inverted physical outer chart. -/
theorem actual_outer_rim_from_collared_ambient (H A A':ℂ≃ₜℂ)
    (h:∀w:ℂ,‖w‖=1→H (A.symm w⁻¹)=A'.symm w⁻¹):
    ∀w:ℂ,‖w‖=1→H (A.symm w)=A'.symm w:=by
  intro w hw
  have he:=h w⁻¹ (by rw[norm_inv,hw,inv_one])
  simpa only[inv_inv] using he

end GeneralMultibrot.ActualB14PieceQc

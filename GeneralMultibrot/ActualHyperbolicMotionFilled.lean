/- Exact physical filled Julia/Fatou component transport by the true
hyperbolic motion that fixes every external Böttcher coordinate. -/
module
public import GeneralMultibrot.ActualHyperbolicCycleRayMotion
public import GeneralMultibrot.FatouComponentCover
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualLogRayDepth GeneralMultibrot.FatouComponentCover
namespace GeneralMultibrot.ActualOrbitHighRayMotion
set_option maxHeartbeats 1500000

/-- Every actual exterior point is an actual positive-height ray
coordinate, and every such coordinate is exterior. -/
theorem actual_positive_log_ray_census {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d):
    (logRay d hd c '' {ζ:ℂ|0<ζ.re})=(filledJuliaSet d c)ᶜ:=by
  have hG:greenPotential d c 0=0:=greenPotential_zero_of_mem hd hc
  ext z
  constructor
  · rintro ⟨ζ,hζ,rfl⟩ hn
    have he:=logRay_potential hd (by rwa [hG]:greenPotential d c 0<ζ.re)
    rw [greenPotential_zero_of_mem_filled hd hn] at he
    exact (show 0<ζ.re from hζ).ne he
  · intro hz
    have hGp:0<greenPotential d c z:=by
      have hn:greenPotential d c z≠0:=fun h=>hz ((mem_filledJuliaSet_iff_green hd).2 h)
      exact lt_of_le_of_ne (greenPotential_nonneg d hd c z) (Ne.symm hn)
    have hDom:(c,z)∈dynamicalDomain d:=by change greenPotential d c 0<greenPotential d c z; rwa [hG]
    have hNorm:‖globalPhi d hd c z‖=Real.exp (greenPotential d c z):=(globalChart d hd).phi_norm _ hDom
    have hNonzero:globalPhi d hd c z≠0:=norm_pos_iff.1 (by rw [hNorm];positivity)
    let ζ:=log (globalPhi d hd c z)
    have hζ:0<ζ.re:=by dsimp [ζ];rw [Complex.log_re,hNorm,Real.log_exp];exact hGp
    refine ⟨ζ,hζ,?_⟩
    unfold logRay
    dsimp [ζ]
    rw [Complex.exp_log hNonzero]
    exact (globalChart d hd).chi_phi _ hDom

/-- The actual motion maps the complete filled set and its Fatou
components exactly, not only a collection of marked periodic rays. -/
theorem actual_exterior_preserving_motion_filled {d:ℕ}(hd:2≤d){c c':ℂ}
    (hc:c∈multibrotSet d)(hc':c'∈multibrotSet d)(H:ℂ≃ₜℂ)
    (hRay:∀ζ:ℂ,0<ζ.re→H (logRay d hd c ζ)=logRay d hd c' ζ):
    H '' filledJuliaSet d c=filledJuliaSet d c' ∧
      ∀a∈interior (filledJuliaSet d c),
        H '' fatouComponent d c a=fatouComponent d c' (H a):=by
  have hExt:H '' (filledJuliaSet d c)ᶜ=(filledJuliaSet d c')ᶜ:=by
    rw [←actual_positive_log_ray_census hd hc,←actual_positive_log_ray_census hd hc',←image_comp]
    exact image_congr (fun ζ hζ=>hRay ζ hζ)
  have hFill:H '' filledJuliaSet d c=filledJuliaSet d c':=by
    ext x;constructor
    · rintro ⟨z,hz,rfl⟩
      by_contra h
      have hh:H z∈H '' (filledJuliaSet d c)ᶜ:=by rw [hExt];exact h
      obtain ⟨w,hw,hwe⟩:=hh
      exact hw ((H.injective hwe).symm ▸ hz)
    · intro hx
      let z:=H.symm x
      have hz:z∈filledJuliaSet d c:=by
        by_contra h
        have he:H z∈(filledJuliaSet d c')ᶜ:=hExt ▸ mem_image_of_mem H h
        exact he (H.apply_symm_apply x ▸ hx)
      exact ⟨z,hz,H.apply_symm_apply x⟩
  refine ⟨hFill,?_⟩
  intro a ha
  have he:=H.image_connectedComponentIn ha
  rw [H.image_interior,hFill] at he
  exact he

end GeneralMultibrot.ActualOrbitHighRayMotion

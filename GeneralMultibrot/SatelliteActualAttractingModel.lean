/- SPDX-License-Identifier: Apache-2.0
True degree-d normalized half-plane return chart of an arbitrary
nonzero attracting multiplier phase. Transport the verified
critical-value basin Blaschke map through the actual conformal
first-return prefix to the critical phase; no boundary map assumed. -/
module
public import GeneralMultibrot.SatelliteNormalizedHalfPlaneModel
public import GeneralMultibrot.AttractingBasinImmediate

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.SatelliteTwoCoords GeneralMultibrot.SatelliteNormalizedHalfPlaneModel
open GeneralMultibrot.SatelliteComplexDiskNormalization GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.CenterBasinChart GeneralMultibrot.ActualBasinBlaschke
open GeneralMultibrot.AttractingBasinImmediate GeneralMultibrot.ActualFirstReturnLifting
open GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.SatelliteActualAttractingModel
noncomputable section
set_option maxHeartbeats 2200000
open scoped Classical

lemma width_from_half_holo {t : ℝ} (ht : 0≤t) (ht' : t<1) : DifferentiableOn ℂ (fromHalfPlane t) Hp := by
  unfold fromHalfPlane
  apply DifferentiableOn.neg
  exact chi_diff.comp (show DifferentiableOn ℂ (fun z:ℂ=>(scaleWidth t:ℂ)*z) Hp by fun_prop)
    (fun z hz=>by change 0<((scaleWidth t:ℂ)*z).im;simpa [mul_im] using mul_pos (scaleWidth_pos ht ht') hz)

/-- Exact physical conformal root-coordinate family on the attracting
side with multiplier ξρ. Here p is the actual minimal return period
of the critical-value Fatou component. The model is not a limiting
surrogate, and the physical chart is anchored exactly at the critical
point 0. -/
theorem actual_attracting_halfplane_model {d p : ℕ} (hd : 2≤d) (hp : 0<p)
    {c a ξ : ℂ} {ρ : ℝ} (hc : c∈interior (filledJuliaSet d c))
    (hPer : (criticalIter d c)^[p] '' fatouComponent d c c=fatouComponent d c c)
    (hMin : ∀ j:ℕ,0<j→j<p→(criticalIter d c)^[j] '' fatouComponent d c c≠fatouComponent d c c)
    (ha : a∈fatouComponent d c c) (hfix : (criticalIter d c)^[p] a=a)
    (hξ : ‖ξ‖=1) (hρ : 0<ρ) (hρ' : ρ<1) (hμ : cycleMultiplier d c a p=ξ*(ρ:ℂ))
    (G : BasinDisc (fatouComponent d c c) a) :
    ∃ t>0,t<1 ∧ (1-t^(2*d))*ρ=(d:ℝ)*t^(d-1)*(1-t^2) ∧ ∃ Φ : ℂ→ℂ,
      Conf Φ (fatouComponent d c 0) ∧ Φ I=0 ∧
      ∀ z∈Hp,(criticalIter d c)^[p] (Φ z)=Φ (normalizedReturn d ξ t z) := by
  let V := fatouComponent d c c
  let U := fatouComponent d c 0
  let F := (criticalIter d c)^[p]
  let A := (criticalIter d c)^[p-1]
  let B := G.φ∘F∘G.ψ
  have hV : IsOpen V := fatouComponent_isOpen d c c
  obtain ⟨h0,hA,J,hJ,hJm,hJL,hJR⟩ := criticalValue_firstReturn_prefix hd hc hp hPer hMin
  have hFm : MapsTo F V V := by
    intro y hy;change F y∈fatouComponent d c c;rw [←hPer];exact mem_image_of_mem F hy
  have hBh : DifferentiableOn ℂ B (ball 0 1) := G.normφ.differentiableOn.comp
    ((iterate_holo d c p).differentiableOn.comp G.ψholo (mapsTo_univ _ _)) (hFm.comp G.ψbij.mapsTo)
  have hB0 : B 0=0 := by change G.φ (F (G.ψ 0))=0;rw [G.ψ0,show F a=a from hfix,G.normφ.map_base]
  have hBd : deriv B 0=ξ*(ρ:ℂ) := by
    rw [show deriv B 0=deriv F a from chart_multiplier hV G (iterate_holo d c p).differentiableOn hfix,
      show deriv F a=cycleMultiplier d c a p from deriv_iterate_eq_cycleMultiplier _ _ _ _,hμ]
  obtain ⟨u,v,χ,hu,hv,hχ,_,huCrit,hV',hEq⟩ := actual_return_blaschke hd hc hp hPer hMin ha hfix G
  have hEq' : ∀ z∈ball (0:ℂ) 1,B z=m (-v) (χ*(m u z)^d) := hEq
  have hRel (z : ℂ) (hz : z∈ball (0:ℂ) 1) : m v (B z)=χ*(m u z)^d := by
    have hW : χ*(m u z)^d∈ball (0:ℂ) 1 := by
      rw [mem_ball_zero_iff,norm_mul,hχ,one_mul,norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp (m_maps hu hz)) (by omega)
    have hnv : ‖-v‖<1 := by simpa
    rw [hEq' z hz,show m v (m (-v) (χ*(m u z)^d))=χ*(m u z)^d by simpa using m_inv hnv hW]
  obtain ⟨η,hη,hu0,hUeq,hVeq,hχeq,hMult⟩ := critical_mark_phase hd hu hv hχ hξ hV' hBh hB0 hRel hρ hBd
  let t := ‖u‖
  let Ψ : ℂ→ℂ := fun z=>G.ψ (η*fromHalfPlane t z)
  let Φ : ℂ→ℂ := A∘Ψ
  have hRot : MapsTo (fun z:ℂ=>η*z) (ball 0 1) (ball 0 1) := by
    intro z hz;rw [mem_ball_zero_iff,norm_mul,hη,one_mul];exact mem_ball_zero_iff.mp hz
  have hW := width_from_half_maps hu0.le hu
  have hΨm : MapsTo Ψ Hp V := G.ψbij.mapsTo.comp (hRot.comp hW)
  have hΨi : InjOn Ψ Hp := G.ψbij.injOn.comp
    ((show Function.Injective (fun z:ℂ=>η*z) from fun x y h=>mul_left_cancel₀ (norm_pos_iff.mp (hη.symm ▸ one_pos)) h).injOn.comp
      (fun x hx y hy h=>by rw [←width_to_from hu0.le hu hx,h,width_to_from hu0.le hu hy]) hW) (hRot.comp hW)
  have hΨd : DifferentiableOn ℂ Ψ Hp := G.ψholo.comp ((show DifferentiableOn ℂ (fun z:ℂ=>η*z) (ball 0 1) by fun_prop).comp
    (width_from_half_holo hu0.le hu) hW) (hRot.comp hW)
  have hΦd : DifferentiableOn ℂ Φ Hp := (iterate_holo d c (p-1)).differentiableOn.comp hΨd (mapsTo_univ _ _)
  have hΦi : InjOn Φ Hp := hA.injOn.comp hΨi hΨm
  have hΦm : MapsTo Φ Hp U := hA.mapsTo.comp hΨm
  have hΦImg : Φ '' Hp=U := by
    apply Subset.antisymm (image_subset_iff.mpr hΦm)
    intro y hy
    obtain ⟨x,hx,hxy⟩ := hA.surjOn hy
    obtain ⟨w,hw,hwx⟩ := G.ψbij.surjOn hx
    let w' := w/η
    have hw' : w'∈ball (0:ℂ) 1 := by rw [mem_ball_zero_iff,show w'=w/η from rfl,norm_div,hη,div_one];exact mem_ball_zero_iff.mp hw
    let z := toHalfPlane t w'
    have hz : z∈Hp := width_to_half_maps hu0.le hu hw'
    refine ⟨z,hz,?_⟩
    change A (G.ψ (η*fromHalfPlane t (toHalfPlane t w')))=y
    rw [width_from_to hu0.le hu hw']
    have he : η*w'=w := by dsimp [w'];rw [mul_div_cancel₀ _ (norm_pos_iff.mp (hη.symm ▸ one_pos))]
    rw [he,hwx];exact hxy
  have hΦI : Φ I=0 := by
    change A (G.ψ (η*fromHalfPlane t I))=0
    rw [fromHalfPlane_I hu0.le,←hUeq]
    exact huCrit
  have hRet : ∀ z∈Hp,F (Φ z)=Φ (normalizedReturn d ξ t z) := by
    intro z hz
    have hBW : η*fromHalfPlane t z∈ball (0:ℂ) 1 := hRot (hW hz)
    have hRotEq := phase_return_conjugacy hη hξ hUeq hVeq hχeq hEq' _ (hW hz)
    have hFW : ξ*complexDiskReturn d t (fromHalfPlane t z)∈ball (0:ℂ) 1 := by
      rw [mem_ball_zero_iff,norm_mul,hξ,one_mul]
      exact mem_ball_zero_iff.mp (complexDiskReturn_maps (by omega) hu0.le hu (hW hz))
    have hFG : F (G.ψ (η*fromHalfPlane t z))=G.ψ (B (η*fromHalfPlane t z)) :=
      (G.inv.2 (hFm (G.ψbij.mapsTo hBW))).symm
    change F (A (G.ψ (η*fromHalfPlane t z)))=A (G.ψ (η*fromHalfPlane t (normalizedReturn d ξ t z)))
    have hComm (w:ℂ) : F (A w)=A (F w) := by
      dsimp [F,A];rw [←Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply]
    rw [hComm,hFG,hRotEq]
    unfold normalizedReturn
    rw [width_from_to hu0.le hu hFW]
    congr 1
    congr 1
    ring
  exact ⟨t,hu0,hu,hMult,Φ,⟨hΦd,hΦi,hΦImg⟩,hΦI,hRet⟩

end
end GeneralMultibrot.SatelliteActualAttractingModel

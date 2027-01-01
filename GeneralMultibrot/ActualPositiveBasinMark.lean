/- Physical marked boundary fixed point of the true positive-multiplier
attracting immediate basin, with its explicit near-neutral bound. -/
module
public import GeneralMultibrot.BasinCriticalRadius
public import GeneralMultibrot.InvariantRadialMarkLanding
public import GeneralMultibrot.LevinUniqueCycle

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterBasinChart GeneralMultibrot.ActualBasinBlaschke
open GeneralMultibrot.AttractingBasinImmediate GeneralMultibrot.BasinBlaschkeReal
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.CriticalFatouSheet
open GeneralMultibrot.BasinCriticalRadius GeneralMultibrot.InvariantRadialMarkLanding
open GeneralMultibrot.UnboundedReturnModel GeneralMultibrot.NearNeutralFixedMark
open GeneralMultibrot.BoundaryMarkMultiplier GeneralMultibrot.LittleCycleDynamics
namespace GeneralMultibrot.ActualPositiveBasinMark
set_option maxHeartbeats 1000000

lemma returnMap_continuousOn_negative {d:ℕ} (hd:0<d) {r:ℝ} (hr:0≤r) (hr':r<1) :
    ContinuousOn (returnMap d r) (Icc (-1) 0) := by
  have hm (x:ℝ) (hx:x∈Icc (-1:ℝ) 0) : 0≤mobius r x ∧ mobius r x≤1 := by
    have hden : 0<1-r*x := by nlinarith [mul_nonpos_of_nonneg_of_nonpos hr hx.2]
    unfold mobius
    refine ⟨div_nonneg (by linarith [hx.2]) hden.le,(div_le_one hden).2 ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr hr'.le) (show 0≤1+x by linarith [hx.1])]
  have hc : ContinuousOn (mobius r) (Icc (-1) 0) := by
    unfold mobius
    exact (show ContinuousOn (fun x:ℝ=>r-x) (Icc (-1) 0) by fun_prop).div
      (by fun_prop) (fun x hx=>by have hh:=mul_nonpos_of_nonneg_of_nonpos hr hx.2;linarith)
  have hp : ContinuousOn (fun x:ℝ=>(mobius r x)^d) (Icc (-1) 0) := hc.pow d
  unfold returnMap mobius
  change ContinuousOn (fun x:ℝ=>(r^d-(mobius r x)^d)/(1-r^d*(mobius r x)^d)) (Icc (-1) 0)
  have hden (x:ℝ) (hx:x∈Icc (-1:ℝ) 0) :
      1-r^d*(mobius r x)^d≠0 := by
    have hx' := hm x hx
    have hlt := critical_power_lt_one hd hr hr'
    have hpow : (mobius r x)^d≤1 := pow_le_one₀ hx'.1 hx'.2
    have hle := mul_le_of_le_one_right (pow_nonneg hr d) hpow
    linarith
  exact (continuousOn_const.sub hp).div (continuousOn_const.sub (continuousOn_const.mul hp)) hden

/-- The actual center of mass of the critical return is unnecessary:
we use the genuine unique ramification coordinate u and its opposite
unit radial direction. The resulting physical fixed mark is outside
the basin, and can be followed to a neutral multiplier limit. -/
theorem actual_positive_return_boundary_mark {d p:ℕ} (hd:2≤d) {c a:ℂ}
    (hc:c∈interior (filledJuliaSet d c))
    (hp:0<p)
    (hU:(criticalIter d c)^[p] '' fatouComponent d c c=fatouComponent d c c)
    (hmin:∀ j:ℕ,0<j→j<p→
      (criticalIter d c)^[j] '' fatouComponent d c c≠fatouComponent d c c)
    (ha:a∈fatouComponent d c c) (hfix:(criticalIter d c)^[p] a=a)
    {t:ℝ} (ht:0<t) (ht':t<1)
    (hμ:cycleMultiplier d c a p=(t:ℂ))
    (G:BasinDisc (fatouComponent d c c) a) :
    ∃ u η z:ℂ, 0<‖u‖ ∧ ‖u‖<1 ∧ ‖η‖=1 ∧
      u=η*(‖u‖:ℂ) ∧ (criticalIter d c)^[p-1] (G.ψ u)=0 ∧
      t=criticalMultiplier d ‖u‖ ∧
      z∈frontier (fatouComponent d c c) ∧
      (criticalIter d c)^[p] z=z ∧
      1<‖cycleMultiplier d c z p‖ ∧
      ‖cycleMultiplier d c z p‖≤(boundarySlope d ‖u‖)^5 ∧
      Tendsto (fun x:ℝ=>G.ψ (η*(x:ℂ))) (𝓝[>] (-1)) (𝓝 z) := by
  let U := fatouComponent d c c
  let F := (criticalIter d c)^[p]
  let B := G.φ∘F∘G.ψ
  have hUo : IsOpen U := fatouComponent_isOpen d c c
  have hF : MapsTo F U U := by
    intro z hz
    have he := mem_image_of_mem F hz
    rwa [show F '' U=U from hU] at he
  have hBh : DifferentiableOn ℂ B (ball 0 1) := G.normφ.differentiableOn.comp
    ((iterate_holo d c p).differentiableOn.comp G.ψholo (mapsTo_univ _ _)) (hF.comp G.ψbij.mapsTo)
  have hBm : MapsTo B (ball 0 1) (ball 0 1) := G.normφ.mapsTo.comp (hF.comp G.ψbij.mapsTo)
  have hB0 : B 0=0 := by change G.φ (F (G.ψ 0))=0;rw [G.ψ0,show F a=a from hfix,G.normφ.map_base]
  have hBd : deriv B 0=(t:ℂ) := by
    rw [show deriv B 0=deriv F a from chart_multiplier hUo G (iterate_holo d c p).differentiableOn hfix,
      show deriv F a=cycleMultiplier d c a p from deriv_iterate_eq_cycleMultiplier _ _ _ _,hμ]
  obtain ⟨u,v,χ,hu,hv,hχ,hvc,huCrit,hV,hEq⟩ :=
    actual_return_blaschke hd hc hp hU hmin ha hfix G
  have hEq' : ∀ z∈ball (0:ℂ) 1,B z=m (-v) (χ*(m u z)^d) := hEq
  have hRel (w:ℂ) (hw:w∈ball 0 1) : m v (B w)=χ*(m u w)^d := by
    have hW : χ*(m u w)^d∈ball (0:ℂ) 1 := by
      rw [mem_ball_zero_iff,norm_mul,hχ,one_mul,norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp (m_maps hu hw)) (by omega)
    have hnv : ‖-v‖<1 := by simpa
    rw [hEq' w hw,show m v (m (-v) (χ*(m u w)^d))=χ*(m u w)^d by
      simpa using m_inv hnv hW]
  obtain ⟨η,hη,hu0,hUeq,hVeq,hχeq⟩ := critical_mark_direction hd hu hv hχ hV hBh hB0 hRel ht hBd
  have hMultNorm := blaschke_multiplier_norm hd hu hv hχ hV hBh hB0 hRel
  rw [hBd,norm_real,Real.norm_of_nonneg ht.le] at hMultNorm
  have htEq := criticalMultiplier_eq hd hu0.le hu hMultNorm
  have hReal := real_return_conjugacy hd hu hv hη hUeq hVeq hχeq hEq'
  let f := fun z:ℂ=>G.ψ (η*z)
  have hrot : MapsTo (fun z:ℂ=>η*z) (ball 0 1) (ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff,norm_mul,hη,one_mul]
    exact mem_ball_zero_iff.mp hz
  have hfh : DifferentiableOn ℂ f (ball 0 1) := G.ψholo.comp (by fun_prop) hrot
  have hfi : InjOn f (ball 0 1) := G.ψbij.injOn.comp
    (fun x hx y hy he=>mul_left_cancel₀ (norm_pos_iff.mp (hη.symm ▸ one_pos)) he) hrot
  have hfm : MapsTo f (ball 0 1) (filledJuliaSet d c) := fun z hz=>
    interior_subset (connectedComponentIn_subset _ _ (G.ψbij.mapsTo (hrot hz)))
  have hConj (x:ℝ) (hx:x∈Ioo (-1:ℝ) 0) : F (f (x:ℂ))=f (returnMap d ‖u‖ x:ℂ) := by
    have hxB : (x:ℂ)∈ball 0 1 := by
      rw [mem_ball_zero_iff,norm_real,Real.norm_of_nonpos hx.2.le]
      linarith [hx.1]
    have he := hReal x hx
    change F (G.ψ (η*(x:ℂ)))=G.ψ (η*(returnMap d ‖u‖ x:ℂ))
    rw [←he]
    exact (G.inv.2 (hF (G.ψbij.mapsTo (hrot hxB)))).symm
  have hSlope := boundarySlope_gt_one hd hu0.le hu
  obtain ⟨z,hzFix,hzOut,hzLim⟩ := radial_mark_lands hd hp hfh hfi hfm
    (returnMap_negative_one (by omega) hu0.le hu)
    (returnMap_hasDerivAt_negative_one (by omega) hu0.le hu) (zero_lt_one.trans hSlope) hConj
  have hUB : f '' ball (0:ℂ) 1=U := by
    apply subset_antisymm
    · exact image_subset_iff.mpr (G.ψbij.mapsTo.comp hrot)
    · intro w hw
      obtain ⟨v,hv,rfl⟩ := G.ψbij.surjOn hw
      have hηne : η≠0 := norm_pos_iff.mp (hη.symm ▸ one_pos)
      refine ⟨v/η,?_,?_⟩
      · rw [mem_ball_zero_iff,norm_div,hη,div_one];exact mem_ball_zero_iff.mp hv
      · change G.ψ (η*(v/η))=G.ψ v
        congr 1
        exact mul_div_cancel₀ _ hηne
  have hzU : z∉U := fun h=>hzOut (hUB.symm ▸ h)
  have hzCl : z∈closure U := by
    apply mem_closure_of_tendsto hzLim
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (show (-1:ℝ)<0 by norm_num))] with x hx hx'
    have hxB : (x:ℂ)∈ball 0 1 := by
      rw [mem_ball_zero_iff,norm_real,Real.norm_of_nonpos hx'.le];linarith [show -1<x from hx]
    exact G.ψbij.mapsTo (hrot hxB)
  have hzFr : z∈frontier U := by rw [frontier,hUo.interior_eq];exact ⟨hzCl,hzU⟩
  have hzNotInt : z∉interior (filledJuliaSet d c) := by
    have hcl : closure U⊆U∪(interior (filledJuliaSet d c))ᶜ := by
      simpa [U,fatouComponent] using CutTopology.closure_comp (X:=ℂ) isOpen_interior.isClosed_compl c
    exact (hcl hzCl).resolve_left hzU
  have hRep : 1<‖cycleMultiplier d c z p‖ := by
    by_contra! hBad
    rcases lt_or_eq_of_le hBad with hAt | hNeutral
    · exact hzNotInt (ActualPeriodicParameterLanding.attracting_point_interior_filled hd ⟨hp,hzFix⟩ hAt)
    · exact attracting_excludes_neutral hd ⟨p,a,⟨hp,hfix⟩,by rw [hμ,norm_real,Real.norm_of_nonneg ht.le];exact ht'⟩
        ⟨p,z,⟨hp,hzFix⟩,hNeutral⟩
  have hBound := boundary_physical_multiplier_le hfh hfi hzOut hzLim hzFix
    (hasDerivAt_orbitPoint d c z p) (returnMap_continuousOn_negative (by omega) hu0.le hu)
    (returnMap_negative_one (by omega) hu0.le hu) (returnMap_hasDerivAt_negative_one (by omega) hu0.le hu) hSlope hConj
  exact ⟨u,η,z,hu0,hu,hη,hUeq,huCrit,htEq,hzFr,hzFix,hRep,hBound,hzLim⟩

end GeneralMultibrot.ActualPositiveBasinMark

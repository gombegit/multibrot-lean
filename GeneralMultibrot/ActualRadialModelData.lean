/- Exact model and physical mark for prescribed actual normalized
critical coordinate, ensuring coherent choices along a parameter path. -/
module
public import GeneralMultibrot.ContinuousRadialMarkPath

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterBasinChart GeneralMultibrot.ActualBasinBlaschke
open GeneralMultibrot.AttractingBasinImmediate GeneralMultibrot.BasinBlaschkeReal
open GeneralMultibrot.ActualPositiveBasinMark GeneralMultibrot.BasinCriticalRadius
open GeneralMultibrot.RadialMarkStability GeneralMultibrot.UnboundedReturnModel
open GeneralMultibrot.NearNeutralFixedMark GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.ActualFirstReturnLifting
namespace GeneralMultibrot.ActualRadialModelData
set_option maxHeartbeats 1000000

/-- The unique critical point of the physical first return has a
unique actual disk coordinate in the chosen normalization. -/
theorem critical_coordinate_unique {d p:ℕ} (hd:2≤d) {c a:ℂ}
    (hc:c∈interior (filledJuliaSet d c)) (hp:0<p)
    (hU:(criticalIter d c)^[p] '' fatouComponent d c c=fatouComponent d c c)
    (hmin:∀ j:ℕ,0<j→j<p→
      (criticalIter d c)^[j] '' fatouComponent d c c≠fatouComponent d c c)
    (G:BasinDisc (fatouComponent d c c) a)
    {u u':ℂ} (hu:‖u‖<1) (hu':‖u'‖<1)
    (hCrit:(criticalIter d c)^[p-1] (G.ψ u)=0)
    (hCrit':(criticalIter d c)^[p-1] (G.ψ u')=0) : u=u' := by
  obtain ⟨_,hA,_⟩ := criticalValue_firstReturn_prefix hd hc hp hU hmin
  have h1 := mem_ball_zero_iff.mpr hu
  have h2 := mem_ball_zero_iff.mpr hu'
  exact G.ψbij.injOn h1 h2 (hA.injOn (G.ψbij.mapsTo h1) (G.ψbij.mapsTo h2) (hCrit.trans hCrit'.symm))

/-- Positive-multiplier boundary mark for the already chosen unique
critical coordinate u. This avoids an unrelated selection at each t. -/
theorem selected_positive_return_boundary_mark {d p:ℕ} (hd:2≤d) {c a:ℂ}
    (hc:c∈interior (filledJuliaSet d c))
    (hp:0<p)
    (hU:(criticalIter d c)^[p] '' fatouComponent d c c=fatouComponent d c c)
    (hmin:∀ j:ℕ,0<j→j<p→
      (criticalIter d c)^[j] '' fatouComponent d c c≠fatouComponent d c c)
    (ha:a∈fatouComponent d c c) (hfix:(criticalIter d c)^[p] a=a)
    {t:ℝ} (ht:0<t) (ht':t<1)
    (hμ:cycleMultiplier d c a p=(t:ℂ))
    (G:BasinDisc (fatouComponent d c c) a)
    {u:ℂ} (hu:‖u‖<1) (hCrit:(criticalIter d c)^[p-1] (G.ψ u)=0) :
    0<‖u‖ ∧ t=criticalMultiplier d ‖u‖ ∧
    ∃ z:ℂ,z∈frontier (fatouComponent d c c) ∧
      (criticalIter d c)^[p] z=z ∧
      1<‖cycleMultiplier d c z p‖ ∧
      ‖cycleMultiplier d c z p‖≤(boundarySlope d ‖u‖)^5 ∧
      Tendsto (fun x:ℝ=>G.ψ ((u/(‖u‖:ℂ))*(x:ℂ))) (𝓝[>] (-1)) (𝓝 z) := by
  obtain ⟨u',η,z,hu0',hu',hη,hUeq,hCrit',htEq,hzFr,hzFix,hRep,hBound,hLim⟩ :=
    actual_positive_return_boundary_mark hd hc hp hU hmin ha hfix ht ht' hμ G
  have hue := critical_coordinate_unique hd hc hp hU hmin G hu hu' hCrit hCrit'
  subst u'
  have hηEq : u/(‖u‖:ℂ)=η := by
    exact (div_eq_iff (by exact_mod_cast hu0'.ne')).mpr hUeq
  exact ⟨hu0',htEq,z,hzFr,hzFix,hRep,hBound,by simpa [hηEq] using hLim⟩

/-- Exact conjugacy and strict advance for any compatible unit direction
in the actual normalized return. Includes the superattracting center
case r=0 once the chosen direction is one of its fixed marks. -/
theorem actual_real_radius_conjugacy {d p:ℕ} (hd:2≤d) {c a:ℂ}
    (hU:(criticalIter d c)^[p] '' fatouComponent d c c=fatouComponent d c c)
    (hfix:(criticalIter d c)^[p] a=a)
    (hμ:‖cycleMultiplier d c a p‖<1)
    (G:BasinDisc (fatouComponent d c c) a) {u v χ η:ℂ}
    (hu:‖u‖<1) (hv:‖v‖<1) (hη:‖η‖=1)
    (hUeq:u=η*(‖u‖:ℂ)) (hVeq:v=η*(‖u‖^d:ℝ)) (hχeq:χ*(-η)^d= -η)
    (hEq:∀ z∈ball (0:ℂ) 1,
      G.φ ((criticalIter d c)^[p] (G.ψ z))=m (-v) (χ*(m u z)^d)) :
    ∀ x∈Ioo (-1:ℝ) 0,x<returnMap d ‖u‖ x ∧
      (criticalIter d c)^[p] (G.ψ (η*(x:ℂ)))=
        G.ψ (η*(returnMap d ‖u‖ x:ℂ)) := by
  let U := fatouComponent d c c
  let F := (criticalIter d c)^[p]
  let B := G.φ∘F∘G.ψ
  have hUo : IsOpen U := fatouComponent_isOpen d c c
  have hF : MapsTo F U U := by
    intro z hz;have h:=mem_image_of_mem F hz;rwa [show F '' U=U from hU] at h
  have hBh : DifferentiableOn ℂ B (ball 0 1) := G.normφ.differentiableOn.comp
    ((iterate_holo d c p).differentiableOn.comp G.ψholo (mapsTo_univ _ _)) (hF.comp G.ψbij.mapsTo)
  have hBm : MapsTo B (ball 0 1) (ball 0 1) := G.normφ.mapsTo.comp (hF.comp G.ψbij.mapsTo)
  have hB0 : B 0=0 := by change G.φ (F (G.ψ 0))=0;rw [G.ψ0,show F a=a from hfix,G.normφ.map_base]
  have hBd : ‖deriv B 0‖<1 := by
    rw [show deriv B 0=deriv F a from chart_multiplier hUo G (iterate_holo d c p).differentiableOn hfix,
      show deriv F a=cycleMultiplier d c a p from deriv_iterate_eq_cycleMultiplier _ _ _ _]
    exact hμ
  have hReal := real_return_conjugacy hd hu hv hη hUeq hVeq hχeq hEq
  intro x hx
  refine ⟨real_radius_moves_forward hη hBh hBm hB0 hBd hReal x hx,?_⟩
  have hxB : η*(x:ℂ)∈ball 0 1 := by
    rw [mem_ball_zero_iff,norm_mul,hη,one_mul,norm_real,Real.norm_of_nonpos hx.2.le]
    linarith [hx.1]
  change F (G.ψ (η*(x:ℂ)))=G.ψ (η*(returnMap d ‖u‖ x:ℂ))
  rw [←hReal x hx]
  exact (G.inv.2 (hF (G.ψbij.mapsTo hxB))).symm

/-- Positive real multiplier automatically chooses the compatible
radial direction from a prescribed actual Blaschke factorization. -/
theorem actual_positive_factor_direction {d p:ℕ} (hd:2≤d) {c a:ℂ}
    (hU:(criticalIter d c)^[p] '' fatouComponent d c c=fatouComponent d c c)
    (hfix:(criticalIter d c)^[p] a=a) {t:ℝ} (ht:0<t)
    (hμ:cycleMultiplier d c a p=(t:ℂ))
    (G:BasinDisc (fatouComponent d c c) a) {u v χ:ℂ}
    (hu:‖u‖<1) (hv:‖v‖<1) (hχ:‖χ‖=1) (hV:-v=χ*(-u)^d)
    (hEq:∀ z∈ball (0:ℂ) 1,
      G.φ ((criticalIter d c)^[p] (G.ψ z))=m (-v) (χ*(m u z)^d)) :
    let η := u/(‖u‖:ℂ)
    0<‖u‖ ∧ ‖η‖=1 ∧ u=η*(‖u‖:ℂ) ∧ v=η*(‖u‖^d:ℝ) ∧ χ*(-η)^d= -η := by
  let U := fatouComponent d c c
  let F := (criticalIter d c)^[p]
  let B := G.φ∘F∘G.ψ
  have hUo : IsOpen U := fatouComponent_isOpen d c c
  have hF : MapsTo F U U := by
    intro z hz;have h:=mem_image_of_mem F hz;rwa [show F '' U=U from hU] at h
  have hBh : DifferentiableOn ℂ B (ball 0 1) := G.normφ.differentiableOn.comp
    ((iterate_holo d c p).differentiableOn.comp G.ψholo (mapsTo_univ _ _)) (hF.comp G.ψbij.mapsTo)
  have hBm : MapsTo B (ball 0 1) (ball 0 1) := G.normφ.mapsTo.comp (hF.comp G.ψbij.mapsTo)
  have hB0 : B 0=0 := by change G.φ (F (G.ψ 0))=0;rw [G.ψ0,show F a=a from hfix,G.normφ.map_base]
  have hBd : deriv B 0=(t:ℂ) := by
    rw [show deriv B 0=deriv F a from chart_multiplier hUo G (iterate_holo d c p).differentiableOn hfix,
      show deriv F a=cycleMultiplier d c a p from deriv_iterate_eq_cycleMultiplier _ _ _ _,hμ]
  have hEq' : ∀ z∈ball (0:ℂ) 1,B z=m (-v) (χ*(m u z)^d) := hEq
  have hRel (w:ℂ) (hw:w∈ball 0 1) : m v (B w)=χ*(m u w)^d := by
    have hW : χ*(m u w)^d∈ball (0:ℂ) 1 := by
      rw [mem_ball_zero_iff,norm_mul,hχ,one_mul,norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp (m_maps hu hw)) (by omega)
    have hnv : ‖-v‖<1 := by simpa
    rw [hEq' w hw,show m v (m (-v) (χ*(m u w)^d))=χ*(m u w)^d by
      simpa using m_inv hnv hW]
  obtain ⟨η,hη,hu0,hUeq,hVeq,hχeq⟩ := critical_mark_direction hd hu hv hχ hV hBh hB0 hRel ht hBd
  have he : u/(‖u‖:ℂ)=η := (div_eq_iff (by exact_mod_cast hu0.ne')).mpr hUeq
  dsimp only
  rw [he]
  exact ⟨hu0,hη,hUeq,hVeq,hχeq⟩

end GeneralMultibrot.ActualRadialModelData

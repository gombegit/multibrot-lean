/-
Private GeneralMultibrot research development.
Exact setwise pullback of full physical old stars. Includes strictly
preperiodic preimage vertices. The equipotential cutoff divides by d
exactly and no preimage boundary arm is dropped.
-/
module
public import GeneralMultibrot.ActualOldStarCells
public import GeneralMultibrot.ActualOrbitPortraitUnlink

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.RayPullbackLanding
open GeneralMultibrot.ActualMarkedRayCuts GeneralMultibrot.ActualMarkedRaySheet
open GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualOldStarPullback
set_option maxHeartbeats 2000000

theorem one_step_phase_lands {d : ℕ} (hd : 2≤d) {c x u : ℂ}
    (hc : c∈multibrotSet d) (hu : u∈phases d hd c x) :
    u^d∈phases d hd c (criticalIter d c x) := by
  refine ⟨by simp [norm_pow,hu.1],?_⟩
  simpa only [pow_one,orbitPoint,Function.iterate_one] using image_ray_lands hd (globalChart d hd) hc hu.1 1 hu.2

theorem all_prevertices_have_ray {d : ℕ} (hd : 2≤d) {c x y : ℂ} (hc : c∈multibrotSet d)
    (hy : y≠c) (hxy : criticalIter d c x=y) (hP : (phases d hd c y).Nonempty) :
    (phases d hd c x).Nonempty := by
  obtain ⟨v,hv⟩ := hP
  have hw : y∉criticalValueSet d c 1 := by
    apply not_mem_criticalValueSet_iff.2
    intro j hj hj1;have : j=1 := by omega
    subst j;simpa [criticalOrbit,criticalIter,show d≠0 by omega] using hy
  obtain ⟨e,he⟩ := exact_iterate_landing_preimages hd (globalChart d hd) hc hv.1 1 hw hv.2
  let w : {z : ℂ // (criticalIter d c)^[1] z=y} := ⟨x,by simpa using hxy⟩
  let u := e.symm w
  have huz : (e u:ℂ)=x := congrArg Subtype.val (e.apply_symm_apply w)
  have hu : ‖(u:ℂ)‖=1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (pow_ne_zero 1 (by omega : d≠0))).1
    rw [←norm_pow,u.2,hv.1,one_pow]
  exact ⟨u,hu,huz ▸ he u⟩

theorem exact_one_step_old_cut {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {X : Set ℂ}
    (hX : ∀ y∈X,(phases d hd c y).Nonempty)
    (hcX : c∉X) :
    (criticalIter d c) ⁻¹' oldCuts d hd c X =
      oldCuts d hd c ((criticalIter d c) ⁻¹' X) := by
  ext z;constructor
  · intro hz
    change criticalIter d c z∈oldCuts d hd c X at hz
    obtain ⟨y,hy,hzS⟩ := mem_iUnion₂.1 hz
    obtain ⟨v,hv,hzr⟩ := mem_iUnion₂.1 hzS
    rcases hzr with hzy|⟨t,ht,he⟩
    · have hP := all_prevertices_have_ray hd hc (fun h=>hcX (h ▸ hy)) hzy ⟨v,hv⟩
      exact mem_iUnion₂.2 ⟨z,by change criticalIter d c z∈X;rw [hzy];exact hy,star_center_mem hP⟩
    · have hdR : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
      have hG := congrArg (greenPotential d c) he
      change greenPotential d c (rayPt (chi d hd) c v t)=greenPotential d c (criticalIter d c z) at hG
      rw [ray_green hd (globalChart d hd) hc hv.1 ht,greenPotential_step d hd] at hG
      have hzG : 0<greenPotential d c z := by
        by_contra! h
        linarith [mul_nonpos_of_nonneg_of_nonpos hdR.le h,show 0<t from ht]
      obtain ⟨p,hp,hs,hpz⟩ := physicalStrip_onto hd hc hzG
      let u := phaseAngle p.2
      have hu : ‖u‖=1 := norm_phaseAngle _
      have hzr' : rayPt (chi d hd) c u p.1=z := by
        rw [←physicalStrip_eq_angle_ray];exact hpz
      have hEq : rayPt (chi d hd) c (u^d) ((d:ℝ)*p.1)=rayPt (chi d hd) c v t := by
        rw [←map_ray hd (globalChart d hd) hc hu hp,hzr'];exact he.symm
      have htp : (d:ℝ)*p.1=t := by rw [hs];exact hG.symm
      rw [htp] at hEq
      have heφ := congrArg (globalPhi d hd c) hEq
      rw [ray_phi hd (globalChart d hd) hc (by simp [norm_pow,hu]) ht,
        ray_phi hd (globalChart d hd) hc hv.1 ht] at heφ
      have huv : u^d=v := mul_left_cancel₀ (ofReal_ne_zero.2 (Real.exp_pos _).ne') heφ
      obtain ⟨x,hxy,_,hLu⟩ := ray_landing_pullback hd (globalChart d hd) hc hu (by rw [huv];exact hv.2)
      refine mem_iUnion₂.2 ⟨x,by change criticalIter d c x∈X;rw [hxy];exact hy,mem_iUnion₂.2 ⟨u,⟨hu,hLu⟩,Or.inr ⟨p.1,hp,hzr'⟩⟩⟩
  · intro hz
    obtain ⟨x,hx,hzS⟩ := mem_iUnion₂.1 hz
    obtain ⟨u,hu,hzr⟩ := mem_iUnion₂.1 hzS
    refine mem_iUnion₂.2 ⟨criticalIter d c x,hx,mem_iUnion₂.2
      ⟨u^d,one_step_phase_lands hd hc hu,?_⟩⟩
    rcases hzr with h|⟨t,ht,rfl⟩
    · exact Or.inl (congrArg (criticalIter d c) h)
    · exact Or.inr ⟨(d:ℝ)*t,mul_pos (by exact_mod_cast (show 0<d by omega)) ht,(map_ray hd (globalChart d hd) hc hu.1 ht).symm⟩

/-- Exact physical inverse marked cells are components of the pullback
old-ray system, with the genuine Green radius reduced by d. -/
theorem exact_one_step_truncated_cuts {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {X : Set ℂ}
    (hX : ∀ y∈X,(phases d hd c y).Nonempty) (hcX : c∉X) (H : ℝ) :
    (criticalIter d c) ⁻¹' truncatedCuts d hd c X H =
      truncatedCuts d hd c ((criticalIter d c) ⁻¹' X) (H/(d:ℝ)) := by
  rw [truncatedCuts,preimage_union,exact_one_step_old_cut hd hc hX hcX]
  have he : (criticalIter d c) ⁻¹' outer d c H=outer d c (H/(d:ℝ)) := by
    ext z
    change H≤greenPotential d c (criticalIter d c z) ↔ H/(d:ℝ)≤greenPotential d c z
    rw [greenPotential_step d hd,div_le_iff₀ (by exact_mod_cast (show 0<d by omega)),mul_comm]
  rw [he]
  rfl

end GeneralMultibrot.ActualOldStarPullback

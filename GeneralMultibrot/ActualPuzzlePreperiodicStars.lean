/-
The true depth-n complete exterior ray graph based at a repelling
fixed portrait is the union of the complete full stars at every
actual preimage of that fixed point. Every such star has exactly the
same finite ray count, via regular iterate inverse marking, not
periodicity of the preimage itself.
-/
module
public import GeneralMultibrot.ActualPuzzlePullbackRecurrence
public import GeneralMultibrot.ActualOldStarMarks

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualExactPreimageRayPhase
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.RayPullbackLanding
namespace GeneralMultibrot.ActualPuzzlePreperiodicStars
set_option maxHeartbeats 2200000

/-- Every actual preimage of a fixed dividing mark is regular for its
return to that fixed mark, at an injective infinite critical orbit. -/
theorem actual_preimage_fixed_mark_regular {d n:ℕ} (hd:2≤d) {c x y:ℂ}
    (hc:c∈RepellingInfinite d) (hx:orbitPoint d c x 1=x) (hy:orbitPoint d c y n=x):
    cycleMultiplier d c y n≠0:=by
  have hper:orbitPoint d c (orbitPoint d c y n) 1=orbitPoint d c y n:=by rw [hy,hx]
  have hmiss:=preperiodic_orbit_misses_critical hc one_pos hper
  intro h
  obtain ⟨i,hi,he⟩:=(cycleMultiplier_eq_zero_iff hd _ _ _).1 h
  exact hmiss i he

/-- Exact bijection of the entire full actual ray star at a regular
preimage onto the complete actual initial fixed portrait, using the
true d^n-th power on phases. This covers strictly preperiodic marks. -/
theorem actual_preimage_full_phases_equiv {d n:ℕ} (hd:2≤d) {c x y:ℂ}
    (hc:c∈RepellingInfinite d) (hx:orbitPoint d c x 1=x) (hy:orbitPoint d c y n=x):
    ∃ e:phases d hd c y ≃ phases d hd c x,∀u:phases d hd c y,(e u:ℂ)=(u:ℂ)^(d^n):=by
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  let X:=phases d hd c y
  let Y:=phases d hd c x
  have hμ:=actual_preimage_fixed_mark_regular hd hc hx hy
  let e:X→Y:=fun u=>⟨(u:ℂ)^(d^n),by
    refine ⟨by simp [norm_pow,u.2.1],?_⟩
    have he:=image_ray_lands hd (globalChart d hd) hc.1 u.2.1 n u.2.2
    rwa [hy] at he⟩
  have hI:Injective e:=by
    intro u v he
    exact Subtype.ext (landing_power_injective hd (globalChart d hd) hc.1 hμ u.2.1 v.2.1 u.2.2 v.2.2 (congrArg Subtype.val he))
  have hS:Surjective e:=by
    intro v
    obtain ⟨θ,hθ⟩:=exists_real_angle v.2.1
    have hl:θ∈landingAngles d hd c x:=by change Tendsto (rayPt χ c (phaseAngle θ)) (𝓝[>] 0) (𝓝 x);rw [hθ];exact v.2.2
    obtain ⟨α,hα,hP⟩:=iterate_preimage_of_landing_ray_exact_phase hd hc.1 hl hy
    refine ⟨⟨phaseAngle α,norm_phaseAngle α,hα⟩,Subtype.ext ?_⟩
    exact hP.trans hθ
  exact ⟨Equiv.ofBijective e ⟨hI,hS⟩,fun u=>rfl⟩

/-- Therefore every true preimage mark has the same finite nonzero
number of actual landed rays as the initial fixed mark. -/
theorem actual_preimage_full_phases_finite_card {d n:ℕ} (hd:2≤d) {c x y:ℂ}
    (hc:c∈RepellingInfinite d) (hx:orbitPoint d c x 1=x) (hy:orbitPoint d c y n=x)
    (hFin:(phases d hd c x).Finite) (hNe:(phases d hd c x).Nonempty):
    (phases d hd c y).Finite∧(phases d hd c y).Nonempty∧
      Nat.card (phases d hd c y)=Nat.card (phases d hd c x):=by
  obtain ⟨e,he⟩:=actual_preimage_full_phases_equiv hd hc hx hy
  haveI:Finite (phases d hd c x):=hFin.to_subtype
  obtain ⟨u,hu⟩:=hNe
  exact ⟨finite_coe_iff.mp (Finite.of_equiv _ e.symm),⟨(e.symm ⟨u,hu⟩:ℂ),(e.symm ⟨u,hu⟩).2⟩,Nat.card_congr e⟩

/-- Complete exterior depth-n graph is exactly the union of true full
stars at the genuine polynomial preimages of the fixed base mark. -/
theorem actual_pulled_portrait_cut_eq_stars {d:ℕ} (hd:2≤d) {c x:ℂ}
    (hc:c∈multibrotSet d) (n:ℕ):
    completeRaySet hd c (pulledPhases d n (actualLandedPhases d hd c x))=
      oldCuts d hd c {y|orbitPoint d c y n=x}:=by
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  ext z
  constructor
  · rintro ⟨u,hu,⟨t,ht,he⟩|hL⟩
    · obtain ⟨y,hy,_,hyl⟩:=ray_landing_pullback_iterate hd (globalChart d hd) hc hu.1 n hu.2.2
      exact mem_iUnion₂.2 ⟨y,hy,mem_iUnion₂.2 ⟨u,⟨hu.1,hyl⟩,Or.inr ⟨t,ht,he⟩⟩⟩
    · have he:=tendsto_nhds_unique (image_ray_lands hd (globalChart d hd) hc hu.1 n hL) hu.2.2
      exact mem_iUnion₂.2 ⟨z,he,mem_iUnion₂.2 ⟨u,⟨hu.1,hL⟩,Or.inl rfl⟩⟩
  · intro hz
    obtain ⟨y,hy,hz⟩:=mem_iUnion₂.mp hz
    obtain ⟨u,hu,hz⟩:=mem_iUnion₂.mp hz
    have hPhase:u∈pulledPhases d n (actualLandedPhases d hd c x):=by
      refine ⟨hu.1,by simp [norm_pow,hu.1],?_⟩
      have he:=image_ray_lands hd (globalChart d hd) hc hu.1 n hu.2
      change orbitPoint d c y n=x at hy
      rwa [hy] at he
    rcases hz with he|⟨t,ht,he⟩
    · exact ⟨u,hPhase,Or.inr (he.symm ▸ hu.2)⟩
    · exact ⟨u,hPhase,Or.inl ⟨t,ht,he⟩⟩

end GeneralMultibrot.ActualPuzzlePreperiodicStars

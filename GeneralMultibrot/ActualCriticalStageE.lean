/- Actual physical return to a hyperbolic center (Stage E) using
critical-orbit rather than attracting-orbit marks. All closed charts
are critical-centered. The explicit log-path-to-radius change is
handled separately by the degree-free correction lemma. -/
module
public import GeneralMultibrot.ActualCriticalPrefixBasinMotion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.Slod GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.CenterBasinChart
open GeneralMultibrot.ActualLogRayDepth
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1700000

theorem actual_critical_stage_E :
    ∃ C:ℝ,2≤C∧∃ E:ℕ,∀ {d n:ℕ}(hd:2≤d){c:ℂ},c∈attractingPeriodLocus d n→
      ∀ A:HyperbolicMultiplierChart d n c,
      ∀ r:ℝ,0≤r → r<1 → ∀ D:ClosedBasinDisc (fatouComponent d (A.ψ r) 0) 0,
      ∀ (u:ℂ)(hu:‖u‖=1)(y:ℂ)(R:Path (D.Ψ u) y)(ζ:unitInterval→ℂ),
      (∀ t:unitInterval,0<t→0<(ζ t).re∧R t=logRay d hd (A.ψ r) (ζ t))→
      (∀ t,R t∉cycleMarkSet d (A.ψ r) 0 n)→∀ ℓ:ℝ,0≤ℓ→
      Short (cycleMarkSet d (A.ψ r) 0 n)ᶜ (ed (cycleMarkSet d (A.ψ r) 0 n))
        ((D.jordan.rad (q:=1/2) (by norm_num) (by norm_num) hu).trans R) ℓ→
      ∃ G:BasinRayFrame,G.z=0∧G.U=fatouComponent d A.center 0∧
        G.E=cycleMarkSet d A.center 0 n∧
        (∀ t:unitInterval,0<t→G.R t=logRay d hd A.center (ζ t))∧
        Short G.Eᶜ (ed G.E) G.path (C*(1/(1-r))^E*(1+ℓ)):=by
  obtain ⟨C,hC,E,hPoly⟩:=actual_basin_radial_frame_polynomial
  refine ⟨C,hC,E,?_⟩
  intro d n hd c hc A r hr hr1 D u hu y R ζ hR hAvoid ℓ hℓ hShort
  obtain ⟨M,B,hMarks,hRay,hD⟩:=actual_critical_prefix_basin_motion hd hc A
  have hn:=A.center_exact.1
  have hRnorm:‖(r:ℂ)‖<1:=by rw [Complex.norm_real,Real.norm_of_nonneg hr];exact hr1
  have hRball:(r:ℂ)∈ball 0 1:=mem_ball_zero_iff.2 hRnorm
  have hUr:= (hD _ hRball).1
  have hEr:=center_cycleMarkSet_motion (M.H r) (hMarks _ hRball)
  have hZ (μ:ℂ)(hμ:μ∈ball (0:ℂ) 1):M.H μ 0=0:=by simpa [orbitPoint] using hMarks μ hμ 0 hn
  have hD0:D.Ψ 0=0:=closedDisc_zero D
  have hDE:D.Ψ 0∈cycleMarkSet d (A.ψ r) 0 n:=by rw [hD0];exact ⟨⟨0,hn⟩,by simp [orbitPoint]⟩
  have hOnly (b:ℂ)(hb:b∈closedBall 0 1)(hb0:b≠0):D.Ψ b∉cycleMarkSet d (A.ψ r) 0 n:=by
    intro he
    have he':D.Ψ b∈M.H r '' cycleMarkSet d A.center 0 n:=hEr.symm ▸ he
    obtain ⟨e,he,hEb⟩:=he'
    have hcl:M.H r '' closure (fatouComponent d A.center 0)=closure (fatouComponent d (A.ψ r) 0):=by
      rw [(M.H r).image_closure,hUr]
    have heC:M.H r e∈M.H r '' closure (fatouComponent d A.center 0):=by rw [hcl,hEb];exact D.bij.mapsTo hb
    have heC':e∈closure (fatouComponent d A.center 0):=(M.H r).injective.mem_set_image.1 heC
    have he0:=center_mark_closure_unique hd A.center_exact he heC'
    rw [he0,hZ _ hRball] at hEb
    exact hb0 (D.bij.injOn hb (mem_closedBall_self one_pos.le) (hEb.symm.trans hD0.symm))
  have hUb:Bornology.IsBounded (fatouComponent d (A.ψ r) 0):=
    (isCompact_filledJuliaSet hd _).isBounded.subset ((connectedComponentIn_subset _ _).trans interior_subset)
  have hUn:(fatouComponent d (A.ψ r) 0)ᶜ.Nonempty:=by
    by_contra! h
    have he:fatouComponent d (A.ψ r) 0=univ:=by simpa using h
    exact NormedSpace.unbounded_univ ℝ ℂ (he ▸ hUb)
  let F:BasinRayFrame:=⟨fatouComponent d (A.ψ r) 0,0,D,fatouComponent_isOpen _ _ _,hUn,
    cycleMarkSet d (A.ψ r) 0 n,cycleMarkSet_finite _ _ _ _,hDE,hOnly,u,hu,y,R,hAvoid⟩
  let N:=rotateMotion (diskRecentering M (r:ℂ) hRnorm) (-1) (by simp)
  let a:ℝ→ℝ:=fun t=>(r-t)/(1-r*t)
  have haDen (t:ℝ)(ht:t∈Icc (0:ℝ) r):0<1-r*t:=by
    nlinarith [mul_nonneg hr (show 0≤1-t by linarith [ht.2])]
  have ha (t:ℝ)(ht:t∈Icc (0:ℝ) r):a t∈Icc (0:ℝ) r:=by
    dsimp [a]
    refine ⟨div_nonneg (by linarith [ht.2]) (haDen t ht).le,?_⟩
    apply (div_le_iff₀ (haDen t ht)).2
    have hR:0≤1-r^2:=by nlinarith
    nlinarith [mul_nonneg ht.1 hR]
  have haBall (t:ℝ)(ht:t∈Icc (0:ℝ) r):((a t:ℝ):ℂ)∈ball (0:ℂ) 1:=by
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_of_nonneg (ha t ht).1]
    exact (ha t ht).2.trans_lt hr1
  have har:a r=0:=by simp [a]
  have hParam (t:ℝ):mob (r:ℂ) ((t:ℂ)*(-1))=(a t:ℂ):=by
    dsimp [a,mob];push_cast;simp;congr 1 <;> ring
  have hNmap (t:ℝ):N.H t=(M.H r).symm.trans (M.H (a t)):=by
    change (M.H r).symm.trans (M.H (mob (r:ℂ) ((t:ℂ)*(-1))))=_
    rw [hParam]
  have hN0 (t:ℝ)(ht:t∈Icc (0:ℝ) r):N.H t 0=0:=by
    rw [hNmap]
    change M.H (a t) ((M.H r).symm 0)=0
    have hh:(M.H r).symm 0=0:=by rw [Homeomorph.symm_apply_eq,hZ _ hRball]
    rw [hh,hZ _ (haBall t ht)]
  have hNU (t:ℝ)(ht:t∈Icc (0:ℝ) r):
      N.H t '' F.U=fatouComponent d (A.ψ (a t)) 0:=by
    change N.H t '' fatouComponent d (A.ψ r) 0=_
    rw [hNmap,←hUr,←image_comp]
    have hEq:((M.H r).symm.trans (M.H (a t)) : ℂ→ℂ) ∘ M.H r=M.H (a t):=by funext z;simp
    rw [hEq]
    exact (hD _ (haBall t ht)).1
  have hD' : ∀ t∈Icc (0:ℝ) r,Nonempty (ClosedBasinDisc (N.H t '' F.U) (N.H t F.z)):=by
    intro t ht
    rw [hNU t ht,show F.z=0 from rfl,hN0 t ht]
    exact (hD _ (haBall t ht)).2
  obtain ⟨G,hG0,hG⟩:=actual_radial_basin_family_exists N hr hr1 F hD'
  have hFinal:=hPoly N r hr hr1 F G hG0 hG ℓ hℓ hShort
  have hStep:=hG r ⟨hr,le_rfl⟩
  have hEnd:N.H r=(M.H r).symm:=by
    rw [hNmap,har,Complex.ofReal_zero,show M.H 0=Homeomorph.refl ℂ from Homeomorph.ext M.start]
    ext x; rfl
  refine ⟨G r,?_,?_,?_,?_,hFinal⟩
  · rw [←closedDisc_zero (G r).D,←hStep.mark,closedDisc_zero,show F.z=0 from rfl,hN0 r ⟨hr,le_rfl⟩]
  · rw [←hStep.domain,hNU r ⟨hr,le_rfl⟩,har,Complex.ofReal_zero,A.ψ_zero]
  · rw [←hStep.marks,show F.E=cycleMarkSet d (A.ψ r) 0 n from rfl,←hEr,hEnd,←image_comp];simp
  · intro t ht
    rw [hStep.ray,show F.R t=R t from rfl,(hR t ht).2,hEnd,←hRay _ hRball _ (hR t ht).1,Homeomorph.symm_apply_apply]

end GeneralMultibrot.ActualMotionQuasisymmetry

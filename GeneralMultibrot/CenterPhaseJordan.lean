/-
SPDX-License-Identifier: Apache-2.0
Actual closed-disk charts on every superattracting cycle phase,
transported by genuine noncritical polynomial sheet lifting.
-/
module
public import GeneralMultibrot.CenterBasinJordan
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies

@[expose] public section

open Set Filter Topology Metric Complex Function TauCeti
open GeneralMultibrot.CenterBasinChart GeneralMultibrot.CenterBasinJordan
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.PowerCovering

namespace GeneralMultibrot.CenterPhaseJordan
noncomputable section
set_option maxHeartbeats 4000000

/-- A chart of the entire physical phase closure, centered at its
actual orbit point; its interior is conformal. -/
structure ClosedPhaseChart (U : Set ℂ) (z : ℂ) where
  H : ℂ→ℂ
  cont : ContinuousOn H (closedBall 0 1)
  holo : DifferentiableOn ℂ H (ball 0 1)
  bijInner : BijOn H (ball 0 1) U
  bijClosed : BijOn H (closedBall 0 1) (closure U)
  base : H 0=z

/-- Start the cycle charts with the verified physical critical
Fatou Jordan disk and its genuine internal Böttcher chart. -/
theorem critical_closed_phase_chart {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : IsCenter d c p) (hp : 0<p) (hPer : (criticalIter d c)^[p] 0=0)
    (hExact : ∀ j,0<j→j<p→(criticalIter d c)^[j] 0≠0) :
    Nonempty (ClosedPhaseChart (fatouComponent d c 0) 0) := by
  obtain ⟨G⟩ := actual_internal_center_chart hd hp hPer hExact
  obtain ⟨H,hH,hEq,hBi,hJ⟩ := actual_center_fatou_jordan hd hc G
  exact ⟨⟨H,hH,G.holo.congr hEq,G.bij.congr hEq.symm,hBi,(hEq (mem_ball_self one_pos)).trans G.zero⟩⟩

/-- A noncritical physical Fatou sheet over a charted phase has a
closed-disk chart. A true nonvanishing homotopy over the closed disk
lifts z↦H(tz)-c; this avoids assuming that the inverse open sheet has
any boundary regularity. -/
theorem noncritical_closed_phase_preimage_marked {d : ℕ} (hd : 2≤d) {c z : ℂ}
    (hcInt : c∈interior (filledJuliaSet d c))
    (hz : z∈interior (filledJuliaSet d c)) (hcrit : 0∉fatouComponent d c z)
    (G : ClosedPhaseChart (fatouComponent d c (criticalIter d c z)) (criticalIter d c z)) :
    ∃ C : ClosedPhaseChart (fatouComponent d c z) z,∀ w∈closedBall (0:ℂ) 1,
      criticalIter d c (C.H w)=G.H w := by
  let U := fatouComponent d c z
  let V := fatouComponent d c (criticalIter d c z)
  let F := criticalIter d c
  have hF : BijOn F U V := noncritical_fatouComponent_bijOn hd hz hcrit
  have hzU : z∈U := mem_connectedComponentIn hz
  have hzne : z≠0 := fun h=>hcrit (h ▸ hzU)
  have hcV : c∉V := by
    intro hcV
    obtain ⟨w,hw,he⟩ := hF.surjOn hcV
    have hp : w^d=0 := by change w^d+c=c at he;linear_combination he
    have hw0 : w=0 := by by_contra h;exact pow_ne_zero d h hp
    exact hcrit (hw0 ▸ hw)
  have hVcl : closure V⊆V∪(interior (filledJuliaSet d c))ᶜ := by
    simpa [V,fatouComponent] using CutTopology.closure_comp (X:=ℂ) isOpen_interior.isClosed_compl (F z)
  have hcVcl : c∉closure V := fun h=>(hVcl h).elim hcV (fun h=>h hcInt)
  let g := fun q : ℝ × ℂ=>G.H ((q.1:ℂ)*q.2)-c
  have hgArg : MapsTo (fun q : ℝ × ℂ=>(q.1:ℂ)*q.2) (Icc 0 1 ×ˢ closedBall 0 1) (closedBall 0 1) := by
    intro q hq
    rw [mem_closedBall_zero_iff,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg hq.1.1]
    exact (mul_le_of_le_one_right hq.1.1 (mem_closedBall_zero_iff.mp hq.2)).trans hq.1.2
  have hg : ContinuousOn g (Icc 0 1 ×ˢ closedBall 0 1) :=
    (G.cont.comp (by fun_prop : Continuous (fun q : ℝ × ℂ=>(q.1:ℂ)*q.2)).continuousOn hgArg).sub continuousOn_const
  have hg0 : ∀ q∈Icc (0:ℝ) 1 ×ˢ closedBall (0:ℂ) 1,g q≠0 := by
    intro q hq he
    exact hcVcl ((sub_eq_zero.mp he) ▸ G.bijClosed.mapsTo (hgArg hq))
  obtain ⟨r,hr,hrPower,hr0⟩ := lift_npow (by omega : 0<d) hg hg0 continuousOn_const
    (show ∀ w∈closedBall (0:ℂ) 1,z^d=g (0,w) from by intro w hw;simp [g,G.base,criticalIter])
  let H := fun w : ℂ=>r (1,w)
  have hH : ContinuousOn H (closedBall 0 1) := hr.comp (by fun_prop : Continuous (fun w : ℂ=>((1:ℝ),w))).continuousOn
    (fun w hw=>⟨⟨zero_le_one,le_rfl⟩,hw⟩)
  have hFH : ∀ w∈closedBall (0:ℂ) 1,F (H w)=G.H w := by
    intro w hw
    have he := hrPower (1,w) ⟨⟨zero_le_one,le_rfl⟩,hw⟩
    dsimp [g] at he
    change H w^d+c=G.H w
    dsimp [H]
    simpa using congrArg (fun a : ℂ=>a+c) he
  have hH0 : H 0=z := by
    have hconst : ContinuousOn (fun _ : ℝ=>z) (Icc 0 1) := continuousOn_const
    have htime := hr.comp (by fun_prop : Continuous (fun t : ℝ=>(t,(0:ℂ)))).continuousOn
      (fun t ht=>⟨ht,mem_closedBall_self zero_le_one⟩)
    have he : EqOn (fun t : ℝ=>r (t,0)) (fun _ : ℝ=>z) (Icc 0 1) :=
      eq_of_npow_eq (by omega : 0<d) isPreconnected_Icc htime hconst
        (fun t ht=>by simpa [g,G.base,criticalIter] using hrPower (t,0) ⟨ht,mem_closedBall_self zero_le_one⟩)
        (fun _ _=>hzne) ⟨le_rfl,zero_le_one⟩ (hr0 0 (mem_closedBall_self zero_le_one))
    exact he ⟨zero_le_one,le_rfl⟩
  have hInj : InjOn H (closedBall 0 1) := by
    intro a ha b hb he
    apply G.bijClosed.injOn ha hb
    rw [←hFH a ha,←hFH b hb,he]
  have hInt : H '' ball 0 1⊆interior (filledJuliaSet d c) := by
    rintro _ ⟨w,hw,rfl⟩
    have he := G.bijInner.mapsTo hw
    have hi : G.H w∈interior (filledJuliaSet d c) := connectedComponentIn_subset _ _ he
    rw [←hFH w (ball_subset_closedBall hw)] at hi
    change H w∈F ⁻¹' interior (filledJuliaSet d c) at hi
    simpa only [F,preimage_interior_filled hd c] using hi
  have hComp : H '' ball 0 1⊆U := by
    apply ((convex_ball (0:ℂ) 1).isPreconnected.image _ (hH.mono ball_subset_closedBall)).subset_connectedComponentIn
    · exact ⟨0,mem_ball_self one_pos,hH0⟩
    · exact hInt
  have hInner : BijOn H (ball 0 1) U := by
    refine ⟨fun w hw=>hComp (mem_image_of_mem H hw),hInj.mono ball_subset_closedBall,?_⟩
    intro w hw
    obtain ⟨v,hv,he⟩ := G.bijInner.surjOn (hF.mapsTo hw)
    exact ⟨v,hv,hF.injOn (hComp (mem_image_of_mem _ hv)) hw ((hFH v (ball_subset_closedBall hv)).trans he)⟩
  let Φ := invFunOn F U
  have hFh : DifferentiableOn ℂ F U := by unfold F criticalIter;fun_prop
  have hΦ : DifferentiableOn ℂ Φ V := by
    have h := DifferentiableOn.invFunOn hFh (fatouComponent_isOpen d c z) hF.injOn
    rwa [hF.image_eq] at h
  have hHolo : DifferentiableOn ℂ H (ball 0 1) := by
    apply (hΦ.comp G.holo G.bijInner.mapsTo).congr
    intro w hw
    symm
    change Φ (G.H w)=H w
    rw [←hFH w (ball_subset_closedBall hw)]
    exact hF.invOn_invFunOn.1 (hInner.mapsTo hw)
  have hcH : ContinuousOn H (closure (ball (0:ℂ) 1)) := by rwa [closure_ball _ one_ne_zero]
  have hCl := TauCeti.image_closure_eq_closure_image isBounded_ball hcH (fun _ _=>rfl)
  rw [closure_ball _ one_ne_zero,hInner.image_eq] at hCl
  exact ⟨⟨H,hH,hHolo,hInner,⟨hCl ▸ mapsTo_image H _,hInj,hCl ▸ surjOn_image H _⟩,hH0⟩,hFH⟩

/-- Forget the explicit sheet equality when only a physical phase
chart is required. -/
theorem noncritical_closed_phase_preimage {d : ℕ} (hd : 2≤d) {c z : ℂ}
    (hcInt : c∈interior (filledJuliaSet d c))
    (hz : z∈interior (filledJuliaSet d c)) (hcrit : 0∉fatouComponent d c z)
    (G : ClosedPhaseChart (fatouComponent d c (criticalIter d c z)) (criticalIter d c z)) :
    Nonempty (ClosedPhaseChart (fatouComponent d c z) z) := by
  obtain ⟨C,_⟩ := noncritical_closed_phase_preimage_marked hd hcInt hz hcrit G
  exact ⟨C⟩

/-- Every true cycle phase has a physical closed-disk conformal chart.
The induction is backwards only along noncritical phases; the critical
phase is the actual checked Böttcher/Jordan starting disk. -/
theorem actual_center_all_phase_charts {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : IsCenter d c p) : ∀ j<p,
      Nonempty (ClosedPhaseChart (fatouComponent d c ((criticalIter d c)^[j] 0))
        ((criticalIter d c)^[j] 0)) := by
  have hp := hc.periodic.1
  have hPer : (criticalIter d c)^[p] 0=0 := hc.periodic.2
  have hExact : ∀ j,0<j→j<p→(criticalIter d c)^[j] 0≠0 := by
    intro j hj hjp he
    have h := IsPeriodicPt.minimalPeriod_le hj (show IsPeriodicPt (criticalIter d c) j 0 from he)
    rw [hc.2] at h
    exact not_le_of_gt hjp h
  have hCrit := critical_closed_phase_chart hd hc hp hPer hExact
  have hcInt : c∈interior (filledJuliaSet d c) := by
    simpa [criticalOrbit,orbitPoint,criticalIter,zero_pow (by omega : d≠0)] using center_orbit_interior hd hp hPer 1
  have hRev : ∀ k<p,Nonempty (ClosedPhaseChart (fatouComponent d c ((criticalIter d c)^[p-k] 0))
      ((criticalIter d c)^[p-k] 0)) := by
    intro k
    induction k with
    | zero => intro _; simpa [hPer] using hCrit
    | succ k ih =>
      intro hk
      have hj : 0<p-(k+1) := by omega
      have hjp : p-(k+1)<p := by omega
      have hI := center_orbit_interior hd hp hPer (p-(k+1))
      have hNon := center_phase_noncritical hd hp hPer hExact hj hjp
      have hNext : criticalIter d c ((criticalIter d c)^[p-(k+1)] 0)=(criticalIter d c)^[p-k] 0 := by
        calc
          _=(criticalIter d c)^[p-(k+1)+1] 0 := (iterate_succ_apply' (criticalIter d c) (p-(k+1)) 0).symm
          _=_ := by rw [show p-(k+1)+1=p-k by omega]
      obtain ⟨G⟩ := ih (by omega)
      exact noncritical_closed_phase_preimage hd hcInt hI hNon (hNext ▸ G)
  intro j hj
  by_cases he : j=0
  · subst j;simpa using hCrit
  · simpa [show p-(p-j)=j by omega] using hRev (p-j) (by omega)

/-- All cycle phase boundary curves are truly Jordan in the physical
plane, not merely Jordan boundaries in a model disk. -/
theorem center_phase_jordan_curves {d p : ℕ} (hd : 2≤d) {c : ℂ} (hc : IsCenter d c p) :
    ∀ j<p,IsJordanCurve (frontier (fatouComponent d c ((criticalIter d c)^[j] 0))) := by
  intro j hj
  obtain ⟨G⟩ := actual_center_all_phase_charts hd hc j hj
  have hCont : ContinuousOn G.H (closure (ball (0:ℂ) 1)) := by rw [closure_ball _ one_ne_zero];exact G.cont
  have he := TauCeti.image_frontier_eq_frontier_image isOpen_ball isBounded_ball G.holo G.bijInner.injOn
    hCont (fun _ _=>rfl)
  rw [frontier_ball _ one_ne_zero,G.bijInner.image_eq] at he
  exact he ▸ (isJordanCurve_sphere (0:ℂ) one_pos).image (G.cont.mono sphere_subset_closedBall)
    (G.bijClosed.injOn.mono sphere_subset_closedBall)

/-- Each actual cycle phase is a physical plane disk with an ambient
homeomorphism carrying 0 to the marked center orbit point. Useful
for the finite regulated-hull geometry without external Jordan models. -/
theorem center_phase_ambient_disks {d p : ℕ} (hd : 2≤d) {c : ℂ} (hc : IsCenter d c p) :
    ∀ j<p,∃ e : ℂ ≃ₜ ℂ,e 0=(criticalIter d c)^[j] 0 ∧
      e '' ball 0 1=fatouComponent d c ((criticalIter d c)^[j] 0) ∧
      e '' closedBall 0 1=closure (fatouComponent d c ((criticalIter d c)^[j] 0)) := by
  intro j hj
  let z := (criticalIter d c)^[j] 0
  let U := fatouComponent d c z
  have hUo : IsOpen U := fatouComponent_isOpen d c z
  have hz : z∈interior (filledJuliaSet d c) := center_orbit_interior hd hc.periodic.1 hc.periodic.2 j
  have hzU : z∈U := mem_connectedComponentIn hz
  have hUb := (isCompact_filledJuliaSet hd c).isBounded.subset
    (show U⊆filledJuliaSet d c from (connectedComponentIn_subset _ _).trans interior_subset)
  have hC : IsJordanCurve (frontier U) := center_phase_jordan_curves hd hc j hj
  have hEq : U=filledHull (frontier U)\frontier U := hC.eq_filledHull_sdiff_of_isOpen_of_isBounded hUo hUb
  have hzInside : z∈filledHull (frontier U)\frontier U := hEq ▸ hzU
  obtain ⟨e,he0,heS,heB,heC⟩ := hC.exists_homeomorph_image_sphere_of_mem hzInside
  have hclEq : closure U=filledHull (frontier U) := (congrArg closure hEq).trans hC.closure_filledHull_sdiff
  exact ⟨e,he0,by rwa [←hEq] at heB,by rwa [←hclEq] at heC⟩


/-- Actual open Fatou phase components of an exact superattracting
cycle are distinct. This uses no primitive assumption; the closures
may touch at a satellite center, so no closure disjointness is claimed. -/
theorem center_actual_phase_distinct {d p : ℕ} (hd : 2≤d) {c : ℂ} (hc : IsCenter d c p)
    {i j : ℕ} (hi : i<p) (hj : j<p) (hij : i≠j) :
    fatouComponent d c ((criticalIter d c)^[i] 0)≠fatouComponent d c ((criticalIter d c)^[j] 0) := by
  have hp := hc.periodic.1
  have hPer : (criticalIter d c)^[p] 0=0 := hc.periodic.2
  have hExact : ∀ j,0<j→j<p→(criticalIter d c)^[j] 0≠0 := by
    intro j h0 hp' he
    have h := IsPeriodicPt.minimalPeriod_le h0 (show IsPeriodicPt (criticalIter d c) j 0 from he)
    rw [hc.2] at h
    exact not_le_of_gt hp' h
  have hOrd : ∀ a b : ℕ,a<b→b<p→fatouComponent d c ((criticalIter d c)^[a] 0)≠
      fatouComponent d c ((criticalIter d c)^[b] 0) := by
    intro a b hab hb he
    have haI : (criticalIter d c)^[a] 0∈interior (filledJuliaSet d c) := center_orbit_interior hd hp hPer a
    have hbI : (criticalIter d c)^[b] 0∈interior (filledJuliaSet d c) := center_orbit_interior hd hp hPer b
    have hA := iterate_image_fatouComponent hd haI (p-b)
    have hB := iterate_image_fatouComponent hd hbI (p-b)
    rw [he,hB] at hA
    rw [←iterate_add_apply,←iterate_add_apply,show p-b+b=p by omega,hPer] at hA
    have hN := center_phase_noncritical hd hp hPer hExact
      (show 0<p-b+a by omega) (show p-b+a<p by omega)
    have hIn0 : (0:ℂ)∈fatouComponent d c 0 := mem_connectedComponentIn (center_orbit_interior hd hp hPer 0)
    exact hN (hA ▸ hIn0)
  rcases lt_or_gt_of_ne hij with h|h
  · exact hOrd i j h hj
  · exact (hOrd j i h hi).symm


end
end GeneralMultibrot.CenterPhaseJordan

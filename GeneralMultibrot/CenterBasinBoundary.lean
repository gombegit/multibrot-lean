/-
SPDX-License-Identifier: Apache-2.0
Actual continuous internal center charts on closed disk, with no
assumed local connectivity or conformal boundary theorem for M_d.
-/
module
public import GeneralMultibrot.CenterBasinLanding
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.BoundaryCorrespondence

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterBasinChart GeneralMultibrot.CenterBasinLanding
open GeneralMultibrot.FatouComponentCover

namespace GeneralMultibrot.CenterBasinBoundary
noncomputable section
set_option maxHeartbeats 3000000

/-- Uniform all-phase radial landing implies the genuine continuous
extension of the physical chart to the entire closed disk. -/
theorem continuous_closed_disk_of_uniform_internal {d p : ℕ} {c : ℂ}
    (G : InternalCenterChart d p c) {L : sphere (0:ℂ) 1→ℂ} (hL : Continuous L)
    (hnear : ∀ ε>0,∃ δ>0,∀ u : sphere (0:ℂ) 1,∀ h∈Ioo (0:ℝ) δ,
      dist (innerRay G u h) (L u)<ε) :
    ∃ H : ℂ→ℂ,ContinuousOn H (closedBall 0 1)∧EqOn H G.ψ (ball 0 1) := by
  classical
  let H := fun z : ℂ=>if hz : ‖z‖=1 then L ⟨z,mem_sphere_zero_iff_norm.2 hz⟩ else G.ψ z
  have hEq : EqOn H G.ψ (ball 0 1) := by
    intro z hz
    simp [H,(mem_ball_zero_iff.mp hz).ne]
  refine ⟨H,?_,hEq⟩
  apply Metric.continuousOn_iff.2
  intro z hz ε hε
  have hzle := mem_closedBall_zero_iff.mp hz
  by_cases hzlt : ‖z‖<1
  · have hgz := G.holo.continuousOn z (mem_ball_zero_iff.mpr hzlt)
    obtain ⟨δ,hδ,hδP⟩ := Metric.continuousWithinAt_iff.mp hgz ε hε
    refine ⟨min δ (1-‖z‖),lt_min hδ (sub_pos.mpr hzlt),fun w hw hdist=>?_⟩
    have hwlt : ‖w‖<1 := by
      have h1 := norm_sub_norm_le w z
      rw [←dist_eq_norm] at h1
      have h2 := hdist.trans_le (min_le_right δ (1-‖z‖))
      linarith
    rw [hEq (mem_ball_zero_iff.mpr hwlt),hEq (mem_ball_zero_iff.mpr hzlt)]
    exact hδP (mem_ball_zero_iff.mpr hwlt) (hdist.trans_le (min_le_left _ _))
  · have hzeq : ‖z‖=1 := le_antisymm hzle (not_lt.mp hzlt)
    let z' : sphere (0:ℂ) 1 := ⟨z,mem_sphere_zero_iff_norm.2 hzeq⟩
    have hHz : H z=L z' := by simp [H,hzeq,z']
    obtain ⟨δ,hδ,hδP⟩ := hnear (ε/2) (half_pos hε)
    obtain ⟨η,hη,hηP⟩ := Metric.continuousAt_iff.mp (hL.continuousAt (x:=z')) (ε/2) (half_pos hε)
    let a := min (η/2) (1-Real.exp (-δ))
    have ha : 0<a := lt_min (half_pos hη) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
    refine ⟨a,ha,fun w hw hdist=>?_⟩
    have hwle := mem_closedBall_zero_iff.mp hw
    have hwlower : Real.exp (-δ)<‖w‖ := by
      have h1 := norm_sub_norm_le z w
      rw [hzeq,←dist_eq_norm,dist_comm z w] at h1
      have h2 := hdist.trans_le (min_le_right (η/2) (1-Real.exp (-δ)))
      linarith
    have hwpos : 0<‖w‖ := (Real.exp_pos _).trans hwlower
    have hwrne : (‖w‖:ℂ)≠0 := by exact_mod_cast hwpos.ne'
    let v := w/(‖w‖:ℂ)
    have hv : ‖v‖=1 := by
      rw [show v=w/(‖w‖:ℂ) from rfl,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hwpos,div_self hwpos.ne']
    have hwr : (‖w‖:ℂ)*v=w := by dsimp [v];field_simp
    let v' : sphere (0:ℂ) 1 := ⟨v,mem_sphere_zero_iff_norm.2 hv⟩
    have hvw : dist v w=1-‖w‖ := by
      have he : v-w=((1:ℂ)-(‖w‖:ℂ))*v := by rw [sub_mul,one_mul,hwr]
      rw [dist_eq_norm,he,norm_mul,hv,mul_one,←Complex.ofReal_one,←Complex.ofReal_sub,norm_real,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hwle)]
    have hPhase : dist v' z'<η := by
      change dist v z<η
      have h1 := norm_sub_norm_le z w
      rw [hzeq,←dist_eq_norm,dist_comm z w] at h1
      have h2 := dist_triangle v w z
      rw [hvw] at h2
      have h3 := hdist.trans_le (min_le_left (η/2) (1-Real.exp (-δ)))
      linarith
    have hLv : dist (L v') (L z')<ε/2 := hηP hPhase
    have hHw : dist (H w) (L v')<ε/2 := by
      by_cases hweq : ‖w‖=1
      · have he : v=w := by simp [v,hweq]
        have h1 : (⟨w,mem_sphere_zero_iff_norm.2 hweq⟩ : sphere (0:ℂ) 1)=v' := Subtype.ext he.symm
        rw [show H w=L v' from by simp [H,hweq,h1],dist_self]
        exact half_pos hε
      · have hwi : ‖w‖<1 := lt_of_le_of_ne hwle hweq
        let h := -Real.log ‖w‖
        have hh : 0<h := neg_pos.mpr (Real.log_neg hwpos hwi)
        have hhδ : h<δ := by
          have he : Real.exp (-h)=‖w‖ := by simp [h,Real.exp_log hwpos]
          have h1 := Real.exp_lt_exp.mp (show Real.exp (-δ)<Real.exp (-h) by rwa [he])
          linarith
        have he : innerRay G v h=G.ψ w := by
          unfold innerRay
          rw [show Real.exp (-h)=‖w‖ by simp [h,Real.exp_log hwpos],hwr]
        rw [hEq (mem_ball_zero_iff.mpr hwi),←he]
        exact hδP v' h ⟨hh,hhδ⟩
    rw [hHz]
    exact (dist_triangle (H w) (L v') (L z')).trans_lt (by linarith)

/-- The genuine chart at a center therefore has a continuous extension
onto the closure and exactly onto the boundary from the circle. -/
theorem actual_internal_chart_closed_boundary {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : IsCenter d c p) (G : InternalCenterChart d p c) :
    ∃ H : ℂ→ℂ,ContinuousOn H (closedBall 0 1)∧EqOn H G.ψ (ball 0 1)∧
      H '' closedBall 0 1=closure (fatouComponent d c 0)∧
      H '' sphere 0 1=frontier (fatouComponent d c 0) := by
  obtain ⟨L,hL,hnear⟩ := center_uniform_internal_landing hd hc G
  obtain ⟨H,hH,hEq⟩ := continuous_closed_disk_of_uniform_internal G hL hnear
  have hH' : ContinuousOn H (closure (ball 0 1)) := by rwa [closure_ball _ one_ne_zero]
  have he := TauCeti.image_closure_eq_closure_image isBounded_ball hH' hEq
  have hf := TauCeti.image_frontier_eq_frontier_image isOpen_ball isBounded_ball G.holo G.bij.injOn hH' hEq
  rw [closure_ball _ one_ne_zero,G.bij.image_eq] at he
  rw [frontier_ball _ one_ne_zero,G.bij.image_eq] at hf
  exact ⟨H,hH,hEq,he,hf⟩

end
end GeneralMultibrot.CenterBasinBoundary

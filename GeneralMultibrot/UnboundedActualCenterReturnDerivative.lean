/- Actual inverse multiplier of the full marked center return, and its
uniform inverse-power defect from the checked full-disk expansion. -/
module
public import GeneralMultibrot.UnboundedActualFrameReturnPhysical
public import GeneralMultibrot.UnboundedChartDistortion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualCenterReturnDerivative
open UnboundedCuspTheory (CuspDegree Univ)
open UnboundedActualCenterFrame
open UnboundedCenterGeometry (Data)
open UnboundedActualCenterFrame Frame
variable [Deg : CuspDegree]
set_option maxHeartbeats 1300000

/-- Actual full return inverse derivative at the center. -/
theorem actual_full_return_derivative {C : ℝ} (F : Frame C) {c : ℂ}
    (hLift : ∀ i u,u∈ball (0:ℂ) 1→(criticalIter Deg.d c)^[F.n] (F.P i (F.I i F.n u))=F.P i u) :
    ∀ i,deriv (F.I i F.n) 0=(cycleMultiplier Deg.d c (F.P i 0) F.n)⁻¹ := by
  intro i
  have hR := ((F.I_diff i F.n).differentiableAt (ball_mem_nhds (0:ℂ) one_pos)).hasDerivAt
  have hP := ((F.P_univ i).diff.differentiableAt (ball_mem_nhds (0:ℂ) one_pos)).hasDerivAt
  have hPR : HasDerivAt (fun u=>F.P i (F.I i F.n u))
        (deriv (F.P i) 0*deriv (F.I i F.n) 0) 0 := by
    have hP' : HasDerivAt (F.P i) (deriv (F.P i) 0) (F.I i F.n 0) := by rw [F.I_zero];exact hP
    exact hP'.comp 0 hR
  have hPoly : HasDerivAt ((criticalIter Deg.d c)^[F.n]) (cycleMultiplier Deg.d c (F.P i 0) F.n) (F.P i (F.I i F.n 0)) := by
    rw [F.I_zero]
    exact hasDerivAt_orbitPoint Deg.d c (F.P i 0) F.n
  have hComp := hPoly.comp 0 hPR
  have hEq : (fun u=>(criticalIter Deg.d c)^[F.n] (F.P i (F.I i F.n u)))=ᶠ[𝓝 (0:ℂ)] F.P i :=
    (show ∀ᶠ u in 𝓝 (0:ℂ),u∈ball (0:ℂ) 1 from ball_mem_nhds _ one_pos).mono (hLift i)
  have hDer := (hComp.congr_of_eventuallyEq hEq.symm).deriv
  have hPn := (F.P_univ i).deriv_ne 0 (mem_ball_self one_pos)
  have hM : deriv (F.I i F.n) 0*cycleMultiplier Deg.d c (F.P i 0) F.n=1 := by
    apply mul_right_cancel₀ hPn
    calc _ = cycleMultiplier Deg.d c (F.P i 0) F.n * (deriv (F.P i) 0*deriv (F.I i F.n) 0) := by ring
      _ = deriv (F.P i) 0 := hDer.symm
      _ = 1*deriv (F.P i) 0 := by ring
  exact eq_inv_of_mul_eq_one_left hM

/-- Cauchy converts the checked expansion on D1 into the actual
periodic multiplier inverse-power separation estimate used in A.6(c). -/
theorem actual_full_return_inverse_defect {C : ℝ} (hC : 1≤C) :
    ∃ M : ℝ,1≤M∧∀ (F : Frame C),∀ c : ℂ,
      (∀ i u,u∈ball (0:ℂ) 1→(criticalIter Deg.d c)^[F.n] (F.P i (F.I i F.n u))=F.P i u)→
      (∀ i,‖1-(cycleMultiplier Deg.d c (F.P i 0) F.n)⁻¹‖≤M/F.k) ∧
      ∀ i u,‖u‖≤1-1/F.k→‖F.I i F.n u-u‖≤M/F.k := by
  obtain ⟨C',hCC',hData⟩ := data_of_frame hC
  obtain ⟨C₅,hC₅,hNear⟩ := UnboundedCenterGeometry.Data.lemma_6_4 (hC.trans hCC')
  let M := 2*C₅
  have hM : 1≤M := by unfold M;linarith
  refine ⟨M,hM,?_⟩
  intro F c hLift
  obtain ⟨D,A,hDk,hDn,_,_,hDI,_,_,_,_,_⟩ := hData F
  have hk := F.k_pos
  have hk2 : 2≤(F.k:ℝ) := by exact_mod_cast F.two_le
  have hNear' : ∀ i u,‖u‖≤1-1/F.k→‖F.I i F.n u-u‖≤C₅/F.k := by
    intro i u hu
    have hh := hNear D i u (by rwa [hDk])
    rw [hDI,hDk,hDn] at hh
    exact hh
  refine ⟨?_,fun i u hu=>(hNear' i u hu).trans (by unfold M;gcongr;linarith)⟩
  intro i
  let H := fun u : ℂ=>F.I i F.n u-u
  have hHd : DifferentiableOn ℂ H (ball 0 1) := (F.I_diff i F.n).sub differentiableOn_id
  have hH0 : H 0=0 := by unfold H;rw [F.I_zero,sub_zero]
  have hMap : MapsTo H (ball (0:ℂ) (1/2)) (closedBall (H 0) (C₅/F.k)) := by
    intro u hu
    rw [hH0,mem_closedBall_zero_iff]
    have hhalf : (1:ℝ)/2≤1-1/F.k := by
      have hh := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)<2) hk2
      linarith
    exact hNear' i u ((mem_ball_zero_iff.1 hu).le.trans hhalf)
  have hDb := Complex.norm_deriv_le_div_of_mapsTo_ball (hHd.mono (ball_subset_ball (by norm_num))) hMap (by norm_num : 0<(1:ℝ)/2)
  have hDer : deriv H 0=deriv (F.I i F.n) 0-1 := by
    unfold H
    rw [deriv_fun_sub ((F.I_diff i F.n).differentiableAt (ball_mem_nhds _ one_pos)) differentiableAt_fun_id]
    simp
  rw [hDer,actual_full_return_derivative F hLift i,norm_sub_rev] at hDb
  exact hDb.trans_eq (by unfold M;ring)

end GeneralMultibrot.UnboundedActualCenterReturnDerivative

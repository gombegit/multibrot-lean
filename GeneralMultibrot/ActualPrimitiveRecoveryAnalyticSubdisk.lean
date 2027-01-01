/- True smaller analytic subdisks of literal recovery Riemann maps. -/
module
public import GeneralMultibrot.ActualPrimitiveRecoveryDiskPower
public import GeneralMultibrot.ProperExterior
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.BoundaryCorrespondence
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
public import GeneralMultibrot.TauCeti.Topology.JordanCurve.Basic
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function TauCeti
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveRecoveryDiskPower
namespace GeneralMultibrot.ActualPrimitiveRecoveryAnalyticSubdisk
/-- Every smaller conformal disk has a true analytic Jordan boundary
parametrized by the inverse Riemann chart, which is univalent on an
open neighborhood of its closure. -/
theorem actual_recovery_analytic_subdisk {U : Set ℂ} {z : ℂ}
    (C : RecoveryDisk U z) {r : ℝ} (hr : r∈Ioo 0 1) :
    let W := C.φ '' ball 0 r
    IsOpen W ∧ IsPreconnected W ∧ IsCompact (closure W) ∧
      closure W=C.φ '' closedBall 0 r ∧ closure W⊆U ∧
      frontier W=C.φ '' sphere 0 r ∧ IsJordanCurve (frontier W) ∧
      (∀ w∈closedBall 0 r,deriv C.φ w≠0) := by
  dsimp only
  let W := C.φ '' ball 0 r
  have hBsub : ball (0:ℂ) r⊆ball 0 1 := ball_subset_ball hr.2.le
  have hCbsub : closedBall (0:ℂ) r⊆ball 0 1 := closedBall_subset_ball hr.2
  have hfd := C.φd.mono hBsub
  have hfi := C.φb.injOn.mono hBsub
  have hWo : IsOpen W := TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hfd hfi
  have hWc : IsPreconnected W := (convex_ball (0:ℂ) r).isPreconnected.image _ hfd.continuousOn
  have hCont : ContinuousOn C.φ (closure (ball 0 r)) := by
    rw [closure_ball _ hr.1.ne']
    exact C.φd.continuousOn.mono hCbsub
  have hCl := TauCeti.image_closure_eq_closure_image isBounded_ball hCont (fun _ _=>rfl)
  rw [closure_ball _ hr.1.ne'] at hCl
  have hWCl : closure W=C.φ '' closedBall 0 r := hCl.symm
  have hWComp : IsCompact (closure W) := hWCl.symm ▸
    (isCompact_closedBall _ _).image_of_continuousOn (C.φd.continuousOn.mono hCbsub)
  have hWU : closure W⊆U := hWCl.symm ▸ (image_subset_iff.mpr (fun _ hw=>C.φb.mapsTo (hCbsub hw)))
  have hFr := TauCeti.image_frontier_eq_frontier_image isOpen_ball isBounded_ball hfd hfi hCont (fun _ _=>rfl)
  rw [frontier_ball _ hr.1.ne'] at hFr
  have hJ : IsJordanCurve (frontier W) := hFr ▸
    (isJordanCurve_sphere (0:ℂ) hr.1).image
      (C.φd.continuousOn.mono (sphere_subset_closedBall.trans hCbsub))
      (C.φb.injOn.mono (sphere_subset_closedBall.trans hCbsub))
  exact ⟨hWo,hWc,hWComp,hWCl,hWU,hFr.symm,hJ,
    fun w hw=>ProperExterior.deriv_ne_zero_of_injOn isOpen_ball C.φd C.φb.injOn (hCbsub hw)⟩

end GeneralMultibrot.ActualPrimitiveRecoveryAnalyticSubdisk

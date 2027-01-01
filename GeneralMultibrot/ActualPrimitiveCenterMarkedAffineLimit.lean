/- The genuine center pullback limit is the identity, not merely
a monic rotation, when its high-exterior marking is retained as
asymptotic tangent one. Uniform QC + eventual holomorphy off the
null Julia boundary produces an affine limit by existing machinery;
the fixed exterior disk lemma eliminates its affine slope.
In particular the second consecutive pullback need not be compared. -/
module
public import GeneralMultibrot.ActualPrimitiveCenterQCConformalLimit
public import GeneralMultibrot.ActualPrimitiveTangentAffineLimit
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveCenterQCConformalLimit
open GeneralMultibrot.ActualPrimitiveMarkedLiftTangentOne
open GeneralMultibrot.ActualPrimitiveTangentAffineLimit
namespace GeneralMultibrot.ActualPrimitiveCenterMarkedAffineLimit
set_option autoImplicit false
set_option maxHeartbeats 3200000

theorem actual_center_qc_limit_exact {a c:ℂ}(ha:a≠0)(hc:c≠0)
    {L:Set ℂ}(hL:IsCompact L)(hNull:volume L=0)
    {A:ℕ→ℂ→ℂ}{K:ℝ}(hA:∀j,IsQCGeometric (A j) K)
    (hA0:∀j,A j 0=0)(hAa:∀j,A j a=c)
    (hAH:∀z∉L,∃U:Set ℂ,IsOpen U∧z∈U∧∀ᶠ j in atTop,DifferentiableOn ℂ (A j) U)
    (hAT:∀j,TangentOne (A j)){R:ℝ}(hR:0<R)
    (hExt:∀j,DifferentiableOn ℂ (A j) {z:ℂ|R<‖z‖}):
    c=a:=by
  obtain ⟨σ,E,hσ,hE,hEL⟩:=exists_subseq_tendstoLocallyUniformly_isQCGeometric
    hA (Ne.symm ha) (Ne.symm hc) hA0 hAa
  have hEJ:∀z,Joint (fun j=>A (σ j)) E z:=
    (actual_joint_iff_local hE.2.1.isHomeomorph.continuous).1 hEL
  have hAH':∀z∉L,∃U:Set ℂ,IsOpen U∧z∈U∧∀ᶠ j in atTop,DifferentiableOn ℂ (A (σ j)) U:=by
    intro z hz
    obtain ⟨U,hU,hzU,hH⟩:=hAH z hz
    exact ⟨U,hU,hzU,hσ.tendsto_atTop.eventually hH⟩
  obtain ⟨ζ,hζ,hAff⟩:=actual_qc_limit_null_boundary_affine hL hNull hE hEL hAH'
  have hE0:E 0=0:=tendsto_nhds_unique_of_eventuallyEq (hEJ 0).pt tendsto_const_nhds
    (Eventually.of_forall fun j=>hA0 (σ j))
  have hEa:E a=c:=tendsto_nhds_unique_of_eventuallyEq (hEJ a).pt tendsto_const_nhds
    (Eventually.of_forall fun j=>hAa (σ j))
  have hEeq:E=(fun z=>ζ*z):=funext fun z=>by rw[hAff,hE0,add_zero]
  have hζ1:=actual_tangent_one_affine_limit hR (fun j=>hAT (σ j)) (fun j=>hExt (σ j)) (hEeq ▸ hEL)
  simpa[hEeq,hζ1] using hEa.symm

end GeneralMultibrot.ActualPrimitiveCenterMarkedAffineLimit

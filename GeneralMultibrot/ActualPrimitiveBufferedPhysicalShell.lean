/- The physical positive source contour has a small outer separating
circle lying in the actual thin exterior and mapping into the same
strictly broad marked center collar. Compact boundary plus continuity
is enough, no simultaneous boundary landing or global LC needed. -/
module
public import GeneralMultibrot.ActualPrimitiveUniformPhysicalShell
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
@[expose] public section
noncomputable section
open Set Function Topology Metric
namespace GeneralMultibrot.ActualPrimitiveBufferedPhysicalShell
set_option maxHeartbeats 2800000
variable (A:ℂ≃ₜℂ){U Other Xold V:Set ℂ}{k:ℂ→ℂ}
variable (hU:IsOpen U)(hOther:IsClosed Other)
variable (hX:IsOpen Xold)(hV:IsOpen V)(hk:ContinuousOn k Xold)
variable (hW:A ''closedBall (0:ℂ) 1⊆U\Other)
variable (hThin:U\(A ''closedBall (0:ℂ) 1∪Other)⊆Xold)
variable (hBoundary:A ''sphere (0:ℂ) 1⊆Xold)
variable (hMap:MapsTo k (A ''sphere (0:ℂ) 1) V)
include hU hOther hX hV hk hW hBoundary hMap in
theorem actual_buffered_physical_shell:
    ∃r>1,A ''sphere (0:ℂ) r⊆U\(A ''closedBall (0:ℂ) 1∪Other)∧
      ∀z∈U\(A ''closedBall (0:ℂ) 1∪Other),‖A.symm z‖<r→k z∈V:=by
  let O:=(U\Other)∩(A ''ball (0:ℂ) 1∪(Xold∩k⁻¹'V))
  have hO:IsOpen O:=(hU.sdiff hOther).inter (((A.isOpenMap _ isOpen_ball)).union (hk.isOpen_inter_preimage hX hV))
  have hInside:closedBall (0:ℂ) 1⊆A ⁻¹'O:=by
    intro z hz
    refine ⟨hW (mem_image_of_mem A hz),?_⟩
    have hn:=mem_closedBall_zero_iff.1 hz
    rcases hn.lt_or_eq with hlt|he
    · exact Or.inl (mem_image_of_mem A (mem_ball_zero_iff.2 hlt))
    · have hSphere:A z∈A ''sphere (0:ℂ) 1:=mem_image_of_mem A (by simpa [mem_sphere,dist_zero_right] using he)
      exact Or.inr ⟨hBoundary hSphere,hMap hSphere⟩
  obtain ⟨δ,hδ,hD⟩:=(isCompact_closedBall (0:ℂ) 1).exists_thickening_subset_open (hO.preimage A.continuous) hInside
  let r:=1+δ/2
  have hr:1<r:=by dsimp [r];linarith
  have hR:closedBall (0:ℂ) r⊆A ⁻¹'O:=by
    intro z hz
    apply hD
    rw [thickening_closedBall hδ zero_le_one]
    exact mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans_lt (by dsimp [r];linarith))
  refine ⟨r,hr,?_,?_⟩
  · rintro y ⟨z,hz,rfl⟩
    have hN:‖z‖=r:=by simpa [mem_sphere,dist_zero_right] using hz
    have h:=hR (sphere_subset_closedBall hz)
    exact ⟨h.1.1,fun he=>he.elim
      (fun he=>by obtain ⟨x,hx,hxz⟩:=he;have he:=A.injective hxz;subst x;exact hr.not_ge (hN ▸ (mem_closedBall_zero_iff.1 hx)))
      h.1.2⟩
  · intro z hz hN
    have he:A.symm z∈closedBall (0:ℂ) r:=mem_closedBall_zero_iff.2 hN.le
    have h:=hR he
    change A (A.symm z)∈O at h
    rw [A.apply_symm_apply] at h
    exact (h.2.resolve_left (fun he=>hz.2 (Or.inl (image_mono ball_subset_closedBall he)))).2
end GeneralMultibrot.ActualPrimitiveBufferedPhysicalShell
#print axioms GeneralMultibrot.ActualPrimitiveBufferedPhysicalShell.actual_buffered_physical_shell

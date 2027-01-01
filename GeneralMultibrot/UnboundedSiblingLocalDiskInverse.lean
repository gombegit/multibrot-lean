/- A uniformly expanding local analytic return has a genuine
contracting inverse on one fixed relative disk. This will be used
at each moving periodic circle mark, not on an arbitrary model. -/
module
public import GeneralMultibrot.UnboundedActualSiblingBoundaryMark
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedSiblingLocalDiskInverse
set_option maxHeartbeats 1800000

theorem derivative_close_lower {G:ℂ→ℂ} {b:ℂ} {R L δ:ℝ}
    (hG:DifferentiableOn ℂ G (ball b R)) (hL:0<L)
    (hD:∀ w∈ball b R,‖deriv G w-(L:ℂ)‖≤δ):
    ∀ x∈ball b R,∀ y∈ball b R,(L-δ)*‖x-y‖≤‖G x-G y‖ := by
  let E:ℂ→ℂ:=fun w=>G w-(L:ℂ)*w
  have hE(w:ℂ)(hw:w∈ball b R):HasDerivAt E (deriv G w-(L:ℂ)) w:=by
    have hLin:HasDerivAt (fun z:ℂ=>(L:ℂ)*z) (L:ℂ) w:=by simpa using (hasDerivAt_id w).const_mul (L:ℂ)
    exact ((hG.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.sub hLin)
  have hD'(w:ℂ)(hw:w∈ball b R):‖deriv E w‖≤δ:=by rw [(hE w hw).deriv];exact hD _ hw
  intro x hx y hy
  have hLip:= (convex_ball b R).norm_image_sub_le_of_norm_deriv_le
    (fun w hw=>(hE w hw).differentiableAt) hD' hy hx
  have he:(L:ℂ)*(x-y)=(G x-G y)-(E x-E y):=by dsimp [E];ring
  have hh:=norm_sub_le (G x-G y) (E x-E y)
  rw [←he,norm_mul,Complex.norm_real,Real.norm_of_nonneg hL.le] at hh
  nlinarith

theorem local_disk_inverse {G:ℂ→ℂ} {b:ℂ} {R L δ:ℝ} (hR:0<R)
    (hL:0<L) (hExp:1<L-δ) (hG:DifferentiableOn ℂ G (ball b R))
    (hD:∀ w∈ball b R,‖deriv G w-(L:ℂ)‖≤δ) (hFix:G b=b):
    let r:=min (R/2) (R*(L-δ)/8)
    ∃ A:ℂ→ℂ, ContinuousOn A (ball b r) ∧ A b=b ∧
      MapsTo A (ball b r) (ball b r) ∧
      (∀ w∈ball b r,G (A w)=w) ∧
      (∀x∈ball b r,∀ y∈ball b r,‖A x-A y‖≤‖x-y‖/(L-δ)) ∧
      (∀ w∈ball b r, A w∈ball b R) := by
  let r:=min (R/2) (R*(L-δ)/8)
  have hE:0<L-δ:=zero_lt_one.trans hExp
  have hr:0<r:=lt_min (by positivity) (by positivity)
  have hrR:r<R:=(min_le_left _ _).trans_lt (by linarith)
  have hLow:=derivative_close_lower hG hL hD
  have hInj:InjOn G (ball b R):=by
    intro x hx y hy he
    have hh:=hLow x hx y hy
    rw [he,sub_self,norm_zero] at hh
    have hN:‖x-y‖=0:=by nlinarith [norm_nonneg (x-y)]
    exact sub_eq_zero.1 (norm_eq_zero.1 hN)
  have hDer:L-δ≤‖deriv G b‖:=by
    have h:=hD b (mem_ball_self hR)
    have hh:=norm_sub_le (L:ℂ) (deriv G b)
    have hN:=norm_add_le ((L:ℂ)-deriv G b) (deriv G b)
    rw [sub_add_cancel,Complex.norm_real,Real.norm_of_nonneg hL.le,norm_sub_rev] at hN
    linarith
  have hQuarter:=KoebeQuarter.quarter' hR hG hInj
  have hImage:ball b r⊆G '' ball b R:=by
    intro w hw
    apply hQuarter
    rw [hFix]
    exact ball_subset_ball ((min_le_right (R/2) (R*(L-δ)/8)).trans (by nlinarith [mul_le_mul_of_nonneg_left hDer hR.le])) hw
  classical
  let A:ℂ→ℂ:=fun w=>if hw:w∈ball b r then Classical.choose (hImage hw) else b
  have hInv(w:ℂ)(hw:w∈ball b r):A w∈ball b R ∧ G (A w)=w:=by
    dsimp [A]
    rw [dif_pos hw]
    exact Classical.choose_spec (hImage hw)
  have hA0:A b=b:=hInj (hInv b (mem_ball_self hr)).1 (mem_ball_self hR)
    ((hInv b (mem_ball_self hr)).2.trans hFix.symm)
  have hBound(x:ℂ)(hx:x∈ball b r)(y:ℂ)(hy:y∈ball b r):
      ‖A x-A y‖≤‖x-y‖/(L-δ):=by
    have hh:=hLow (A x) (hInv x hx).1 (A y) (hInv y hy).1
    rw [(hInv x hx).2,(hInv y hy).2] at hh
    exact (le_div_iff₀ hE).2 (by linarith)
  have hMaps:MapsTo A (ball b r) (ball b r):=by
    intro x hx
    have hh:=hBound x hx b (mem_ball_self hr)
    rw [hA0] at hh
    rw [mem_ball_iff_norm] at hx ⊢
    exact hh.trans_lt ((div_lt_iff₀ hE).2 (by nlinarith [mul_pos hr (sub_pos.2 hExp)]))
  have hLip:LipschitzOnWith (Real.toNNReal ((L-δ)⁻¹)) A (ball b r):=by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm,dist_eq_norm,Real.coe_toNNReal _ (inv_nonneg.2 hE.le),mul_comm ((L-δ)⁻¹),←div_eq_mul_inv]
    exact hBound x hx y hy
  exact ⟨A,hLip.continuousOn,hA0,hMaps,fun w hw=>(hInv w hw).2,hBound,fun w hw=>(hInv w hw).1⟩

end GeneralMultibrot.UnboundedSiblingLocalDiskInverse

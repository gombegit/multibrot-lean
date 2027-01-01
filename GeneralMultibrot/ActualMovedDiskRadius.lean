/- Private GeneralMultibrot research development.
Quantitative based-disk radius transport by a short genuine deck loop.
-/
module
public import GeneralMultibrot.MotionMarkedLoopTransport
public import GeneralMultibrot.ActualMarkedMotionFamily

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.Slod GeneralMultibrot.MotionMarkedLoopTransport
namespace GeneralMultibrot.ActualMovedDiskRadius
set_option maxHeartbeats 700000

/-- A uniformly short deck loop cannot start in the smaller disk
if the covering is injective on the larger disk. -/
theorem no_short_deck_in_smaller_disk {P : ℂ → ℂ} {k a₀ a N : ℝ}
    (hk : 0<k) (ha₀ : 0<a₀) (ha : 2*Real.exp N*a₀≤a) (ha' : a₀≤a)
    (hInj : InjOn P (ball 0 (1-a₀/k))) {u v : ℂ}
    (hu : ‖u‖<1-a/k) (hu1 : ‖u‖<1) (hv : ‖v‖<1) (hd : dd v u≤N)
    (he : P v=P u) : v=u := by
  have hEu : Real.exp (dd 0 u)=Pick.E u := exp_dd_zero hu1
  have hEv : Real.exp (dd 0 v)=Pick.E v := exp_dd_zero hv
  have htri : dd 0 v≤dd 0 u+dd v u := by
    rw [dd_comm v u];exact dd_tri (by simp) hu1 hv
  have hE : Pick.E v≤Pick.E u*Real.exp N := by
    have ht := Real.exp_le_exp.mpr (htri.trans (show dd 0 u+dd v u≤dd 0 u+N by linarith))
    rw [hEv,Real.exp_add,hEu] at ht
    exact ht
  have hu0 : 0<1-‖u‖ := by linarith
  have hv0 : 0<1-‖v‖ := by linarith
  have hL : 1/(1-‖v‖)≤Pick.E v := by
    unfold Pick.E
    gcongr
    linarith [norm_nonneg v]
  have hR : Pick.E u≤2/(1-‖u‖) := by
    unfold Pick.E
    gcongr
    linarith
  have hbound := hL.trans (hE.trans (mul_le_mul_of_nonneg_right hR (Real.exp_pos _).le))
  have hdiff : 1-‖u‖≤2*Real.exp N*(1-‖v‖) := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ hv0 hu0] at hbound
    simpa [mul_assoc,mul_comm,mul_left_comm] using hbound
  have hsmall : a/k<1-‖u‖ := by linarith
  have hmin : a₀/k<1-‖v‖ := by
    have hp : 0<2*Real.exp N := by positivity
    have hb : (2*Real.exp N)*(a₀/k)≤a/k := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right ha hk.le
    exact lt_of_mul_lt_mul_left (hb.trans_lt (hsmall.trans_le hdiff)) (by positivity)
  have hu' : ‖u‖<1-a₀/k := by
    have := div_le_div_of_nonneg_right ha' hk.le
    linarith
  have hv' : ‖v‖<1-a₀/k := by linarith
  exact hInj (mem_ball_zero_iff.mpr hv') (mem_ball_zero_iff.mpr hu') he

/-- The moved physical image of the smaller based disk cannot meet a
contour on which genuine short-loop transport is available. -/
theorem moved_disk_avoids_loop_contour {W : ℤ → ℂ → ℂ} {M : Motion} {P : ℂ → ℂ}
    {μ μ₁ η R : ℝ} (hμμ : μ∈Icc 0 μ₁) (hμ : μ₁<1)
    (hη : 0<η) (hR : 0<R)
    (hM : ∀ s∈ball (0:ℂ) 1,∀ i,M.H s (W i 0)=W i s)
    (hP : Univ (range fun i=>W i 0)ᶜ P) :
    ∃ N : ℕ,∀ {k a₀ a : ℝ},0<k→0<a₀→2*Real.exp N*a₀≤a→a₀≤a→
      InjOn P (ball 0 (1-a₀/k))→∀ {C : Set ℂ},
      (∀ p∈C,∃ i : ℤ,∃ δ : ℝ,0<δ ∧ ‖p-W i μ‖≤R*δ ∧
        ∀ j,η*δ≤|‖W j μ-W i μ‖-‖p-W i μ‖|)→
      Disjoint ((fun u=>M.H μ (P u)) '' ball 0 (1-a/k)) C := by
  obtain ⟨N,hN⟩ := transport GeneralMultibrot.ElementarySchottkyConsequences.schottky hμ hη hR
  refine ⟨N,?_⟩
  intro k a₀ a hk ha₀ ha ha' hi C hC
  apply Set.disjoint_left.2
  rintro p ⟨u,hu,rfl⟩ hp
  obtain ⟨i,δ,hδ,hp',hj⟩ := hC _ hp
  have hu' : ‖u‖<1-a/k := mem_ball_zero_iff.mp hu
  have ha0 : 0<a := ha₀.trans_le ha'
  have hu1 : ‖u‖<1 := hu'.trans_le (by linarith [div_pos ha0 hk])
  obtain ⟨v,hv,hvu,he,hdd⟩ := hN W M P hM hP μ hμμ _ i δ hδ hp' hj u hu1 rfl
  exact hvu (no_short_deck_in_smaller_disk hk ha₀ ha ha' hi hu' hu1 hv hdd he)

end GeneralMultibrot.ActualMovedDiskRadius

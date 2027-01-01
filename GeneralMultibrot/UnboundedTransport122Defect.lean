/- Degree-neutral defect comparison and half-plane geometry from
Kurik Transport122 §3, pinned 1927e00d, Apache-2.0. -/
module
public import GeneralMultibrot.UnboundedCenterPick
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
namespace GeneralMultibrot.UnboundedTransport122Defect
set_option maxHeartbeats 1000000

lemma defect_cmp {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (ball 0 1)) (hm : MapsTo h (ball 0 1) (ball 0 1)) {z : ℂ} (hz : ‖z‖ ≤ 1 / 3) :
    1 - ‖h z‖ ≤ 5 / 2 * (1 - ‖h 0‖) ∧ 1 - ‖h 0‖ ≤ 5 / 2 * (1 - ‖h z‖) := by
  have hm' : ∀ z : ℂ, ‖z‖ < 1 → ‖h z‖ < 1 := fun z hz => mem_ball_zero_iff.1 (hm (mem_ball_zero_iff.2 hz))
  have hz1 : ‖z‖ < 1 := by linarith
  have h0 := norm_nonneg z
  have h1 := GeneralMultibrot.UnboundedCenterPick.pick hd hm' hz1 (v := 0) (by simp)
  simp only [norm_zero, sub_zero] at h1
  have p1 := GeneralMultibrot.UnboundedCenterPick.pos (hm' z hz1); have p2 := GeneralMultibrot.UnboundedCenterPick.pos (hm' 0 (by simp))
  set X := (1 - ‖h z‖ ^ 2) * (1 - ‖h 0‖ ^ 2)
  have hX : 0 < X := mul_pos p1 p2
  have h2 : ‖h z - h 0‖ ^ 2 ≤ 1 / 8 * X := by
    have h3 : ‖z‖ ^ 2 ≤ 1 / 9 := by nlinarith
    have h4 : ‖h z - h 0‖ ^ 2 * (8 / 9) ≤ ‖h z - h 0‖ ^ 2 * ((1 - ‖z‖ ^ 2) * (1 - 0 ^ 2)) := by gcongr; linarith
    have h5 : ‖z‖ ^ 2 * X ≤ 1 / 9 * X := by gcongr
    linarith
  constructor
  · have := GeneralMultibrot.UnboundedCenterPick.defect_le (hm' z hz1) (hm' 0 (by simp)) (T := 1 / 8) (by norm_num) h2
    linarith
  · have := GeneralMultibrot.UnboundedCenterPick.defect_le (hm' 0 (by simp)) (hm' z hz1) (T := 1 / 8) (by norm_num) (by rw [norm_sub_rev, mul_comm (1 - ‖h 0‖ ^ 2)]; exact h2)
    linarith

/-- the left half-plane, the universal cover `s ↦ e^s` of the punctured disk -/
def Lh : Set ℂ := {s | s.re < 0}

lemma isOpen_Lh : IsOpen Lh := isOpen_lt continuous_re continuous_const

lemma exp_mem {s : ℂ} (hs : s ∈ Lh) : exp s ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_exp]; exact Real.exp_lt_one_iff.2 hs

/-- `s + σ z`, `σ = |Re s|`, `|z| < 1`, is in the half-plane -/
lemma add_mem_Lh {s z : ℂ} (hs : s ∈ Lh) (hz : z ∈ ball (0 : ℂ) 1) : s + ((-s.re : ℝ) : ℂ) * z ∈ Lh := by
  have h1 : s.re < 0 := hs
  have h2 := (abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz)
  have h3 := (abs_lt.1 h2).2
  change (s + ((-s.re : ℝ) : ℂ) * z).re < 0
  rw [add_re, re_ofReal_mul]; nlinarith


end GeneralMultibrot.UnboundedTransport122Defect

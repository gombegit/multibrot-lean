/- Unit-circle cluster separation certifies a single fixed-mark gap
for every slow phase, even when the orbit and fixed marks approach
the boundary singular direction. -/
module
public import GeneralMultibrot.UnboundedSiblingCircleTracking
public import GeneralMultibrot.ActualCoLandingPeriod
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedSiblingCircleGap
open UnboundedSiblingCircleLift UnboundedSiblingCircleExpansion UnboundedSiblingCircleTracking
open ActualDynamicalRayOrder ActualCoLandingPeriod
set_option maxHeartbeats 2000000

lemma phase_chord {x:ℝ} (hx:0≤x) (hx1:x≤1):
    ‖phaseAngle x-1‖=2*Real.sin (π*x):=by
  unfold phaseAngle
  rw [mul_comm _ I,Complex.norm_exp_I_mul_ofReal_sub_one]
  have he:(2*π*x)/2=π*x:=by ring
  rw [he,Real.norm_of_nonneg (mul_nonneg (by norm_num)
    (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])))]

theorem cluster_gap_interval {a b c R:ℝ} (ha:0≤a) (hab:a≤b) (hbc:b≤c) (hc:c≤1)
    (hA:R<‖phaseAngle a-1‖) (hC:R<‖phaseAngle c-1‖):
    R<‖phaseAngle b-1‖ := by
  rw [phase_chord ha (hab.trans (hbc.trans hc))] at hA
  rw [phase_chord (ha.trans hab) (hbc.trans hc)]
  rw [phase_chord (ha.trans (hab.trans hbc)) hc] at hC
  by_cases hb:b≤1/2
  · have hSin:=Real.strictMonoOn_sin.monotoneOn
      (show π*a∈Icc (-(π/2)) (π/2) from ⟨by nlinarith [Real.pi_pos],by nlinarith [Real.pi_pos]⟩)
      (show π*b∈Icc (-(π/2)) (π/2) from ⟨by nlinarith [Real.pi_pos],by nlinarith [Real.pi_pos]⟩)
      (mul_le_mul_of_nonneg_left hab Real.pi_pos.le)
    linarith
  · have hSin:=Real.strictMonoOn_sin.monotoneOn
      (show π*(1-c)∈Icc (-(π/2)) (π/2) from ⟨by nlinarith [Real.pi_pos],by nlinarith [Real.pi_pos]⟩)
      (show π*(1-b)∈Icc (-(π/2)) (π/2) from ⟨by nlinarith [Real.pi_pos],by nlinarith [Real.pi_pos]⟩)
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hbc 1) Real.pi_pos.le)
    have he(y:ℝ):Real.sin (π*(1-y))=Real.sin (π*y):=by rw [mul_sub,mul_one,Real.sin_pi_sub]
    rw [he,he] at hSin
    linarith

/-- If every fixed unit-circle mark lies in the same small physical
cluster and all selected angles avoid it, they belong to a single
actual consecutive gap of fixed lifts. -/
theorem all_selected_in_fixed_gap {d:ℕ} (hd:2≤d) (θ:ℝ) (t:Ico (0:ℝ) 1)
    {R:ℝ} (hR:0≤R) (X:Set ℝ) (hX:X.Nonempty) (hRange:X⊆Icc 0 1)
    (hOut:∀ x∈X,R<‖phaseAngle x-1‖)
    (hFixed:∀ j:ℤ,‖phaseAngle (markLift hd (q:=1) one_pos θ t j)-1‖≤R):
    ∃ j:ℤ,∀ x∈X,markLift hd (q:=1) one_pos θ t j<x ∧
      x<markLift hd (q:=1) one_pos θ t (j+1) := by
  obtain ⟨x,hx⟩:=hX
  let f:=displacement d 1 θ t
  let j:ℤ:=⌊f x⌋
  have hj0:(j:ℝ)≤f x:=Int.floor_le _
  have hj1:f x<(j:ℝ)+1:=Int.lt_floor_add_one _
  have hMono:StrictMono f:=displacement_strictMono hd θ t.2.1 t.2.2 one_pos
  have hLow:f (markLift hd (q:=1) one_pos θ t j)=j:=markLift_eq hd one_pos θ t j
  have hHigh:f (markLift hd (q:=1) one_pos θ t (j+1))=(j:ℝ)+1:=by rw [show f=displacement d 1 θ t from rfl,markLift_eq];push_cast;rfl
  have hxL:markLift hd (q:=1) one_pos θ t j<x:=by
    apply lt_of_le_of_ne (hMono.le_iff_le.1 (by rw [hLow];exact hj0))
    intro he
    exact (not_lt_of_ge (hFixed j)) (he ▸ hOut x hx)
  have hxH:x<markLift hd (q:=1) one_pos θ t (j+1):=hMono.lt_iff_lt.1 (by rwa [hHigh])
  refine ⟨j,?_⟩
  intro y hy
  constructor
  · by_contra! hbad
    have hGap:=cluster_gap_interval (hRange hy).1 hbad hxL.le (hRange hx).2 (hOut y hy) (hOut x hx)
    exact (not_lt_of_ge (hFixed j)) hGap
  · by_contra! hbad
    have hGap:=cluster_gap_interval (hRange hx).1 hxH.le hbad (hRange hy).2 (hOut x hx) (hOut y hy)
    exact (not_lt_of_ge (hFixed (j+1))) hGap

end GeneralMultibrot.UnboundedSiblingCircleGap

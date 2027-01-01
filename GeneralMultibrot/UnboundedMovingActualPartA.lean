/- Actual part A of source Lemma 7.2: any genuine marked moving
lift has uniform radial hyperbolic displacement on the circle. -/
module
public import GeneralMultibrot.UnboundedMovingActualMoved
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedMovingActualStep GeneralMultibrot.UnboundedMovingActualConf
open GeneralMultibrot.UnboundedMovingCircles GeneralMultibrot.UnboundedMovingActualMoved
open GeneralMultibrot.UnboundedMotionLiftCompare GeneralMultibrot.UnboundedMotionDisplaceAux
open GeneralMultibrot.UnboundedMotionRelativeQI GeneralMultibrot.Slod
namespace GeneralMultibrot.UnboundedMovingActualPartA
set_option maxHeartbeats 1000000

theorem actual_partA {C C₂ ε b R:ℝ}(hC:1≤C)(hQ:ActualMotionQI C)(hC₂:1≤C₂)
    {ι:Type*}{d k nm:ℕ}{c:ℂ→ℂ}{w:ι→ℂ→ℂ}{a:ℤ→ℂ→ℂ}{W:Finset ℂ}{s:ℂ}
    {P Q:ℤ→ℂ→ℂ}{M:Motion}{h g:ℤ→ℂ→ℂ}(D:Step d k nm c w a W s P Q ε M)
    (T:Moved C (relativeBound hC) C₂ ε b R nm s P Q M h g){M':Motion}
    (hW:∀t∈ball (0:ℂ) 1,∀x∈W,M.H t x=M'.H t x){i:ℤ}
    (hA:∀t∈ball (0:ℂ) 1,M.H t (a i 0)=M'.H t (a i 0)){h':ℂ→ℂ}
    (hh':Lift (P i) (Q i) (M'.H s) h'){u:ℂ}(hu:‖u‖=1-b):
    |dD (h' u) 0-Real.log (1/b)|≤relativeBound hC+Real.log (2*C₂^2):=by
  have hR2 := T.R_lt
  have hb0' := T.b_pos
  have huD : u ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hu]; linarith
  have hzD : ‖(0 : ℂ)‖ < 1 := by simp
  have hSet:M'.H s '' (W:Set ℂ)=M.H s '' (W:Set ℂ):=
    image_congr fun x hx=>(hW s D.s_mem x hx).symm
  have c1:dD (h' u) (h i u)≤relativeBound hC:=by
    rw [dD_eq_dd]
    exact (Classical.choose_spec (actual_relative_motion_lifts hC)).2 M' M W s _ _ (P i) (Q i) h' (h i)
      D.hs (fun t ht x hx=>(hW t ht x hx).symm) (fun t ht=>(hA t ht).symm)
      (by rw [←hA s D.s_mem,D.aM i s D.s_mem])
      (D.cf.based i) (hSet.symm ▸ D.based' i) hh' (T.lift i)
      (hQ M' W s _ _ (P i) (Q i) h' D.hs (D.cf.based i) (hSet.symm ▸ D.based' i) hh')
      (hQ M W s _ _ (P i) (Q i) (h i) D.hs (D.cf.based i) (D.based' i) (T.lift i))
      u huD
  have hu1 := mem_D.1 (hh'.maps u huD)
  have hu2 := mem_D.1 ((T.lift i).maps u huD)
  have c2 := dD_tri hu1 hu2 hzD
  have c3 := dD_tri hu2 hu1 hzD
  rw [dD_comm (h i u) (h' u)] at c3
  obtain ⟨c4, c5⟩ := dD_zero_bounds hu2
  obtain ⟨r1, r2⟩ := T.out i u hu
  have hpos : 0 < 1 - ‖h i u‖ := by linarith
  have c6 : Real.log (2 / (1 - ‖h i u‖)) ≤ Real.log (1 / b) + Real.log (2 * C₂ ^ 2) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    rw [one_div_mul_eq_div, div_le_div_iff₀ hpos T.b_pos]
    have : b ≤ C₂ * (C₂ * (1 - ‖h i u‖)) := T.bR.trans (by gcongr)
    nlinarith
  have c7 : Real.log (1 / b) - Real.log (2 * C₂ ^ 2) ≤ Real.log (1 / (1 - ‖h i u‖)) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    rw [div_div, div_le_div_iff₀ (by positivity) hpos]
    have h3 : 1 - ‖h i u‖ ≤ C₂ * b := by linarith [T.Rb]
    nlinarith [mul_pos T.b_pos (show 0 < C₂ by linarith)]
  rw [abs_le]; constructor <;> linarith


end GeneralMultibrot.UnboundedMovingActualPartA

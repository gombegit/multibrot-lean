/- True noncritical phase comparison of equipotential radii. Combine
the critical phase Eq81 estimate (when available) with this exact
depth shift; constants do not change with the phase j. -/
module
public import GeneralMultibrot.UnboundedActualRadiusDelayStep
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.CenterPhaseJordan GeneralMultibrot.CenterInternalFixedMarks
open GeneralMultibrot.UnboundedActualRadiusDelayStep GeneralMultibrot.UnboundedEquipotentialRiemann
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.LittleCycleDynamics
namespace GeneralMultibrot.UnboundedActualRadiusPhaseShift
set_option maxHeartbeats 1800000

lemma actual_noncritical_phase_to_critical {d n:ℕ} {c:ℂ} (G:MarkedPhaseFamily d n c)
    {j:ℕ} (hj:0<j) (hjn:j<n):
    ∀u∈ball (0:ℂ) 1,(criticalIter d c)^[n-j] (G.H j u)=G.H 0 u:=by
  intro u hu
  have htail:∀ k l:ℕ,1≤l→l+k≤n→(criticalIter d c)^[k] (G.H l u)=G.H (l+k) u:=by
    intro k
    induction k with
    | zero=>simp
    | succ k ih=>
      intro l hl hlk
      rw [iterate_succ_apply',ih l hl (by omega)]
      exact G.step (l+k) ⟨by omega,by omega⟩ u (ball_subset_closedBall hu)
  rw [htail (n-j) j (by omega) (by omega),show j+(n-j)=n by omega,G.periodic]

/-- Coordinate-independent radius monotonicity under any actual
holomorphic map with prescribed basepoints. -/
lemma radius_mul_le {U V:Set ℂ} {z w:ℂ} (hV:IsOpen V) (hw:w∈V)
    (A:DiskCoordinates U z) (B:DiskCoordinates V w) {F:ℂ→ℂ}
    (hF:Differentiable ℂ F) (hMap:MapsTo F U V) (hBase:F z=w):
    ‖deriv F z‖*‖deriv A.φ 0‖≤‖deriv B.φ 0‖:=by
  let f:ℂ→ℂ:=fun u=>B.ψ (F (A.φ u))
  have hf:DifferentiableOn ℂ f (ball 0 1):=
    B.ψd.comp (hF.differentiableOn.comp A.φd (mapsTo_univ _ _)) (fun u hu=>hMap (A.φb.mapsTo hu))
  have hfM:MapsTo f (ball 0 1) (ball 0 1):=B.ψb.mapsTo.comp (hMap.comp A.φb.mapsTo)
  have hf0:f 0=0:=by dsimp [f];rw [A.φ0,hBase];exact B.ψ0
  have hψ:HasDerivAt B.ψ (deriv B.ψ w) (F (A.φ 0)):=by rw [A.φ0,hBase];exact (B.ψd.differentiableAt (hV.mem_nhds hw)).hasDerivAt
  have hD:deriv f 0=deriv B.ψ w*(deriv F z*deriv A.φ 0):=by
    have hFD:HasDerivAt F (deriv F z) (A.φ 0):=by rw [A.φ0];exact (hF z).hasDerivAt
    exact (hψ.comp 0 (hFD.comp 0 (A.φd.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt)).deriv
  have hh:=Complex.norm_deriv_le_div_of_mapsTo_ball (R₂:=1) hf
    (fun u hu=>by rw [hf0];exact ball_subset_closedBall (hfM hu)) one_pos
  rw [div_one,hD,norm_mul,norm_mul,DiskCoordinates.inverse_derivative_norm hV hw B,
    one_div_mul_eq_div,div_le_one (norm_pos_iff.2 (ProperExterior.deriv_ne_zero_of_injOn isOpen_ball B.φd B.φb.injOn (mem_ball_self one_pos)))] at hh
  exact hh

/-- The true radius delay in a noncritical phase is bounded by the
critical-phase delay at the appropriately shifted larger Green
height, with exact shift n−j. -/
theorem actual_phase_radius_shift {d n:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c n)
    (G:MarkedPhaseFamily d n c) {j:ℕ} (hj:0<j) (hjn:j<n) {t:ℝ} (ht:0<t)
    (A:DiskCoordinates {z:ℂ|greenPotential d c z<t} (orbitPoint d c 0 j))
    (B:DiskCoordinates {z:ℂ|greenPotential d c z<(d:ℝ)^(n-j)*t} 0):
    Real.log (‖deriv A.φ 0‖/‖deriv (G.H j) 0‖)≤
      Real.log (‖deriv B.φ 0‖/‖deriv (G.H 0) 0‖):=by
  let z:=orbitPoint d c 0 j
  let F:ℂ→ℂ:=(criticalIter d c)^[n-j]
  let U:={w:ℂ|greenPotential d c w<t}
  let V:={w:ℂ|greenPotential d c w<(d:ℝ)^(n-j)*t}
  have hFT:MapsTo F U V:=by
    intro w hw
    change greenPotential d c ((criticalIter d c)^[n-j] w)<_
    rw [greenPotential_iterate d hd]
    exact mul_lt_mul_of_pos_left hw (by positivity)
  have hBase:F z=0:=by
    change (criticalIter d c)^[n-j] ((criticalIter d c)^[j] 0)=0
    rw [←iterate_add_apply,show n-j+j=n by omega]
    exact hc.periodic.2
  have hlev:0<(d:ℝ)^(n-j)*t:=by positivity
  have hVo:IsOpen V:=(actual_green_sublevel_properties hd hc.mem_multibrotSet hlev).1
  have h0V:(0:ℂ)∈V:=by change greenPotential d c 0<_;rw [greenPotential_zero_of_mem hd hc.mem_multibrotSet];exact hlev
  have hRad:=radius_mul_le hVo h0V A B (iterate_holo d c (n-j)) hFT hBase
  obtain ⟨Cj,hCj⟩:=G.chart j hjn.le
  obtain ⟨C0,hC0⟩:=G.chart 0 (Nat.zero_le _)
  have hHj:DifferentiableOn ℂ (G.H j) (ball 0 1):=by rw [hCj];exact Cj.holo
  have hH0:DifferentiableOn ℂ (G.H 0) (ball 0 1):=by rw [hC0];exact C0.holo
  have hHjb:G.H j 0=z:=by rw [hCj];exact Cj.base
  have hdF:HasDerivAt F (deriv F z) (G.H j 0):=by rw [hHjb];exact ((iterate_holo d c (n-j)) z).hasDerivAt
  have hD:=hdF.comp 0 (hHj.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
  have hEq:deriv F z*deriv (G.H j) 0=deriv (G.H 0) 0:=hD.unique
    (((hH0.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt).congr_of_eventuallyEq
      ((isOpen_ball.eventually_mem (mem_ball_self one_pos)).mono (fun w hw=>actual_noncritical_phase_to_critical G hj hjn w hw)))
  have hNorm:=congrArg norm hEq
  rw [norm_mul] at hNorm
  have hr:0<‖deriv (G.H j) 0‖:=norm_pos_iff.2 (ProperExterior.deriv_ne_zero_of_injOn isOpen_ball hHj (by rw [hCj];exact Cj.bijInner.injOn) (mem_ball_self one_pos))
  have hr0:0<‖deriv (G.H 0) 0‖:=norm_pos_iff.2 (ProperExterior.deriv_ne_zero_of_injOn isOpen_ball hH0 (by rw [hC0];exact C0.bijInner.injOn) (mem_ball_self one_pos))
  have hA:0<‖deriv A.φ 0‖:=norm_pos_iff.2 (ProperExterior.deriv_ne_zero_of_injOn isOpen_ball A.φd A.φb.injOn (mem_ball_self one_pos))
  have hDpos:0<‖deriv F z‖:=by rw [←hNorm] at hr0;exact pos_of_mul_pos_left hr0 hr.le
  apply Real.log_le_log (div_pos hA hr)
  rw [div_le_div_iff₀ hr hr0,←hNorm]
  have hRad':‖deriv F z‖*‖deriv A.φ 0‖≤‖deriv B.φ 0‖:=hRad
  calc
    _=(‖deriv F z‖*‖deriv A.φ 0‖)*‖deriv (G.H j) 0‖:=by ring
    _≤_:=mul_le_mul_of_nonneg_right hRad' hr.le

end GeneralMultibrot.UnboundedActualRadiusPhaseShift

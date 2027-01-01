/- Exact energy control of a physical ordinary exterior cutoff.
All constants depend on the selected round radius only, not on K. -/
module
public import GeneralMultibrot.ActualRoundExteriorCutoff
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped Real ENNReal ContDiff ComplexConjugate
open GeneralMultibrot
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalGauss
open GeneralMultibrot.ExteriorWinding (exterior)
open GeneralMultibrot.UnboundedCuspTheory (lintegral_image_holo)
namespace GeneralMultibrot.ActualCircleEnergySeparation

def roundEnergyBound (R L:ℝ):ℝ:=
  (2*R*L/((R^2-1)/2))^2*(volume (closedBall (0:ℂ) R)).toReal

theorem roundStep_grad_bound {R L:ℝ}(hR:1<R)(hL0:0≤L)
    (hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L)
    {w:ℂ}(hw:‖w‖≤R):
    ‖W (roundStep R) w‖≤2*R*L/((R^2-1)/2):=by
  let b:=(R^2-1)/2
  have hb:0<b:=by dsimp [b];nlinarith
  let f:ℝ→ℝ:=fun t=>Real.smoothTransition ((R^2-t)/b)
  have hD:HasDerivAt (fun t:ℝ=>(R^2-t)/b) (-1/b) (‖w‖^2):=by
    exact ((hasDerivAt_id' (‖w‖^2)).const_sub (R^2)).div_const b
  have hs:ContDiff ℝ 1 Real.smoothTransition:=Real.smoothTransition.contDiff
  have hf:HasDerivAt f (deriv Real.smoothTransition ((R^2-‖w‖^2)/b)*(-1/b)) (‖w‖^2):=
    ((hs.differentiable (by simp) _).hasDerivAt.comp _ hD)
  have hN:=W_norm_sq (hasDerivAt_id w)
  change W (fun x=>‖x‖^2) w=2*conj w*1 ∧ DifferentiableAt ℝ (fun x=>‖x‖^2) w at hN
  rw [show roundStep R=fun x=>f (‖x‖^2) by rfl,W_real hN.2 hf,hN.1]
  simp only [norm_mul,Complex.norm_real,Complex.norm_conj,norm_one,mul_one,
    Real.norm_eq_abs,abs_mul,abs_div,abs_neg,abs_one,abs_of_pos hb]
  rw [show ‖(2:ℂ)‖=2 by norm_num]
  have hV:=hL ((R^2-‖w‖^2)/b)
  change |deriv Real.smoothTransition ((R^2-‖w‖^2)/b)|≤L at hV
  calc
    _≤L*(1/b)*(2*R):=mul_le_mul
      (mul_le_mul_of_nonneg_right hV (by positivity))
      (mul_le_mul_of_nonneg_left hw (by norm_num)) (by positivity) (by positivity)
    _=2*R*L/b:=by ring

theorem roundStep_grad_zero_out {R:ℝ}(hR:1<R){w:ℂ}(hw:R<‖w‖):
    W (roundStep R) w=0:=by
  have he:roundStep R=ᶠ[𝓝 w] fun _=>0:=by
    filter_upwards [continuous_norm.continuousAt.eventually_const_lt hw] with z hz
    exact roundStep_zero hR hz.le
  rw [W_congr he,W_const]

theorem actual_roundStep_energy {R L:ℝ}(hR:1<R)(hL0:0≤L)
    (hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    (∫⁻w,ENNReal.ofReal (‖W (roundStep R) w‖^2))≤ENNReal.ofReal (roundEnergyBound R L):=by
  have hR0:0<R:=one_pos.trans hR
  have hs:0<(R^2-1)/2:=by nlinarith
  let g:ℂ→ℝ≥0∞:=fun z=>ENNReal.ofReal (‖W (roundStep R) z‖^2)
  let C:=closedBall (0:ℂ) R
  have hSupp:Function.support g⊆C:=by
    intro z hz
    by_contra! h
    exact hz (by simp [g,roundStep_grad_zero_out hR (not_le.1 (fun H=>h (mem_closedBall_zero_iff.2 H)))])
  change (∫⁻z,g z)≤_
  rw [←setLIntegral_eq_of_support_subset hSupp]
  calc
    _≤∫⁻z in C,ENNReal.ofReal ((2*R*L/((R^2-1)/2))^2):=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
        (roundStep_grad_bound hR hL0 hL (mem_closedBall_zero_iff.1 hz)) 2)
    _=ENNReal.ofReal (roundEnergyBound R L):=by
      rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,
        roundEnergyBound,ENNReal.ofReal_mul (sq_nonneg _),
        ENNReal.ofReal_toReal ((isCompact_closedBall (0:ℂ) R).measure_lt_top.ne)]
      
theorem actual_round_physical_cut_grad_zero {K:Set ℂ}{φ θ:ℂ→ℂ}
    (E:ExteriorPair K φ θ){R:ℝ}(hR:1<R){z:ℂ}(hz:z∈K):
    W (roundPhysicalCut K θ R) z=0:=by
  have hS:1<Real.sqrt ((R^2+1)/2):=by
    apply (Real.lt_sqrt (by norm_num)).2;nlinarith
  have he:roundPhysicalCut K θ R=ᶠ[𝓝 z] fun _=>1:=by
    filter_upwards [E.near hz hS] with w hw
    by_cases hk:w∈K
    · simp [roundPhysicalCut,hk]
    · rw [roundPhysicalCut,if_neg hk]
      apply roundStep_one hR
      exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 (hw hk).le |>.trans
        (Real.sq_sqrt (by nlinarith :0≤(R^2+1)/2)).le
  rw [W_congr he,W_const]

theorem actual_round_physical_cut_grad_transport {K:Set ℂ}{φ θ:ℂ→ℂ}
    (hK:IsCompact K)(E:ExteriorPair K φ θ){R:ℝ}(hR:1<R){w:ℂ}(hw:w∈exterior):
    W (roundPhysicalCut K θ R) (φ w)*deriv φ w=W (roundStep R) w:=by
  have ho:IsOpen exterior:=isOpen_lt continuous_const continuous_norm
  have hφ:HasDerivAt φ (deriv φ w) w:=(E.phi_diff.differentiableAt (ho.mem_nhds hw)).hasDerivAt
  have hV:=actual_round_physical_cut_contDiff hK E hR
  rw [←W_comp hφ ((hV.differentiable (by simp)) _)]
  apply W_congr
  filter_upwards [ho.mem_nhds hw] with z hz
  change roundPhysicalCut K θ R (φ z)=roundStep R z
  rw [roundPhysicalCut,if_neg (E.phi_maps hz),E.left z hz]

theorem actual_round_physical_cut_energy {K:Set ℂ}{φ θ:ℂ→ℂ}
    (hK:IsCompact K)(E:ExteriorPair K φ θ){R L:ℝ}(hR:1<R)(hL0:0≤L)
    (hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    (∫⁻z,ENNReal.ofReal (‖W (roundPhysicalCut K θ R) z‖^2))
      ≤ENNReal.ofReal (roundEnergyBound R L):=by
  let g:ℂ→ℝ≥0∞:=fun z=>ENNReal.ofReal (‖W (roundPhysicalCut K θ R) z‖^2)
  have hSupp:Function.support g⊆Kᶜ:=by
    intro z hz H
    exact hz (by simp [g,actual_round_physical_cut_grad_zero E hR H])
  have ho:IsOpen exterior:=isOpen_lt continuous_const continuous_norm
  have hIm:φ '' exterior=Kᶜ:=by
    refine E.phi_maps.image_subset.antisymm ?_
    intro z hz
    exact ⟨θ z,E.theta_maps hz,E.right z hz⟩
  change (∫⁻z,g z)≤_
  rw [←setLIntegral_eq_of_support_subset hSupp,←hIm,
    lintegral_image_holo ho.measurableSet
      (fun z hz=>E.phi_diff.differentiableAt (ho.mem_nhds hz)) E.phi_inj]
  calc
    _=(∫⁻w in exterior,ENNReal.ofReal (‖W (roundStep R) w‖^2)):=by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem ho.measurableSet] with w hw
      simp only [g]
      rw [←ENNReal.ofReal_mul (sq_nonneg _),mul_comm,←mul_pow,←norm_mul,
        actual_round_physical_cut_grad_transport hK E hR hw]
    _≤_ := (setLIntegral_le_lintegral _ _).trans (actual_roundStep_energy hR hL0 hL)

end GeneralMultibrot.ActualCircleEnergySeparation

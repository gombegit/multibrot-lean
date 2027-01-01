/- Uniform reciprocal-log physical side transfer, including both true components. -/
module
public import GeneralMultibrot.UnboundedParentSide
public import GeneralMultibrot.ActualLogParameterChartMatch
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedActualReciprocalSideTransfer
open UnboundedParameterChart UnboundedMarkedMultiplierCover
set_option maxHeartbeats 1200000

theorem log_chart_coincidence {R : ℝ} (hR : 0<R) {P Q C : ℂ→ℂ}
    (h1 : P 1=Q 1)
    (hP : EqOn C (fun w=>P (1+Complex.exp w)) (logHalfPlane R))
    (hQ : EqOn C (fun w=>Q (1+Complex.exp w)) (logHalfPlane R)) :
    EqOn P Q (ball (1:ℂ) R) := by
  intro μ hμ
  rcases eq_or_ne μ 1 with rfl|hne
  · exact h1
  · let w := Complex.log (μ-1)
    have hz : μ-1≠0 := sub_ne_zero.2 hne
    have hμN := mem_ball_iff_norm.1 hμ
    have hwe : Complex.exp w=μ-1 := Complex.exp_log hz
    have hw : w∈logHalfPlane R := (logHalfPlane_mem_iff hR w).2 (hwe ▸ hμN)
    have h := (hP hw).symm.trans (hQ hw)
    change P (1+Complex.exp w)=Q (1+Complex.exp w) at h
    rwa [hwe,show (1:ℂ)+(μ-1)=μ by ring] at h

lemma reciprocal_involution {v : ℂ} (hv : v≠0) : T (T v)=v := by
  have hπ : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  have hc : (2:ℂ)*(Real.pi:ℂ)*Complex.I≠0 := mul_ne_zero (mul_ne_zero (by norm_num) hπ) Complex.I_ne_zero
  unfold T
  field_simp [hv,hc]

lemma reciprocal_norm {v : ℂ} (hv : v≠0) : ‖T v‖=2*Real.pi/‖v‖ := by
  unfold T
  rw [norm_div,norm_mul,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  norm_num

/-- Convert actual parameter charts in the small w-coordinate to
physical reciprocal T-coordinate, uniformly for the parent/child pair. -/
theorem actual_uniform_reciprocal_sides {d : ℕ} {ε r B : ℝ} (hε : 0<ε) (hr : 0<r) :
    ∃ RT : ℝ,0<RT∧∀ (cPar cChild : ℂ) (P ψ : ℂ→ℂ),
      EqOn ψ P (ball 1 ε)→
      (∀ w∈ball (0:ℂ) r,w.re<0→P (Complex.exp w)∈connectedComponentIn (hyperbolicLocus d) cChild)→
      (∀ w∈ball (0:ℂ) r,w≠0→B<(T w).im→P (Complex.exp w)∈connectedComponentIn (hyperbolicLocus d) cPar)→
      (∀ v : ℂ,RT<‖v‖→v.im<0→ψ (Complex.exp (T v))∈connectedComponentIn (hyperbolicLocus d) cChild) ∧
      (∀ v : ℂ,RT<‖v‖→B<v.im→ψ (Complex.exp (T v))∈connectedComponentIn (hyperbolicLocus d) cPar) := by
  have HE := Complex.continuous_exp.continuousAt (x:=(0:ℂ)).eventually
    (show ∀ᶠ μ in 𝓝 (Complex.exp 0),μ∈ball (1:ℂ) ε by rw [Complex.exp_zero];exact ball_mem_nhds _ hε)
  obtain ⟨s,hs,hsE⟩ := Metric.eventually_nhds_iff_ball.1 HE
  let u := min r s
  have hu : 0<u := lt_min hr hs
  let RT := 2*Real.pi/u
  have hRT : 0<RT := by unfold RT;positivity
  refine ⟨RT,hRT,?_⟩
  intro cPar cChild P ψ hEq hChild hParent
  have hsmall : ∀ v : ℂ,RT<‖v‖→T v∈ball (0:ℂ) r ∧ Complex.exp (T v)∈ball (1:ℂ) ε ∧ T v≠0 := by
    intro v hv
    have hvN : 0<‖v‖ := hRT.trans hv
    have hv0 := norm_pos_iff.1 hvN
    have hw : ‖T v‖<u := by
      rw [reciprocal_norm hv0,div_lt_iff₀ hvN]
      have hh : 2*Real.pi<‖v‖*u := (div_lt_iff₀ hu).1 hv
      simpa only [mul_comm ‖v‖ u] using hh
    have hπ : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
    have hT0 : T v≠0 := div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hπ) Complex.I_ne_zero) hv0
    exact ⟨mem_ball_zero_iff.2 (hw.trans_le (min_le_left _ _)),hsE _ (mem_ball_zero_iff.2 (hw.trans_le (min_le_right _ _))),hT0⟩
  constructor
  · intro v hv hvi
    have hSmall := hsmall v hv
    have hv0 : v≠0 := norm_pos_iff.1 (hRT.trans hv)
    have hRe : (T v).re=2*Real.pi*v.im/‖v‖^2 := by
      unfold T
      rw [Complex.div_re,Complex.normSq_eq_norm_sq]
      norm_num [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    have hNeg : (T v).re<0 := by rw [hRe];exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hvi) (by positivity)
    rw [hEq hSmall.2.1]
    exact hChild _ hSmall.1 hNeg
  · intro v hv hvi
    have hSmall := hsmall v hv
    have hv0 : v≠0 := norm_pos_iff.1 (hRT.trans hv)
    rw [hEq hSmall.2.1]
    exact hParent _ hSmall.1 hSmall.2.2 (by rwa [reciprocal_involution hv0])

end GeneralMultibrot.UnboundedActualReciprocalSideTransfer

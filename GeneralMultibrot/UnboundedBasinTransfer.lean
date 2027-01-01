/-
Private GeneralMultibrot research development.
Incoming phase disks in the actual immediate basin: the source directed
normal-field limit induces strict disk contraction in exact readout
coordinates. This is an alternative to a pointwise inverse-flow argument.
-/
module

public import GeneralMultibrot.UnboundedPhaseConjugacy
public import Mathlib.Analysis.Complex.Schwarz

@[expose] public section

noncomputable section

namespace GeneralMultibrot.UnboundedBasinTransfer

open Filter Topology Set
open GeneralMultibrot.UnboundedPhaseChart

def inversePhase (w : ℂ) : ℂ := -Complex.log (1-w)/κ

theorem one_sub_re_pos {w : ℂ} (hw : ‖w‖<1) : 0<(1-w).re := by
  have h := Complex.abs_re_le_norm w
  rw [Complex.sub_re,Complex.one_re]
  linarith [le_abs_self w.re]

theorem inversePhase_hasDerivAt {w : ℂ} (hw : ‖w‖<1) :
    DifferentiableAt ℂ inversePhase w := by
  have hslit : (1-w)∈Complex.slitPlane := by
    exact Or.inl (one_sub_re_pos hw)
  have h := Complex.differentiableAt_log hslit
  unfold inversePhase
  have hinner : DifferentiableAt ℂ (fun x : ℂ => 1-x) w := by fun_prop
  have hc : DifferentiableAt ℂ (fun x : ℂ => Complex.log (1-x)) w := h.comp w hinner
  fun_prop

theorem inversePhase_continuousAt {w : ℂ} (hw : ‖w‖<1) : ContinuousAt inversePhase w :=
  (inversePhase_hasDerivAt hw).continuousAt

theorem inversePhase_zero : inversePhase 0=0 := by simp [inversePhase]

theorem inversePhase_readout {w : ℂ} (hw : ‖w‖<1) : phaseReadout (inversePhase w)=w := by
  have hp := UnboundedComplexTransfer.cayley_denom_ne hw
  have he : -κ*inversePhase w=Complex.log (1-w) := by unfold inversePhase; field_simp [κ_ne]
  unfold phaseReadout
  rw [he,Complex.exp_log hp]
  ring

theorem inversePhase_eq_realRay {r : ℝ} (_hr : 0<r) (hr1 : r<1) : inversePhase (r:ℂ)=inverseRay r := by
  unfold inversePhase inverseRay
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_log (sub_nonneg.2 hr1.le)]

theorem inversePhase_strip {w : ℂ} (hw : ‖w‖<1) : |(-κ*inversePhase w).im|<Real.pi/2 := by
  have he : -κ*inversePhase w=Complex.log (1-w) := by unfold inversePhase; field_simp [κ_ne]
  rw [he,Complex.log_im,Complex.abs_arg_lt_pi_div_two_iff]
  exact Or.inl (one_sub_re_pos hw)

theorem readout_inversePhase_on_strip {x : ℂ} (hx : |(-κ*x).im|<Real.pi) :
    inversePhase (phaseReadout x)=x := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hx
  unfold inversePhase phaseReadout
  rw [show (1:ℂ)-(1-Complex.exp (-κ*x))=Complex.exp (-κ*x) by ring,
    Complex.log_exp hl hu.le]
  field_simp [κ_ne]

theorem phaseReadout_add (x u : ℂ) :
    phaseReadout (x+u)-phaseReadout x=(1-phaseReadout x)*phaseReadout u := by
  unfold phaseReadout
  rw [show -κ*(x+u)=-κ*x + -κ*u by ring,Complex.exp_add]
  ring

theorem phaseReadout_zero : phaseReadout 0=0 := by simp [phaseReadout]

theorem phaseReadout_dslope (u : ℂ) : phaseReadout u=u*dslope phaseReadout 0 u := by
  by_cases hu : u=0
  · subst u; simp [phaseReadout_zero]
  · rw [dslope_of_ne phaseReadout hu,slope_def_field,phaseReadout_zero,sub_zero,sub_zero]
    field_simp [hu]

theorem phaseSlope_continuousAt_zero : ContinuousAt (dslope phaseReadout 0) 0 :=
  continuousAt_dslope_same.2 (phaseReadout_hasDerivAt 0).differentiableAt

theorem phaseSlope_zero : dslope phaseReadout 0 0=κ := by
  rw [dslope_same,(phaseReadout_hasDerivAt 0).deriv]
  simp

def inducedReturn (R : ℂ→ℂ) (w : ℂ) : ℂ := phaseReadout (R (inversePhase w))

/-! ## Uniform readout normal field on a fixed compact disk -/

theorem inducedReturn_normal_field {ι : Type*} {p : Filter ι} {a : ι→ℝ} {Rj : ι→ℂ→ℂ}
    (ha0 : Tendsto a p (𝓝 0)) (hane : ∀ᶠ j in p, a j≠0)
    (hRfield : TendstoLocallyUniformlyOn (fun j x => (Rj j x-x)/(a j:ℂ)) directedField p univ)
    {r : ℝ} (_hr0 : 0<r) (hr1 : r<1) :
    TendstoUniformlyOn (fun j w => (inducedReturn (Rj j) w-w)/(a j:ℂ)) id p (Metric.closedBall 0 r) := by
  let K := Metric.closedBall (0:ℂ) r
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKunit : ∀ w∈K, ‖w‖<1 := by
    intro w hw
    exact lt_of_le_of_lt (by simpa [K,Metric.mem_closedBall,dist_zero_right] using hw) hr1
  let A := inversePhase '' K
  have hA : IsCompact A := hK.image_of_continuousOn (fun w hw => (inversePhase_continuousAt (hKunit w hw)).continuousWithinAt)
  have hAu : A⊆(univ:Set ℂ) := subset_univ _
  have hR := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).1 hRfield A hAu hA
  obtain ⟨M0,hM0⟩ := hA.exists_bound_of_continuousOn UnboundedPhaseConjugacy.directedField_continuous.continuousOn
  let M := |M0|+1
  have hM : 0<M := by unfold M; positivity
  have hMb : ∀ x∈A, ‖directedField x‖≤M-1 := by
    intro x hx
    have h := hM0 x hx
    unfold M
    linarith [le_abs_self M0]
  have hR1 := Metric.tendstoUniformlyOn_iff.1 hR 1 one_pos
  have hbounded : ∀ᶠ j in p, ∀ x∈A, ‖(Rj j x-x)/(a j:ℂ)‖≤M := by
    filter_upwards [hR1] with j hj x hx
    have h := hj x hx
    rw [dist_eq_norm] at h
    have ht := norm_sub_le_norm_sub_add_norm_sub ((Rj j x-x)/(a j:ℂ)) (directedField x) 0
    rw [sub_zero,sub_zero,norm_sub_rev] at ht
    linarith [hMb x hx]
  have haAbs : Tendsto (fun j => |a j|) p (𝓝 0) := by simpa [Real.norm_eq_abs] using ha0.norm
  have hsmallU : ∀ ε : ℝ, 0<ε → ∀ᶠ j in p, ∀ x∈A, ‖Rj j x-x‖<ε := by
    intro ε hε
    have hsm := haAbs.eventually_lt tendsto_const_nhds (show 0<ε/M by positivity)
    filter_upwards [hane,hbounded,hsm] with j hj hbj hsj x hx
    have haj : (a j:ℂ)≠0 := Complex.ofReal_ne_zero.2 hj
    have he : Rj j x-x=(a j:ℂ)*((Rj j x-x)/(a j:ℂ)) := by field_simp [haj]
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have hh := mul_le_mul_of_nonneg_left (hbj x hx) (abs_nonneg (a j))
    exact lt_of_le_of_lt hh ((lt_div_iff₀ hM).1 hsj)
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  let η := ε/(8*M)
  let δ := ε/(8*(‖κ‖+1))
  have hη : 0<η := by unfold η; positivity
  have hδ : 0<δ := by unfold δ; positivity
  obtain ⟨b,hb,Hb⟩ := Metric.continuousAt_iff.mp phaseSlope_continuousAt_zero η hη
  have hRδ := Metric.tendstoUniformlyOn_iff.1 hR δ hδ
  filter_upwards [hane,hbounded,hsmallU b hb,hRδ] with j hj hbj hsj hRj w hw
  let x := inversePhase w
  let u := Rj j x-x
  let U := u/(a j:ℂ)
  have hx : x∈A := ⟨w,hw,rfl⟩
  have hew := inversePhase_readout (hKunit w hw)
  have hS : ‖dslope phaseReadout 0 u-κ‖<η := by
    have hnear : dist u 0<b := by rw [dist_zero_right]; exact hsj x hx
    have hh := Hb hnear
    rw [dist_eq_norm,phaseSlope_zero] at hh
    exact hh
  have hU : ‖U‖≤M := hbj x hx
  have hV : ‖U-directedField x‖<δ := by
    have hh := hRj x hx
    rw [dist_comm,dist_eq_norm] at hh
    exact hh
  have haju : (a j:ℂ)≠0 := Complex.ofReal_ne_zero.2 hj
  have he : (inducedReturn (Rj j) w-w)/(a j:ℂ)=(1-w)*dslope phaseReadout 0 u*U := by
    unfold inducedReturn
    change (phaseReadout (Rj j x)-w)/(a j:ℂ)=_
    have hew' : phaseReadout x=w := hew
    have hstep : phaseReadout (Rj j x)-w=(1-w)*phaseReadout u := by
      rw [show Rj j x=x+u by unfold u; ring,← hew',phaseReadout_add]
    rw [hstep,phaseReadout_dslope u]
    unfold U
    ring
  have htarget : w=(1-w)*κ*directedField x := by
    have h := phaseReadout_field x
    rw [(phaseReadout_hasDerivAt x).deriv,hew] at h
    have he : Complex.exp (-κ*x)=1-w := by unfold phaseReadout at hew; linear_combination -hew
    rw [he] at h
    linear_combination -h
  have heq : (1-w)*dslope phaseReadout 0 u*U-w =
    (1-w)*((dslope phaseReadout 0 u-κ)*U+κ*(U-directedField x)) := by linear_combination -htarget
  have hwN : ‖w‖≤r := by simpa [K,Metric.mem_closedBall,dist_zero_right] using hw
  have hwB : ‖1-w‖≤2 := by
    have h := norm_sub_le (1:ℂ) w
    rw [norm_one] at h
    linarith
  have hfirst : ‖(dslope phaseReadout 0 u-κ)*U‖<ε/8 := by
    rw [norm_mul]
    have hmul := mul_le_mul_of_nonneg_left hU (norm_nonneg (dslope phaseReadout 0 u-κ))
    have hmul' := mul_lt_mul_of_pos_right hS hM
    have heq' : η*M=ε/8 := by unfold η; field_simp
    linarith only [hmul,hmul',heq']
  have hsecond : ‖κ*(U-directedField x)‖<ε/8 := by
    rw [norm_mul]
    have hm := mul_le_mul_of_nonneg_left hV.le (norm_nonneg κ)
    have hn : ‖κ‖*δ<ε/8 := by unfold δ; rw [← mul_div_assoc]; apply (div_lt_iff₀ (by positivity)).2; nlinarith
    exact lt_of_le_of_lt hm hn
  rw [dist_comm,dist_eq_norm]
  change ‖(inducedReturn (Rj j) w-w)/(a j:ℂ)-w‖<ε
  rw [he,heq,norm_mul]
  have hsum := norm_add_le ((dslope phaseReadout 0 u-κ)*U) (κ*(U-directedField x))
  have hmul := mul_le_mul_of_nonneg_right hwB (norm_nonneg ((dslope phaseReadout 0 u-κ)*U+κ*(U-directedField x)))
  nlinarith only [hmul,hsum,hfirst,hsecond,hε]

theorem directedReturn_small_on_compact {ι : Type*} {p : Filter ι} {a : ι→ℝ} {Rj : ι→ℂ→ℂ}
    (ha0 : Tendsto a p (𝓝 0)) (hane : ∀ᶠ j in p, a j≠0)
    (hRfield : TendstoLocallyUniformlyOn (fun j x => (Rj j x-x)/(a j:ℂ)) directedField p univ)
    {A : Set ℂ} (hA : IsCompact A) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ j in p, ∀ x∈A, ‖Rj j x-x‖<ε := by
  have hR := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).1 hRfield A (subset_univ _) hA
  obtain ⟨M0,hM0⟩ := hA.exists_bound_of_continuousOn UnboundedPhaseConjugacy.directedField_continuous.continuousOn
  let M := |M0|+1
  have hM : 0<M := by unfold M; positivity
  have hR1 := Metric.tendstoUniformlyOn_iff.1 hR 1 one_pos
  have haAbs : Tendsto (fun j => |a j|) p (𝓝 0) := by simpa [Real.norm_eq_abs] using ha0.norm
  have hsm := haAbs.eventually_lt tendsto_const_nhds (show 0<ε/M by positivity)
  filter_upwards [hane,hR1,hsm] with j hj hjR hjSm x hx
  have h := hjR x hx
  rw [dist_eq_norm] at h
  have ht := norm_sub_le_norm_sub_add_norm_sub ((Rj j x-x)/(a j:ℂ)) (directedField x) 0
  rw [sub_zero,sub_zero,norm_sub_rev] at ht
  have hB : ‖(Rj j x-x)/(a j:ℂ)‖≤M := by unfold M; linarith [hM0 x hx,le_abs_self M0]
  have haj : (a j:ℂ)≠0 := Complex.ofReal_ne_zero.2 hj
  have he : Rj j x-x=(a j:ℂ)*((Rj j x-x)/(a j:ℂ)) := by field_simp [haj]
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hB (abs_nonneg _)) ((lt_div_iff₀ hM).1 hjSm)

/-- A common exact principal-log branch for the actual return maps on a
whole fixed phase disk, with no branch-selection assumption. -/
theorem inducedReturn_eventually_exact_branch {ι : Type*} {p : Filter ι} {a : ι→ℝ} {Rj : ι→ℂ→ℂ}
    (ha0 : Tendsto a p (𝓝 0)) (hane : ∀ᶠ j in p, a j≠0)
    (hRfield : TendstoLocallyUniformlyOn (fun j x => (Rj j x-x)/(a j:ℂ)) directedField p univ)
    {r : ℝ} (hr1 : r<1) :
    ∀ᶠ j in p, ∀ w : ℂ, ‖w‖≤r → inversePhase (inducedReturn (Rj j) w)=Rj j (inversePhase w) := by
  let A := inversePhase '' (Metric.closedBall (0:ℂ) r)
  have hA : IsCompact A := (isCompact_closedBall _ _).image_of_continuousOn (by
    intro w hw
    have h : ‖w‖≤r := by simpa [Metric.mem_closedBall,dist_zero_right] using hw
    exact (inversePhase_continuousAt (lt_of_le_of_lt h hr1)).continuousWithinAt)
  let ε := Real.pi/(2*(‖κ‖+1))
  have hε : 0<ε := by unfold ε; positivity
  have hsmall := directedReturn_small_on_compact ha0 hane hRfield hA hε
  filter_upwards [hsmall] with j hj w hw
  let x := inversePhase w
  have hx : x∈A := ⟨w,by simpa [Metric.mem_closedBall,dist_zero_right] using hw,rfl⟩
  have hstrip := inversePhase_strip (lt_of_le_of_lt hw hr1)
  have hdiff : |(-κ*(Rj j x-x)).im|<Real.pi/2 := by
    have hnorm := Complex.abs_im_le_norm (-κ*(Rj j x-x))
    rw [norm_mul,norm_neg] at hnorm
    have hmul := mul_le_mul_of_nonneg_left (hj x hx).le (norm_nonneg κ)
    have hbd : ‖κ‖*ε<Real.pi/2 := by
      unfold ε
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ (by positivity)).2
      nlinarith [Real.pi_pos]
    exact lt_of_le_of_lt hnorm (lt_of_le_of_lt hmul hbd)
  have hsum : |(-κ*Rj j x).im|<Real.pi := by
    have he : -κ*Rj j x=(-κ*x)+(-κ*(Rj j x-x)) := by ring
    rw [he,Complex.add_im]
    exact lt_of_le_of_lt (abs_add_le _ _) (by linarith [hstrip,hdiff])
  exact readout_inversePhase_on_strip hsum

/-- Uniform trapping disk for the exact induced return. The shrinking
factor follows from the actual directed normal field, not from a
postulated contraction. -/
theorem inducedReturn_eventually_trapping {ι : Type*} {p : Filter ι} {a : ι→ℝ} {Rj : ι→ℂ→ℂ}
    (ha0 : Tendsto a p (𝓝 0)) (ha : ∀ᶠ j in p, -1<a j ∧ a j<0)
    (hRfield : TendstoLocallyUniformlyOn (fun j x => (Rj j x-x)/(a j:ℂ)) directedField p univ)
    {r : ℝ} (hr0 : 0<r) (hr1 : r<1) :
    ∀ᶠ j in p, ∀ w : ℂ, ‖w‖≤r → ‖inducedReturn (Rj j) w‖≤(1+a j/2)*r := by
  have hane : ∀ᶠ j in p, a j≠0 := ha.mono (fun _ h => h.2.ne)
  have hF := inducedReturn_normal_field ha0 hane hRfield hr0 hr1
  have hErr := Metric.tendstoUniformlyOn_iff.1 hF (r/2) (by positivity)
  filter_upwards [ha,hErr] with j hj hjE w hw
  have hErr' := hjE w (by simpa [Metric.mem_closedBall,dist_zero_right] using hw)
  rw [dist_comm,dist_eq_norm] at hErr'
  change ‖(inducedReturn (Rj j) w-w)/(a j:ℂ)-w‖<r/2 at hErr'
  have haj : (a j:ℂ)≠0 := Complex.ofReal_ne_zero.2 hj.2.ne
  have hcoef : 0≤1+a j := by linarith [hj.1]
  have he : inducedReturn (Rj j) w=(1+(a j:ℂ))*w+
      (a j:ℂ)*((inducedReturn (Rj j) w-w)/(a j:ℂ)-w) := by field_simp [haj]; ring
  rw [he]
  have hh := norm_add_le ((1+(a j:ℂ))*w) ((a j:ℂ)*((inducedReturn (Rj j) w-w)/(a j:ℂ)-w))
  rw [norm_mul,norm_mul,← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hcoef,abs_of_neg hj.2] at hh
  rw [Complex.ofReal_add,Complex.ofReal_one] at hh
  have hA := mul_le_mul_of_nonneg_left hw hcoef
  have hB := mul_le_mul_of_nonneg_left hErr'.le (show 0≤-a j by linarith [hj.2])
  nlinarith only [hh,hA,hB]

def attractingBasin (R : ℂ→ℂ) : Set ℂ :=
  {x | Tendsto (fun n : ℕ => R^[n] x) atTop (𝓝 0)}

def immediateBasin (R : ℂ→ℂ) : Set ℂ := connectedComponentIn (attractingBasin R) 0

/-- Actual invariant readout disks lie in the actual immediate basin.
The only inputs are its established trapping factor, the exact branch
identity and holomorphicity of the directed return. -/
theorem phase_disk_subset_immediateBasin {R : ℂ→ℂ} (hR : Differentiable ℂ R) (hR0 : R 0=0)
    {r q : ℝ} (hr0 : 0<r) (hr1 : r<1) (hq0 : 0≤q) (hq1 : q<1)
    (hbound : ∀ w : ℂ, ‖w‖≤r → ‖inducedReturn R w‖≤q*r)
    (hbranch : ∀ w : ℂ, ‖w‖≤r → inversePhase (inducedReturn R w)=R (inversePhase w)) :
    inversePhase '' Metric.ball (0:ℂ) r⊆immediateBasin R := by
  let F := inducedReturn R
  have hF0 : F 0=0 := by unfold F inducedReturn; rw [inversePhase_zero,hR0,phaseReadout_zero]
  have hF : DifferentiableOn ℂ F (Metric.ball 0 r) := by
    intro z hz
    have hzN : ‖z‖<1 := lt_trans (by simpa [Metric.mem_ball,dist_zero_right] using hz) hr1
    have hI := inversePhase_hasDerivAt hzN
    have hR' := (hR (inversePhase z)).comp z hI
    have he := (phaseReadout_hasDerivAt (R (inversePhase z))).differentiableAt.comp z hR'
    exact he.differentiableWithinAt
  have hmap : MapsTo F (Metric.ball 0 r) (Metric.closedBall (F 0) (q*r)) := by
    intro z hz
    rw [hF0,Metric.mem_closedBall,dist_zero_right]
    apply hbound
    exact le_of_lt (by simpa [Metric.mem_ball,dist_zero_right] using hz)
  have hcontract : ∀ w : ℂ, ‖w‖<r → ‖F w‖≤q*‖w‖ := by
    intro w hw
    have hh := Complex.dist_le_div_mul_dist_of_mapsTo_ball hF hmap (Metric.mem_ball.2 (by simpa [dist_zero_right] using hw))
    rw [hF0,dist_zero_right,dist_zero_right,mul_div_cancel_right₀ _ hr0.ne'] at hh
    exact hh
  have hsubset : inversePhase '' Metric.ball (0:ℂ) r⊆attractingBasin R := by
    rintro _ ⟨w,hw,rfl⟩
    have hwN : ‖w‖<r := by simpa [Metric.mem_ball,dist_zero_right] using hw
    have hiter : ∀ n : ℕ, ‖F^[n] w‖≤q^n*‖w‖ ∧ ‖F^[n] w‖<r := by
      intro n
      induction n with
      | zero => simp [hwN]
      | succ n ih =>
        have hP : q^(n+1)≤1 := by simpa using pow_le_pow_left₀ hq0 hq1.le (n+1)
        have hstep := hcontract _ ih.2
        have h1 : ‖F^[n+1] w‖≤q^(n+1)*‖w‖ := by
          rw [Function.iterate_succ_apply']
          have h := le_trans hstep (mul_le_mul_of_nonneg_left ih.1 hq0)
          rw [pow_succ]
          linarith
        exact ⟨h1,lt_of_le_of_lt (le_trans h1 (by simpa using mul_le_mul_of_nonneg_right hP (norm_nonneg w))) hwN⟩
    have hPow : Tendsto (fun n : ℕ => q^n*‖w‖) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const ‖w‖
    have hFnorm : Tendsto (fun n : ℕ => ‖F^[n] w‖) atTop (𝓝 0) := squeeze_zero (fun _ => norm_nonneg _) (fun n => (hiter n).1) hPow
    have hFzero : Tendsto (fun n : ℕ => F^[n] w) atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.2
      intro ε hε
      simpa [dist_zero_right] using hFnorm.eventually_lt tendsto_const_nhds hε
    have hcomm : ∀ n : ℕ, R^[n] (inversePhase w)=inversePhase (F^[n] w) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
        exact (hbranch _ (hiter n).2.le).symm
    have hlim := (inversePhase_continuousAt (show ‖(0:ℂ)‖<1 by norm_num)).tendsto.comp hFzero
    rw [inversePhase_zero] at hlim
    exact hlim.congr (fun n => (hcomm n).symm)
  have hconn : IsPreconnected (inversePhase '' Metric.ball (0:ℂ) r) := by
    apply (convex_ball (0:ℂ) r).isPreconnected.image
    intro z hz
    exact (inversePhase_continuousAt (lt_trans (by simpa [Metric.mem_ball,dist_zero_right] using hz) hr1)).continuousWithinAt
  have hcontains : (0:ℂ)∈inversePhase '' Metric.ball (0:ℂ) r := ⟨0,Metric.mem_ball_self hr0,inversePhase_zero⟩
  exact hconn.subset_connectedComponentIn hcontains hsubset

theorem eventual_phase_disk_subset_immediateBasin {ι : Type*} {p : Filter ι} {a : ι→ℝ} {Rj : ι→ℂ→ℂ}
    (ha0 : Tendsto a p (𝓝 0)) (ha : ∀ᶠ j in p, -1<a j ∧ a j<0)
    (hR : ∀ᶠ j in p, Differentiable ℂ (Rj j) ∧ Rj j 0=0)
    (hRfield : TendstoLocallyUniformlyOn (fun j x => (Rj j x-x)/(a j:ℂ)) directedField p univ)
    {r : ℝ} (hr0 : 0<r) (hr1 : r<1) :
    ∀ᶠ j in p, inversePhase '' Metric.ball (0:ℂ) r⊆immediateBasin (Rj j) := by
  have hane : ∀ᶠ j in p, a j≠0 := ha.mono (fun _ h => h.2.ne)
  have hbranch := inducedReturn_eventually_exact_branch ha0 hane hRfield hr1
  have htrap := inducedReturn_eventually_trapping ha0 ha hRfield hr0 hr1
  filter_upwards [ha,hR,hbranch,htrap] with j hj hjR hjB hjT
  exact phase_disk_subset_immediateBasin hjR.1 hjR.2 hr0 hr1 (show 0≤1+a j/2 by linarith [hj.1])
    (show 1+a j/2<1 by linarith [hj.2]) hjT hjB

/-- The actual inverse basin charts have compact inverse preimages of
every finite incoming phase. Applying Schwarz on a strictly larger
trapping phase disk prevents those preimages from escaping to the
boundary as j varies. Compact convergence then puts the entire limiting
incoming phase disk in the image of Φ. -/
theorem source_limit_phase_disk_in_image {ι : Type*} {p : Filter ι} [p.NeBot]
    {a : ι→ℝ} {Rj Φj Ψj : ι→ℂ→ℂ} {Φ : ℂ→ℂ}
    (ha0 : Tendsto a p (𝓝 0)) (ha : ∀ᶠ j in p, -1<a j ∧ a j<0)
    (hR : ∀ᶠ j in p, Differentiable ℂ (Rj j) ∧ Rj j 0=0)
    (hRfield : TendstoLocallyUniformlyOn (fun j x => (Rj j x-x)/(a j:ℂ)) directedField p univ)
    (hΦ : AnalyticOnNhd ℂ Φ unitDisk) (hΦconv : TendstoLocallyUniformlyOn Φj Φ p unitDisk)
    (hBasinInv : ∀ᶠ j in p,
      DifferentiableOn ℂ (Ψj j) (immediateBasin (Rj j)) ∧ Ψj j 0=0 ∧
      MapsTo (Ψj j) (immediateBasin (Rj j)) unitDisk ∧
      ∀ x∈immediateBasin (Rj j), Φj j (Ψj j x)=x) :
    ∀ w : ℂ, ‖w‖<1 → ∃ z : ℂ, z∈unitDisk ∧ Φ z=inversePhase w := by
  intro w hw
  let r := (‖w‖+1)/2
  have hr0 : 0<r := by unfold r; positivity
  have hr1 : r<1 := by unfold r; linarith
  have hwr : ‖w‖<r := by unfold r; linarith
  let x := inversePhase w
  let b := ‖w‖/r
  have hb0 : 0≤b := by unfold b; positivity
  have hb1 : b<1 := (div_lt_one hr0).2 hwr
  let K := Metric.closedBall (0:ℂ) b
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKU : K⊆unitDisk := by intro z hz; exact Metric.mem_ball.2 (lt_of_le_of_lt (Metric.mem_closedBall.1 hz) hb1)
  have hsub := eventual_phase_disk_subset_immediateBasin ha0 ha hR hRfield hr0 hr1
  have hpre : ∀ᶠ j in p, Ψj j x∈K ∧ Φj j (Ψj j x)=x := by
    filter_upwards [hsub,hBasinInv] with j hjSub hjInv
    have hx : x∈immediateBasin (Rj j) := hjSub ⟨w,Metric.mem_ball.2 (by simpa [dist_zero_right] using hwr),rfl⟩
    let G := fun v : ℂ => Ψj j (inversePhase v)
    have hG0 : G 0=0 := by unfold G; rw [inversePhase_zero,hjInv.2.1]
    have hI : DifferentiableOn ℂ inversePhase (Metric.ball 0 r) := by
      intro v hv
      exact (inversePhase_hasDerivAt (lt_of_lt_of_le (by simpa [Metric.mem_ball,dist_zero_right] using hv) hr1.le)).differentiableWithinAt
    have hImap : MapsTo inversePhase (Metric.ball 0 r) (immediateBasin (Rj j)) := by
      intro v hv
      exact hjSub ⟨v,hv,rfl⟩
    have hG : DifferentiableOn ℂ G (Metric.ball 0 r) := hjInv.1.comp hI hImap
    have hGmap : MapsTo G (Metric.ball 0 r) (Metric.closedBall (G 0) 1) := by
      intro v hv
      rw [hG0]
      exact Metric.mem_closedBall.2 (le_of_lt (Metric.mem_ball.1 (hjInv.2.2.1 (hImap hv))))
    have hSchwarz := Complex.dist_le_div_mul_dist_of_mapsTo_ball hG hGmap
      (Metric.mem_ball.2 (by simpa [dist_zero_right] using hwr))
    rw [hG0,dist_zero_right,dist_zero_right] at hSchwarz
    have hnorm : ‖Ψj j x‖≤b := by
      change ‖G w‖≤‖w‖/r
      have hh : 1/r*‖w‖=‖w‖/r := by ring
      rw [hh] at hSchwarz
      exact hSchwarz
    exact ⟨Metric.mem_closedBall.2 (by simpa [dist_zero_right] using hnorm),hjInv.2.2.2 x hx⟩
  have hUniform := (tendstoLocallyUniformlyOn_iff_forall_isCompact (show IsOpen unitDisk from Metric.isOpen_ball)).1 hΦconv K hKU hK
  have hlim : Tendsto (fun j => Φ (Ψj j x)) p (𝓝 x) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    have he := Metric.tendstoUniformlyOn_iff.1 hUniform ε hε
    filter_upwards [hpre,he] with j hj hjE
    have h := hjE (Ψj j x) hj.1
    rw [hj.2] at h
    exact h
  have hImg : IsCompact (Φ '' K) := hK.image_of_continuousOn (hΦ.continuousOn.mono hKU)
  have hxImg : x∈Φ '' K := hImg.isClosed.mem_of_tendsto hlim (hpre.mono (fun j hj => ⟨Ψj j x,hj.1,rfl⟩))
  obtain ⟨z,hz,he⟩ := hxImg
  exact ⟨z,hKU hz,he⟩

theorem real_returnScale_tendsto_zero {ι : Type*} {p : Filter ι} {d : ℕ} (hd : 0<d)
    (t : ι→ℝ) (ht : ∀ᶠ j in p, 0≤t j ∧ t j<1)
    (hscale : Tendsto (fun j => (UnboundedReturnModel.sigma (t j))^2) p (𝓝 0)) :
    Tendsto (fun j => deriv (UnboundedReturnModel.returnMap d (t j)) 0-1) p (𝓝 0) := by
  have h := UnboundedPhaseConjugacy.actual_returnScale_tendsto_zero hd t ht hscale
  have hc := Complex.continuous_re.continuousAt.tendsto.comp h
  simpa [UnboundedPhaseConjugacy.returnStepScale,Function.comp_def] using hc

theorem real_returnScale_eventually_negative {ι : Type*} {p : Filter ι} {d : ℕ} (hd : 2≤d)
    (t : ι→ℝ) (ht : ∀ᶠ j in p, 0≤t j ∧ t j<1)
    (hscale : Tendsto (fun j => (UnboundedReturnModel.sigma (t j))^2) p (𝓝 0)) :
    ∀ᶠ j in p, -1<deriv (UnboundedReturnModel.returnMap d (t j)) 0-1 ∧
      deriv (UnboundedReturnModel.returnMap d (t j)) 0-1<0 := by
  have h0 := real_returnScale_tendsto_zero (by omega : 0<d) t ht hscale
  have hge := h0.eventually_const_lt (show (-1:ℝ)<0 by norm_num)
  obtain ⟨δ,hδ,H⟩ := UnboundedReturnModel.criticalQ_one_neutral_time hd 1 (by norm_num)
  have hsmall := hscale.eventually_lt tendsto_const_nhds hδ
  filter_upwards [ht,hsmall,hge] with j hj hjδ hjge
  exact ⟨hjge,by linarith [(H (t j) hj.1 hj.2 hjδ).1]⟩

/-- Full normalization C=1 from the actual immediate-basin inverse
charts, the actual degree-d complex return and the source normal fields.
Inverse-ray continuation is now DERIVED via strict trapping and Schwarz,
not supplied as a separate assumption. The remaining source interfaces
are the existence of the moving basin charts, their compact convergence,
and the directed source return's normal-field theorem. -/
theorem actual_source_basin_normalized_readout {ι : Type*} {p : Filter ι} [p.NeBot]
    {d : ℕ} (hd : 2≤d) (t : ι→ℝ)
    (ht : ∀ᶠ j in p, 0≤t j ∧ t j<1)
    (hscale : Tendsto (fun j => (UnboundedReturnModel.sigma (t j))^2) p (𝓝 0))
    (Φj Rj Ψj : ι→ℂ→ℂ) (Φ : ℂ→ℂ)
    (hΦj : ∀ᶠ j in p, DifferentiableOn ℂ (Φj j) unitDisk)
    (hΦconv : TendstoLocallyUniformlyOn Φj Φ p unitDisk) (hΦ0 : deriv Φ 0≠0)
    (hR : ∀ᶠ j in p, Differentiable ℂ (Rj j) ∧ Rj j 0=0)
    (hRfield : TendstoLocallyUniformlyOn
      (fun j x => (Rj j x-x)/UnboundedPhaseConjugacy.returnStepScale d (t j)) directedField p univ)
    (hconj : ∀ᶠ j in p, ∀ z∈unitDisk, UnboundedComplexTransfer.complexReturn d (t j:ℂ) z∈unitDisk →
      Rj j (Φj j z)=Φj j (UnboundedComplexTransfer.complexReturn d (t j:ℂ) z))
    (hBasinInv : ∀ᶠ j in p,
      DifferentiableOn ℂ (Ψj j) (immediateBasin (Rj j)) ∧ Ψj j 0=0 ∧
      MapsTo (Ψj j) (immediateBasin (Rj j)) unitDisk ∧
      ∀ x∈immediateBasin (Rj j), Φj j (Ψj j x)=x) :
    ∀ z∈unitDisk, phaseReadout (Φ z)=diskReadout z := by
  obtain ⟨hΦ,hODE⟩ := UnboundedPhaseConjugacy.actual_source_limit_conjugacy hd t ht hscale Φj Rj Φ hΦj hΦconv hRfield hconj
  let a := fun j => deriv (UnboundedReturnModel.returnMap d (t j)) 0-1
  have ha0 : Tendsto a p (𝓝 0) := real_returnScale_tendsto_zero (by omega) t ht hscale
  have ha : ∀ᶠ j in p, -1<a j ∧ a j<0 := real_returnScale_eventually_negative hd t ht hscale
  have hin := source_limit_phase_disk_in_image ha0 ha hR hRfield hΦ hΦconv hBasinInv
  have hray : ∀ r : ℝ, 0<r → r<1 → ∃ z : ℂ, z∈unitDisk ∧ Φ z=inverseRay r := by
    intro r hr0 hr1
    have hrN : ‖(r:ℂ)‖<1 := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0] using hr1
    obtain ⟨z,hz,he⟩ := hin (r:ℂ) hrN
    exact ⟨z,hz,he.trans (inversePhase_eq_realRay hr0 hr1)⟩
  classical
  let Ψ := fun r : ℝ => if h : 0<r ∧ r<1 then Classical.choose (hray r h.1 h.2) else (0:ℂ)
  have hΨ : ∀ r : ℝ, 0<r → r<1 → Ψ r∈unitDisk ∧ Φ (Ψ r)=inverseRay r := by
    intro r hr0 hr1
    unfold Ψ
    rw [dite_eq_left ⟨hr0,hr1⟩]
    exact Classical.choose_spec (hray r hr0 hr1)
  exact source_phase_inverse_ray_normalization Φ hΦ hODE hΦ0 Ψ hΨ

end GeneralMultibrot.UnboundedBasinTransfer

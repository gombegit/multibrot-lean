/-
Private GeneralMultibrot research development.
Concrete limiting vector fields, analytic phase/readout identity and
transfer to the actual near-neutral critical orbit. Source basin-chart
existence and its maximality remain separate geometric hypotheses.
-/
module

public import GeneralMultibrot.UnboundedComplexTransfer
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

noncomputable section

namespace GeneralMultibrot.UnboundedPhaseChart

open Filter Topology

def κ : ℂ := 2*(Real.pi:ℂ)*Complex.I
def directedField (x : ℂ) : ℂ := (Complex.exp (κ*x)-1)/κ
def phaseReadout (x : ℂ) : ℂ := 1-Complex.exp (-κ*x)
def diskField (z : ℂ) : ℂ := z*UnboundedComplexTransfer.cayley z
def diskReadout (z : ℂ) : ℂ := 4*z/(1+z)^2
def unitDisk : Set ℂ := Metric.ball 0 1

theorem κ_ne : κ≠0 := by
  unfold κ
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 Real.pi_pos.ne')) Complex.I_ne_zero

theorem one_add_ne {z : ℂ} (hz : ‖z‖<1) : 1+z≠0 := by
  intro h
  have he : z= -1 := by linear_combination h
  rw [he,norm_neg,norm_one] at hz
  exact lt_irrefl _ hz

theorem phaseReadout_hasDerivAt (x : ℂ) :
    HasDerivAt phaseReadout (κ*Complex.exp (-κ*x)) x := by
  have hI : HasDerivAt (fun y : ℂ => y) 1 x := hasDerivAt_id x
  have hInner : HasDerivAt (fun y : ℂ => -κ*y) (-κ) x := by
    simpa only [mul_one] using hI.const_mul (-κ)
  have hExp := (Complex.hasDerivAt_exp (-κ*x)).comp x hInner
  have H := (hasDerivAt_const x (1:ℂ)).sub hExp
  convert H using 1
  · rfl
  · ring

theorem phaseReadout_field (x : ℂ) :
    deriv phaseReadout x*directedField x=phaseReadout x := by
  rw [(phaseReadout_hasDerivAt x).deriv]
  unfold directedField phaseReadout
  have hExp : Complex.exp (-κ*x)*Complex.exp (κ*x)=1 := by
    rw [← Complex.exp_add,show -κ*x+κ*x=0 by ring,Complex.exp_zero]
  calc
    κ*Complex.exp (-κ*x)*((Complex.exp (κ*x)-1)/κ) =
      Complex.exp (-κ*x)*(Complex.exp (κ*x)-1) := by field_simp [κ_ne]
    _ = _ := by linear_combination hExp

theorem phaseReadout_ne_one (x : ℂ) : phaseReadout x≠1 := by
  unfold phaseReadout
  intro h
  have he : Complex.exp (-κ*x)=0 := by linear_combination -h
  exact Complex.exp_ne_zero _ he

theorem diskReadout_hasDerivAt {z : ℂ} (hz : 1+z≠0) :
    HasDerivAt diskReadout (4*(1-z)/(1+z)^3) z := by
  have hI : HasDerivAt (fun x : ℂ => x) 1 z := hasDerivAt_id z
  have hn : HasDerivAt (fun x : ℂ => 4*x) 4 z := by simpa only [mul_one] using hI.const_mul 4
  have ha : HasDerivAt (fun x : ℂ => 1+x) 1 z := by
    simpa only [Pi.add_def,zero_add] using (hasDerivAt_const z (1:ℂ)).add hI
  have hd := ha.pow 2
  have hdz : (1+z)^2≠0 := pow_ne_zero _ hz
  have hd' : HasDerivAt (fun x : ℂ => (1+x)^2) (2*(1+z)) z := by
    simpa only [Pi.pow_def,Nat.cast_ofNat,show (2:ℕ)-1=1 by norm_num,pow_one,mul_one] using hd
  have H := hn.div hd' hdz
  convert H using 1
  · rfl
  · field_simp [hz]
    ring

theorem diskReadout_field {z : ℂ} (hz : ‖z‖<1) :
    deriv diskReadout z*diskField z=diskReadout z := by
  have hp := one_add_ne hz
  have hm := UnboundedComplexTransfer.cayley_denom_ne hz
  rw [(diskReadout_hasDerivAt hp).deriv]
  unfold diskReadout diskField UnboundedComplexTransfer.cayley
  field_simp [hp,hm]

theorem diskReadout_ne_zero {z : ℂ} (hz : ‖z‖<1) (hz0 : z≠0) : diskReadout z≠0 := by
  unfold diskReadout
  exact div_ne_zero (mul_ne_zero (by norm_num) hz0) (pow_ne_zero _ (one_add_ne hz))

theorem diskField_ne_zero {z : ℂ} (hz : ‖z‖<1) (hz0 : z≠0) : diskField z≠0 := by
  unfold diskField UnboundedComplexTransfer.cayley
  exact mul_ne_zero hz0 (div_ne_zero (one_add_ne hz) (UnboundedComplexTransfer.cayley_denom_ne hz))

@[fun_prop] theorem diskReadout_analyticAt {z : ℂ} (hz : 1+z≠0) : AnalyticAt ℂ diskReadout z := by
  have hz2 : (1+z)^2≠0 := pow_ne_zero _ hz
  unfold diskReadout
  fun_prop

theorem phaseReadout_comp_analytic {Φ : ℂ→ℂ} {z : ℂ} (hΦ : AnalyticAt ℂ Φ z) :
    AnalyticAt ℂ (phaseReadout ∘ Φ) z := by
  change AnalyticAt ℂ (fun y => 1-Complex.exp (-κ*Φ y)) z
  have h := (show AnalyticAt ℂ (fun y => -κ*Φ y) z by fun_prop).cexp
  fun_prop

/-- Uniqueness of the limiting readout equation on the whole disk,
including the removable singularity at the attracting fixed point. -/
theorem disk_readout_ode_unique (F : ℂ→ℂ) (hF : AnalyticOnNhd ℂ F unitDisk)
    (hODE : ∀ z : ℂ, z∈unitDisk → deriv F z*diskField z=F z) :
    ∀ z : ℂ, z∈unitDisk → F z=(deriv F 0/4)*diskReadout z := by
  have h0 : (0:ℂ)∈unitDisk := by simp [unitDisk,Metric.mem_ball]
  have hF0 : F 0=0 := by
    have h := hODE 0 h0
    simpa [diskField] using h.symm
  let G := fun z : ℂ => dslope F 0 z*(1+z)^2/4
  have hG : AnalyticOnNhd ℂ G unitDisk := by
    intro z hz
    have h := (hF z hz).dslope 0
    unfold G
    fun_prop
  have hG_eq : ∀ z : ℂ, z≠0 → 1+z≠0 → G z=F z/diskReadout z := by
    intro z hz0 hp
    unfold G diskReadout
    rw [dslope_of_ne F hz0,slope_def_field,hF0,sub_zero,sub_zero]
    field_simp [hz0,hp]
  have hG_deriv_off : ∀ z : ℂ, z∈unitDisk → z≠0 → deriv G z=0 := by
    intro z hz hz0
    have hzN : ‖z‖<1 := by simpa [unitDisk,Metric.mem_ball,dist_zero_right] using hz
    have hp := one_add_ne hzN
    have hQ := diskReadout_ne_zero hzN hz0
    have hf := diskField_ne_zero hzN hz0
    have hcross : deriv F z*diskReadout z-F z*deriv diskReadout z=0 := by
      have h := calc
        (deriv F z*diskReadout z-F z*deriv diskReadout z)*diskField z =
            (deriv F z*diskField z)*diskReadout z-F z*(deriv diskReadout z*diskField z) := by ring
        _ = 0 := by rw [hODE z hz,diskReadout_field hzN]; ring
      exact (mul_eq_zero.mp h).resolve_right hf
    have hF' := (hF z hz).differentiableAt.hasDerivAt
    have hQ' := (diskReadout_analyticAt hp).differentiableAt.hasDerivAt
    have hG' := hF'.div hQ' hQ
    rw [hcross,zero_div] at hG'
    have hne0 := (continuous_id.continuousAt : ContinuousAt (fun x : ℂ => x) z).eventually_ne hz0
    have hne1 := (show ContinuousAt (fun x : ℂ => 1+x) z by fun_prop).eventually_ne hp
    have he : G =ᶠ[𝓝 z] (F/diskReadout) := by
      filter_upwards [hne0,hne1] with y hy0 hy1
      exact hG_eq y hy0 hy1
    exact (hG'.congr_of_eventuallyEq he).deriv
  have hG0 : deriv G 0=0 := by
    by_contra hne
    have hcont := (hG.deriv 0 h0).continuousAt
    obtain ⟨δ,hδ,H⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually_ne hne)
    let r := min δ 1/2
    have hr : 0<r := by unfold r; positivity
    have hrδ : r<δ := by unfold r; have hh := min_le_left δ 1; linarith
    have hr1 : r<1 := by unfold r; have hh := min_le_right δ (1:ℝ); linarith
    have hz : (r:ℂ)∈unitDisk := by simp [unitDisk,Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,hr1]
    have hz0 : (r:ℂ)≠0 := Complex.ofReal_ne_zero.2 hr.ne'
    have hd : dist (r:ℂ) 0<δ := by simp [dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,hrδ]
    exact (H hd) (hG_deriv_off (r:ℂ) hz hz0)
  have hG_deriv : Set.EqOn (deriv G) 0 unitDisk := by
    intro z hz
    by_cases h : z=0
    · subst z; exact hG0
    · exact hG_deriv_off z hz h
  have hconst : ∀ z : ℂ, z∈unitDisk → G z=G 0 := by
    intro z hz
    exact (show IsOpen unitDisk from Metric.isOpen_ball).is_const_of_deriv_eq_zero
      ((convex_ball (0:ℂ) 1).isPreconnected) hG.differentiableOn hG_deriv hz h0
  have hG0val : G 0=deriv F 0/4 := by unfold G; rw [dslope_same]; simp
  intro z hz
  by_cases hz0 : z=0
  · subst z; simp [hF0,diskReadout]
  · have hzN : ‖z‖<1 := by simpa [unitDisk,Metric.mem_ball,dist_zero_right] using hz
    have H := hconst z hz
    rw [hG_eq z hz0 (one_add_ne hzN),hG0val] at H
    exact (div_eq_iff (diskReadout_ne_zero hzN hz0)).1 H

/-- The analytic phase normalization forced by the actual limiting
vector field. This theorem separates the source chart equation from the
normalization constant fixed by its global inverse branch. -/
theorem source_phase_readout (Φ : ℂ→ℂ) (hΦ : AnalyticOnNhd ℂ Φ unitDisk)
    (hconj : ∀ z : ℂ, z∈unitDisk → deriv Φ z*diskField z=directedField (Φ z)) :
    ∀ z : ℂ, z∈unitDisk → phaseReadout (Φ z)=
      (deriv (phaseReadout ∘ Φ) 0/4)*diskReadout z := by
  let F := phaseReadout ∘ Φ
  have hF : AnalyticOnNhd ℂ F unitDisk := fun z hz => phaseReadout_comp_analytic (hΦ z hz)
  have hODE : ∀ z : ℂ, z∈unitDisk → deriv F z*diskField z=F z := by
    intro z hz
    have hder := (phaseReadout_hasDerivAt (Φ z)).comp z (hΦ z hz).differentiableAt.hasDerivAt
    have hder' : deriv F z=deriv phaseReadout (Φ z)*deriv Φ z := by
      rw [(phaseReadout_hasDerivAt (Φ z)).deriv]
      exact hder.deriv
    rw [hder',mul_assoc,hconj z hz,phaseReadout_field]
    rfl
  exact disk_readout_ode_unique F hF hODE

/-! ## Actual disk slit geometry and the possible phase normalization. -/

theorem diskReadout_contains_off_slit {y : ℂ} (hy : y.im≠0 ∨ y.re<1) :
    ∃ z : ℂ, z∈unitDisk ∧ diskReadout z=y := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (1-y) (show 0<2 by norm_num)
  have hwre : w.re≠0 := by
    intro hzero
    have hI := congrArg Complex.im hw
    have hR := congrArg Complex.re hw
    rw [pow_two,Complex.mul_im,Complex.sub_im,Complex.one_im,hzero] at hI
    rw [pow_two,Complex.mul_re,Complex.sub_re,Complex.one_re,hzero] at hR
    rcases hy with hI'|hR'
    · exact hI' (by linarith)
    · nlinarith [sq_nonneg w.im]
  obtain ⟨u,hup,hu⟩ : ∃ u : ℂ, 0<u.re ∧ u^2=1-y := by
    rcases lt_or_gt_of_ne hwre with hneg|hpos
    · refine ⟨-w,by simpa using neg_pos.2 hneg,?_⟩
      simpa using hw
    · exact ⟨w,hpos,hw⟩
  have hplus : 1+u≠0 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.add_re,Complex.one_re,Complex.zero_re] at hr
    linarith
  let z := (1-u)/(1+u)
  have hnorm2 : ‖1-u‖^2<‖1+u‖^2 := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im]
    nlinarith
  have hnorm : ‖1-u‖<‖1+u‖ := by
    nlinarith [norm_nonneg (1-u),norm_nonneg (1+u)]
  have hz : ‖z‖<1 := by
    unfold z
    rw [norm_div]
    exact (div_lt_one (norm_pos_iff.2 hplus)).2 hnorm
  have hz' : z∈unitDisk := by simpa [unitDisk,Metric.mem_ball,dist_zero_right] using hz
  refine ⟨z,hz',?_⟩
  have hzplus := one_add_ne hz
  have hQ : diskReadout z=1-u^2 := by
    unfold diskReadout z at *
    field_simp [hplus,hzplus]
    ring
  rw [hQ,hu]
  ring

theorem source_phase_constant_real_unit {Φ : ℂ→ℂ} (hΦ : AnalyticOnNhd ℂ Φ unitDisk)
    (hconj : ∀ z : ℂ, z∈unitDisk → deriv Φ z*diskField z=directedField (Φ z))
    (hΦ0 : deriv Φ 0≠0) :
    ∃ C : ℝ, 0<C ∧ C≤1 ∧ ∀ z : ℂ, z∈unitDisk → phaseReadout (Φ z)=(C:ℂ)*diskReadout z := by
  let Cc := deriv (phaseReadout ∘ Φ) 0/4
  have h0 : (0:ℂ)∈unitDisk := by simp [unitDisk,Metric.mem_ball]
  have hder := (phaseReadout_hasDerivAt (Φ 0)).comp 0 (hΦ 0 h0).differentiableAt.hasDerivAt
  have hCne : Cc≠0 := by
    unfold Cc
    rw [hder.deriv]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero κ_ne (Complex.exp_ne_zero _)) hΦ0) (by norm_num)
  have hphase := source_phase_readout Φ hΦ hconj
  have hslit : (1/Cc).im=0 ∧ 1≤(1/Cc).re := by
    by_contra h
    have hoff : (1/Cc).im≠0 ∨ (1/Cc).re<1 := by
      by_cases hi : (1/Cc).im=0
      · exact Or.inr (lt_of_not_ge (fun hr => h ⟨hi,hr⟩))
      · exact Or.inl hi
    obtain ⟨z,hz,hQ⟩ := diskReadout_contains_off_slit hoff
    have he := hphase z hz
    change phaseReadout (Φ z)=Cc*diskReadout z at he
    rw [hQ,mul_one_div_cancel hCne] at he
    exact phaseReadout_ne_one (Φ z) he
  let r := (1/Cc).re
  have hr1 : 1≤r := hslit.2
  have hr : 0<r := lt_of_lt_of_le one_pos hr1
  have hrEq : 1/Cc=(r:ℂ) := Complex.ext (by rfl) (by simpa using hslit.1)
  have hCr : Cc=((1/r:ℝ):ℂ) := by
    rw [Complex.ofReal_div,Complex.ofReal_one,← hrEq]
    field_simp [hCne]
  refine ⟨1/r,by positivity,(div_le_one hr).2 hr1,?_⟩
  intro z hz
  have he := hphase z hz
  change phaseReadout (Φ z)=Cc*diskReadout z at he
  rw [hCr] at he
  exact he

theorem diskReadout_ofReal_eq {y : ℝ} (hy0 : 0≤y) (hy1 : y<1) :
    diskReadout (y:ℂ)=((1-UnboundedReturnModel.recipSquare y : ℝ):ℂ) := by
  have hu : 0<UnboundedReturnModel.cayley y := UnboundedReturnModel.cayley_pos hy0 hy1
  have hyP : 0<1+y := by linarith
  have hyM : 0<1-y := by linarith
  have he : 4*y/(1+y)^2=1-UnboundedReturnModel.recipSquare y := by
    unfold UnboundedReturnModel.recipSquare UnboundedReturnModel.cayley
    field_simp [hyP.ne',hyM.ne']
    ring
  unfold diskReadout
  exact_mod_cast he

theorem criticalOrbit_recipSquare_le_gap {d : ℕ} {t : ℝ} (hd : 0<d)
    (ht0 : 0≤t) (ht1 : t<1) (k : ℕ) :
    UnboundedReturnModel.recipSquare (UnboundedReturnModel.criticalOrbit d t k) ≤
      1-UnboundedReturnModel.criticalOrbit d t k := by
  let y := UnboundedReturnModel.criticalOrbit d t k
  obtain ⟨hy0,hyt⟩ := UnboundedReturnModel.criticalOrbit_range hd ht0 ht1 k
  have hy1 : y<1 := lt_of_le_of_lt hyt ht1
  have hy0' : 0≤y := hy0
  have hs := UnboundedReturnModel.sigma_pos hy0' hy1
  have hs1 := UnboundedReturnModel.sigma_le_one hy0' hy1
  have hS : (UnboundedReturnModel.sigma y)^2≤UnboundedReturnModel.sigma y := by nlinarith
  have hs' : UnboundedReturnModel.sigma y≤1-y := by
    unfold UnboundedReturnModel.sigma
    apply (div_le_iff₀ (show 0<1+y by linarith)).2
    nlinarith [mul_nonneg (sub_nonneg.2 hy1.le) hy0']
  change UnboundedReturnModel.recipSquare y≤1-y
  rw [UnboundedReturnModel.critical_recipSquare hy0' hy1]
  exact le_trans hS hs'

/-- A genuine time-to-boundary estimate for the critical orbit: at all
physical times τ≤kλ≤K, the actual disk orbit is uniformly inside a
strictly smaller disk as the neutral limit is taken. -/
theorem criticalOrbit_compact_at_positive_time {d : ℕ} (hd : 2≤d) (τ K : ℝ)
    (hτ : 0<τ) (hK : 0<K) :
    ∃ δ R : ℝ, 0<δ ∧ 0≤R ∧ R<1 ∧ ∀ t : ℝ, 0≤t → t<1 → (UnboundedReturnModel.sigma t)^2<δ →
      ∀ k : ℕ, τ≤(k:ℝ)*(1-deriv (UnboundedReturnModel.returnMap d t) 0) →
      (k:ℝ)*(1-deriv (UnboundedReturnModel.returnMap d t) 0)≤K →
      UnboundedReturnModel.criticalOrbit d t k≤R := by
  have hdp : 0<d := by omega
  let η := (1-Real.exp (-τ))/2
  have heτ : Real.exp (-τ)<1 := Real.exp_lt_one_iff.2 (by linarith)
  have hη : 0<η := by unfold η; linarith
  have hη1 : η≤1 := by unfold η; linarith [Real.exp_pos (-τ)]
  obtain ⟨δ,hδ,H⟩ := UnboundedReturnModel.criticalQ_physical_neutral_limit hd K η hK hη
  refine ⟨δ,1-η,hδ,sub_nonneg.2 hη1,by linarith,?_⟩
  intro t ht0 ht1 hsmall k hkτ hkK
  have hh := abs_lt.mp (H t ht0 ht1 hsmall k hkK)
  have he := Real.exp_le_exp.mpr (show -(k:ℝ)*(1-deriv (UnboundedReturnModel.returnMap d t) 0)≤ -τ by linarith)
  have hgap := criticalOrbit_recipSquare_le_gap hdp ht0 ht1 k
  have hr : η≤UnboundedReturnModel.recipSquare (UnboundedReturnModel.criticalOrbit d t k) := by
    have heq : Real.exp (-τ)=1-2*η := by unfold η; ring
    rw [heq] at he
    unfold UnboundedReturnModel.criticalQ at hh
    linarith [hh.2,he]
  linarith

@[fun_prop] theorem phaseReadout_continuous : Continuous phaseReadout := by
  unfold phaseReadout
  fun_prop

/-- Transfer of an actual normalized source chart family, assuming its
compact convergence and the limiting conjugacy equation. The moving
critical orbit is not assumed to stay in a compact set: that fact is
provided by `criticalOrbit_compact_at_positive_time`. -/
theorem source_phase_critical_readout_limit {d : ℕ} (hd : 2≤d)
    (Φt : ℝ→ℂ→ℂ) (Φ : ℂ→ℂ) (hΦ : AnalyticOnNhd ℂ Φ unitDisk)
    (hconj : ∀ z : ℂ, z∈unitDisk → deriv Φ z*diskField z=directedField (Φ z))
    (hΦ0 : deriv Φ 0≠0)
    (hconv : ∀ R : ℝ, 0≤R → R<1 → ∀ ε : ℝ, 0<ε → ∃ δ : ℝ, 0<δ ∧
      ∀ t : ℝ, 0≤t → t<1 → (UnboundedReturnModel.sigma t)^2<δ →
        ∀ z : ℂ, ‖z‖≤R → ‖Φt t z-Φ z‖<ε) :
    ∃ C : ℝ, 0<C ∧ C≤1 ∧ ∀ τ K ε : ℝ, 0<τ → 0<K → 0<ε →
      ∃ δ : ℝ, 0<δ ∧ ∀ t : ℝ, 0≤t → t<1 → (UnboundedReturnModel.sigma t)^2<δ →
      ∀ k : ℕ, τ≤(k:ℝ)*(1-deriv (UnboundedReturnModel.returnMap d t) 0) →
        (k:ℝ)*(1-deriv (UnboundedReturnModel.returnMap d t) 0)≤K →
        ‖phaseReadout (Φt t (UnboundedReturnModel.criticalOrbit d t k:ℂ))-
          (C:ℂ)*(Real.exp (-(k:ℝ)*(1-deriv (UnboundedReturnModel.returnMap d t) 0)):ℂ)‖<ε := by
  have hdp : 0<d := by omega
  obtain ⟨C,hC,hC1,Hphase⟩ := source_phase_constant_real_unit hΦ hconj hΦ0
  refine ⟨C,hC,hC1,?_⟩
  intro τ K ε hτ hK hε
  obtain ⟨δ0,R,hδ0,hR0,hR1,H0⟩ := criticalOrbit_compact_at_positive_time hd τ K hτ hK
  let A := Metric.closedBall (0:ℂ) R
  have hA : IsCompact A := isCompact_closedBall _ _
  have hAsub : A⊆unitDisk := by
    intro z hz
    exact Metric.mem_ball.2 (lt_of_le_of_lt (Metric.mem_closedBall.1 hz) hR1)
  have hΦcont : ContinuousOn Φ A := hΦ.continuousOn.mono hAsub
  have hImage := hA.image_of_continuousOn hΦcont
  let rel : Set (ℂ × ℂ) := { p | dist p.1 p.2<ε/2 }
  have hrel : rel∈uniformity ℂ := Metric.mem_uniformity_dist.2 ⟨ε/2,by positivity,fun _ _ h => h⟩
  have huc := hImage.uniformContinuousAt_of_continuousAt phaseReadout
    (fun _ _ => phaseReadout_continuous.continuousAt) hrel
  obtain ⟨η,hη,Hη⟩ := Metric.mem_uniformity_dist.1 huc
  obtain ⟨δ1,hδ1,H1⟩ := hconv R hR0 hR1 η hη
  obtain ⟨δ2,hδ2,H2⟩ := UnboundedReturnModel.criticalQ_physical_neutral_limit hd K (ε/2) hK (by positivity)
  refine ⟨min δ0 (min δ1 δ2),by positivity,?_⟩
  intro t ht0 ht1 hsmall k hkτ hkK
  have hsmall0 : (UnboundedReturnModel.sigma t)^2<δ0 := lt_of_lt_of_le hsmall (min_le_left _ _)
  have hsmall' : (UnboundedReturnModel.sigma t)^2<min δ1 δ2 := lt_of_lt_of_le hsmall (min_le_right _ _)
  have hsmall1 : (UnboundedReturnModel.sigma t)^2<δ1 := lt_of_lt_of_le hsmall' (min_le_left _ _)
  have hsmall2 : (UnboundedReturnModel.sigma t)^2<δ2 := lt_of_lt_of_le hsmall' (min_le_right _ _)
  let y := UnboundedReturnModel.criticalOrbit d t k
  let z := (y:ℂ)
  have hyR : y≤R := H0 t ht0 ht1 hsmall0 k hkτ hkK
  obtain ⟨hy0,hy1⟩ := UnboundedReturnModel.criticalOrbit_range hdp ht0 ht1 k
  have hy1' : y<1 := lt_of_le_of_lt hy1 ht1
  have hzR : ‖z‖≤R := by unfold z; rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hy0]; exact hyR
  have hzA : z∈A := by simpa [A,Metric.mem_closedBall,dist_zero_right] using hzR
  have hnear : dist (Φ z) (Φt t z)<η := by
    rw [dist_comm,dist_eq_norm]
    exact H1 t ht0 ht1 hsmall1 z hzR
  have hrel' := Hη hnear (show Φ z∈Φ '' A from ⟨z,hzA,rfl⟩)
  have hfirst : ‖phaseReadout (Φt t z)-phaseReadout (Φ z)‖<ε/2 := by
    change dist (phaseReadout (Φ z)) (phaseReadout (Φt t z))<ε/2 at hrel'
    rw [dist_comm,dist_eq_norm] at hrel'
    exact hrel'
  have hQ := H2 t ht0 ht1 hsmall2 k hkK
  have hphase := Hphase z (hAsub hzA)
  have hQreal : diskReadout z=(UnboundedReturnModel.criticalQ d t k:ℂ) :=
    diskReadout_ofReal_eq hy0 hy1'
  rw [hQreal] at hphase
  let e := Real.exp (-(k:ℝ)*(1-deriv (UnboundedReturnModel.returnMap d t) 0))
  change |UnboundedReturnModel.criticalQ d t k-e|<ε/2 at hQ
  have hsecond : ‖phaseReadout (Φ z)-(C:ℂ)*(e:ℂ)‖<ε/2 := by
    rw [hphase,← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hC]
    have hh := mul_le_mul_of_nonneg_right hC1 (abs_nonneg (UnboundedReturnModel.criticalQ d t k-e))
    exact lt_of_le_of_lt (by simpa using hh) hQ
  change ‖phaseReadout (Φt t z)-(C:ℂ)*(e:ℂ)‖<ε
  exact lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ (phaseReadout (Φ z)) _) (by linarith)

theorem diskReadout_excludes_slit {z : ℂ} (hz : z∈unitDisk) :
    ¬ ((diskReadout z).im=0 ∧ 1≤(diskReadout z).re) := by
  have hzN : ‖z‖<1 := by simpa [unitDisk,Metric.mem_ball,dist_zero_right] using hz
  have hp := one_add_ne hzN
  let w := (1-z)/(1+z)
  have hnorm : 0<Complex.normSq (1+z) := Complex.normSq_pos.2 hp
  have hw : 0<w.re := by
    have he : w.re=(1-‖z‖^2)/Complex.normSq (1+z) := by
      unfold w
      rw [Complex.div_re,← Complex.normSq_eq_norm_sq,Complex.normSq_apply z]
      simp only [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im]
      field_simp [hnorm.ne']
      ring
    rw [he]
    exact div_pos (by nlinarith [norm_nonneg z]) hnorm
  have hQ : diskReadout z=1-w^2 := by unfold diskReadout w; field_simp [hp]; ring
  rw [hQ]
  intro h
  have him := h.1
  have hre := h.2
  rw [pow_two,Complex.sub_im,Complex.one_im,Complex.mul_im] at him
  rw [pow_two,Complex.sub_re,Complex.one_re,Complex.mul_re] at hre
  have hprod : 2*w.re*w.im=0 := by linarith
  have hzero : w.im=0 := (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero (by norm_num) hw.ne')
  rw [hzero] at hre
  nlinarith [sq_pos_of_pos hw]

def inverseRay (r : ℝ) : ℂ := -(Real.log (1-r):ℂ)/κ

theorem inverseRay_readout {r : ℝ} (hr : r<1) : phaseReadout (inverseRay r)=(r:ℂ) := by
  have hκ := κ_ne
  have hlog : -κ*inverseRay r=(Real.log (1-r):ℂ) := by unfold inverseRay; field_simp [hκ]
  unfold phaseReadout
  rw [hlog,← Complex.ofReal_exp,Real.exp_log (sub_pos.2 hr),Complex.ofReal_sub,Complex.ofReal_one]
  ring

/-- Exact geometric normalization interface for the incoming inverse ray.
If the inverse source chart continues inside the disk along the entire
finite-height incoming ray, the normalization is forced to be C=1.
The existence of that inverse branch must still be supplied by the
source basin geometry, not by this algebraic result. -/
theorem source_phase_inverse_ray_normalization (Φ : ℂ→ℂ) (hΦ : AnalyticOnNhd ℂ Φ unitDisk)
    (hconj : ∀ z : ℂ, z∈unitDisk → deriv Φ z*diskField z=directedField (Φ z))
    (hΦ0 : deriv Φ 0≠0) (Ψ : ℝ→ℂ)
    (hinverse : ∀ r : ℝ, 0<r → r<1 → Ψ r∈unitDisk ∧ Φ (Ψ r)=inverseRay r) :
    ∀ z : ℂ, z∈unitDisk → phaseReadout (Φ z)=diskReadout z := by
  obtain ⟨C,hC,hC1,H⟩ := source_phase_constant_real_unit hΦ hconj hΦ0
  have hCeq : C=1 := by
    by_contra hcne
    have hc : C<1 := lt_of_le_of_ne hC1 hcne
    let r := (C+1)/2
    have hr0 : 0<r := by unfold r; positivity
    have hr1 : r<1 := by unfold r; linarith
    have hCr : C<r := by unfold r; linarith
    obtain ⟨hz,hEq⟩ := hinverse r hr0 hr1
    have he := H (Ψ r) hz
    rw [hEq,inverseRay_readout hr1] at he
    have hCne : (C:ℂ)≠0 := Complex.ofReal_ne_zero.2 hC.ne'
    have hval : diskReadout (Ψ r)=(r/C:ℝ) := by
      rw [Complex.ofReal_div]
      apply (eq_div_iff hCne).2
      rw [mul_comm,← he]
    apply diskReadout_excludes_slit hz
    rw [hval,Complex.ofReal_im,Complex.ofReal_re]
    exact ⟨rfl,(one_le_div hC).2 hCr.le⟩
  intro z hz
  simpa [hCeq] using H z hz

end GeneralMultibrot.UnboundedPhaseChart

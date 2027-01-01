/-
Adaptation of the periodic-ray landing strategy in Kaarel Kurik,
mandelbrot-mlc, MLC/RayLC.lean §§1–3, pinned commit
1927e00ddc59c199d6968d699b3ab8f20c5e8296 (Apache-2.0).
The small-step estimate here instead uses a square root of an omitted-point
difference and Cauchy's estimate, so it does not require Koebe.
-/
module

public import GeneralMultibrot.RayPullbackLanding
public import GeneralMultibrot.ActualParameterBoettcher
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RealDeriv

noncomputable section

@[expose] public section

open Set Filter Topology Metric Complex Function Polynomial
open GeneralMultibrot.DynamicalRays
open GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ExteriorCovering

namespace GeneralMultibrot.RationalRayLanding
set_option maxHeartbeats 250000

/-! # A Cauchy estimate using an omitted point

A bounded analytic map on a fixed disk which omits a point very close to
its value at the center has small derivative there. Taking a square root
of the omitted-point difference gives the qualitative estimate needed for
periodic ray landing. No univalence/distortion theorem is assumed.
-/

/-- Qualitative omitted-point derivative estimate with explicit square-root
dependence. The analytic square root is constructed on the actual disk. -/
theorem norm_deriv_le_sqrt_omitted {f : ℂ → ℂ} {v a : ℂ} {r M : ℝ}
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball v r))
    (hbound : ∀ w ∈ ball v r, ‖f w - a‖ ≤ M)
    (homit : ∀ w ∈ ball v r, f w ≠ a) :
    ‖deriv f v‖ ≤ (4 * Real.sqrt M / r) * Real.sqrt ‖f v - a‖ := by
  have hv : v ∈ ball v r := mem_ball_self hr
  let : ContractibleSpace (ball v r) := (convex_ball v r).contractibleSpace ⟨v, hv⟩
  have hsc : IsSimplyConnected (ball v r) := inferInstanceAs (SimplyConnectedSpace (ball v r))
  have hnot : (0 : ℂ) ∉ (fun w => f w - a) '' ball v r := by
    rintro ⟨w,hw,he⟩
    exact homit w hw (sub_eq_zero.mp he)
  obtain ⟨g,hgc,hgp⟩ := Complex.exists_continuousOn_pow_eq hsc isOpen_ball
    (hf.continuousOn.sub continuousOn_const) hnot (show (2:ℕ) ≠ 0 by norm_num)
  change ∀ w, g w ^ 2 = f w - a at hgp
  have hg0 : ∀ w ∈ ball v r, g w ≠ 0 := by
    intro w hw h
    apply homit w hw
    apply sub_eq_zero.mp
    rw [← hgp w,h,zero_pow (by norm_num : (2:ℕ)≠0)]
  have hgd : DifferentiableOn ℂ g (ball v r) := by
    intro w hw
    have hF := ((hf.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt).sub_const a
    have hroot := HasDerivAt.of_comp_left (hgc.continuousAt (isOpen_ball.mem_nhds hw))
      (hasDerivAt_pow 2 (g w)) hF (by simpa using mul_ne_zero (by norm_num : (2:ℂ)≠0) (hg0 w hw))
      (Eventually.of_forall hgp)
    exact hroot.differentiableAt.differentiableWithinAt
  have hnorm (w : ℂ) : ‖g w‖ = Real.sqrt ‖f w - a‖ := by
    have hh := congrArg norm (hgp w)
    rw [norm_pow] at hh
    rw [← hh, Real.sqrt_sq (norm_nonneg _)]
  have hr2 : 0 < r / 2 := by positivity
  have hrlt : r/2 < r := by linarith
  have hCauchy : DiffContOnCl ℂ g (ball v (r/2)) :=
    hgd.diffContOnCl_ball (closedBall_subset_ball hrlt)
  have hderiv : ‖deriv g v‖ ≤ Real.sqrt M / (r/2) :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr2 hCauchy fun w hw =>
      (hnorm w).trans_le (Real.sqrt_le_sqrt (hbound w (sphere_subset_ball hrlt hw)))
  have hF := ((hf.differentiableAt (isOpen_ball.mem_nhds hv)).hasDerivAt).sub_const a
  have hF' := hF.congr_of_eventuallyEq (Eventually.of_forall hgp : (fun w => g w ^ 2) =ᶠ[𝓝 v] (fun w => f w-a))
  have hEq : deriv f v = 2 * g v * deriv g v := by
    simpa using hF'.unique ((hgd.differentiableAt (isOpen_ball.mem_nhds hv)).hasDerivAt.pow 2)
  rw [hEq,norm_mul,norm_mul,Complex.norm_ofNat,hnorm v]
  calc
    2 * Real.sqrt ‖f v-a‖ * ‖deriv g v‖ ≤
        2 * Real.sqrt ‖f v-a‖ * (Real.sqrt M / (r/2)) :=
      mul_le_mul_of_nonneg_left hderiv (by positivity)
    _ = 4 * Real.sqrt M / r * Real.sqrt ‖f v-a‖ := by
      field_simp
      ring


section Chart

variable {d : ℕ} (hd : 2 ≤ d) {φ χ : ℂ × ℂ → ℂ} (C : GlobalChart d φ χ)
    {c : ℂ} (hc : c ∈ multibrotSet d)

include hd C hc

/-- The inverse of the actual dynamical chart is holomorphic on the
entire exterior when the critical orbit is bounded. -/
theorem inverse_differentiableOn :
    DifferentiableOn ℂ (fun w => χ (c,w)) {w : ℂ | 1 < ‖w‖} := by
  let U := greenSuperlevel d c 0
  have hU : IsOpen U := greenSet_isOpen hd c isOpen_Ioi
  have hmap : ∀ z ∈ U, (c,z) ∈ dynamicalDomain d := by
    intro z hz
    change greenPotential d c 0 < greenPotential d c z
    rw [greenPotential_zero_of_mem hd hc]
    exact hz
  have hφ : DifferentiableOn ℂ (fun z => φ (c,z)) U :=
    C.holo hU (differentiableOn_const c) differentiableOn_id hmap
  have hφinj : InjOn (fun z => φ (c,z)) U := by
    intro z hz z' hz' he
    have h := C.chi_phi (c,z) (hmap z hz)
    have h' := C.chi_phi (c,z') (hmap z' hz')
    change χ (c,φ (c,z)) = z at h
    change χ (c,φ (c,z')) = z' at h'
    change φ (c,z) = φ (c,z') at he
    rw [he] at h
    exact h.symm.trans h'
  let V : Set ℂ := {w | 1 < ‖w‖}
  have hV : IsOpen V := isOpen_lt continuous_const continuous_norm
  have hround : ∀ w ∈ V, (c,w) ∈ dynamicalRound d := by
    intro w hw
    change Real.exp (greenPotential d c 0) < ‖w‖
    rw [greenPotential_zero_of_mem hd hc,Real.exp_zero]
    exact hw
  have hχcont : ContinuousOn (fun w => χ (c,w)) V :=
    C.chi_cont.comp (continuous_const.prodMk continuous_id).continuousOn hround
  intro w hw
  have hz := C.chi_maps (c,w) (hround w hw)
  have hzU : χ (c,w) ∈ U := by
    change greenPotential d c 0 < greenPotential d c (χ (c,w)) at hz
    rw [greenPotential_zero_of_mem hd hc] at hz
    exact hz
  have hφder := (hφ.differentiableAt (hU.mem_nhds hzU)).hasDerivAt
  have hne := ProperExterior.deriv_ne_zero_of_injOn hU hφ hφinj hzU
  have hinv : ∀ᶠ q in 𝓝 w, φ (c,χ (c,q)) = q :=
    (show ∀ᶠ q in 𝓝 w, q ∈ V from hV.mem_nhds hw).mono fun q hq => C.phi_chi (c,q) (hround q hq)
  exact (HasDerivAt.of_local_left_inverse (hχcont.continuousAt (hV.mem_nhds hw))
    hφder hne hinv).differentiableAt.differentiableWithinAt

/-- Logarithmic ray parameter, permitting analytic differentiation on
a strip of fixed width all the way to arbitrarily low potential. -/
noncomputable def logRay (χ : ℂ × ℂ → ℂ) (c u v : ℂ) :=
  χ (c, Complex.exp (Complex.exp v) * u)

def logStrip : Set ℂ := {v | |v.im| < Real.pi/2}

omit hd C hc in
theorem isOpen_logStrip : IsOpen logStrip :=
  isOpen_lt Complex.continuous_im.abs continuous_const

omit hd C hc in
theorem exp_exp_norm_gt_one {v : ℂ} (hv : v ∈ logStrip) :
    1 < ‖Complex.exp (Complex.exp v)‖ := by
  change |v.im| < Real.pi/2 at hv
  rw [Complex.norm_exp, Real.one_lt_exp_iff, Complex.exp_re]
  have hcos : 0 < Real.cos v.im := Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp hv).1,(abs_lt.mp hv).2⟩
  exact mul_pos (Real.exp_pos _) hcos

omit C in
theorem logRay_target {u : ℂ} (hu : ‖u‖=1) {v : ℂ} (hv : v ∈ logStrip) :
    (c,Complex.exp (Complex.exp v) * u) ∈ dynamicalRound d := by
  change Real.exp (greenPotential d c 0) < ‖Complex.exp (Complex.exp v) * u‖
  rw [greenPotential_zero_of_mem hd hc,Real.exp_zero,norm_mul,hu,mul_one]
  exact exp_exp_norm_gt_one hv

theorem logRay_differentiableOn {u : ℂ} (hu : ‖u‖=1) :
    DifferentiableOn ℂ (logRay χ c u) logStrip := by
  have hinner : Differentiable ℂ (fun v : ℂ => Complex.exp (Complex.exp v) * u) := by fun_prop
  exact (inverse_differentiableOn hd C hc).comp hinner.differentiableOn (fun v hv => by
    change 1 < ‖Complex.exp (Complex.exp v) * u‖
    rw [norm_mul,hu,mul_one]; exact exp_exp_norm_gt_one hv)

theorem logRay_green {u : ℂ} (hu : ‖u‖=1) {v : ℂ} (hv : v ∈ logStrip) :
    greenPotential d c (logRay χ c u v) = (Complex.exp v).re := by
  have htarget := logRay_target hd hc hu hv
  have hz := C.chi_maps _ htarget
  have hnorm := C.phi_norm _ hz
  have hphi := C.phi_chi _ htarget
  change ‖φ (c,logRay χ c u v)‖ = Real.exp (greenPotential d c (logRay χ c u v)) at hnorm
  change φ (c,logRay χ c u v) = Complex.exp (Complex.exp v) * u at hphi
  rw [hphi,norm_mul,hu,mul_one,Complex.norm_exp,Real.exp_eq_exp] at hnorm
  exact hnorm.symm

omit hd C hc in
theorem logRay_real (u : ℂ) (s : ℝ) :
    logRay χ c u (s:ℂ) = rayPt χ c u (Real.exp s) := by
  unfold logRay rayPt
  rw [← Complex.ofReal_exp, ← Complex.ofReal_exp]

omit hd C hc in
theorem ball_real_subset_logStrip (s : ℝ) :
    ball (s:ℂ) (Real.pi/4) ⊆ logStrip := by
  intro v hv
  change |v.im| < Real.pi/2
  have h₁ := Complex.abs_im_le_norm (v - (s:ℂ))
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at h₁
  rw [mem_ball_iff_norm] at hv
  linarith [Real.pi_pos]

theorem logRay_real_continuous {u : ℂ} (hu : ‖u‖=1) :
    Continuous (fun s : ℝ => logRay χ c u s) :=
  (logRay_differentiableOn hd C hc hu).continuousOn.comp_continuous
    Complex.continuous_ofReal (fun s => ball_real_subset_logStrip s (mem_ball_self (by positivity : 0 < Real.pi/4)))


omit C hc in
/-- Independently of local connectivity, all sufficiently low potential
points lie uniformly close to the actual filled Julia set. -/
theorem near_filledJulia {ε : ℝ} (hε : 0 < ε) :
    ∃ τ > 0, ∀ z, greenPotential d c z < τ →
      infDist z (filledJuliaSet d c) < ε := by
  let K := filledJuliaSet d c
  let D : Set ℂ := greenSet d c (Icc 0 1) ∩ {z | ε ≤ infDist z K}
  have hp : Continuous (fun z : ℂ => (c,z)) := continuous_const.prodMk continuous_id
  have hG : Continuous (fun z : ℂ => greenPotential d c z) := by
    have h := (continuous_greenPotential d hd).comp hp
    exact h
  have hBase : IsCompact (greenSet d c (Icc 0 1)) :=
    isCompact_greenSet hd c (I := Icc 0 1) isCompact_Icc
  have hClosed : IsClosed {z : ℂ | ε ≤ infDist z K} :=
    isClosed_le continuous_const (continuous_infDist_pt K)
  have hD : IsCompact D := hBase.inter_right hClosed
  rcases D.eq_empty_or_nonempty with he | hn
  · refine ⟨1,one_pos,fun z hz => ?_⟩
    by_contra! h
    have hm : z ∈ D := ⟨⟨greenPotential_nonneg d hd c z,hz.le⟩,h⟩
    exact Set.notMem_empty z (he ▸ hm)
  · obtain ⟨z₀,hz₀,hmin⟩ := hD.exists_isMinOn hn hG.continuousOn
    have hpos : 0 < greenPotential d c z₀ := by
      have hge := greenPotential_nonneg d hd c z₀
      by_contra! hn
      have h0 := le_antisymm hn hge
      have hzK : z₀ ∈ K := (mem_filledJuliaSet_iff_green hd).mpr h0
      have hε' : ε ≤ infDist z₀ K := hz₀.2
      rw [infDist_zero_of_mem hzK] at hε'
      linarith
    refine ⟨min 1 (greenPotential d c z₀),lt_min one_pos hpos,fun z hz => ?_⟩
    by_contra! h
    have hm : z ∈ D := ⟨⟨greenPotential_nonneg d hd c z,
      (hz.trans_le (min_le_left _ _)).le⟩,h⟩
    exact (not_le_of_gt (hz.trans_le (min_le_right _ _))) (hmin hm)

/-- Fixed-radius disks in the log-ray strip at sufficiently negative real
centers map into the bounded low-potential region and omit the filled set. -/
theorem logRay_ball_bound {u : ℂ} (hu : ‖u‖=1) {s : ℝ}
    (hs : s ≤ -(Real.pi/4)) {v : ℂ} (hv : v ∈ ball (s:ℂ) (Real.pi/4)) :
    ‖logRay χ c u v‖ ≤ Real.exp (1 + Real.log (1 + ‖c‖)) := by
  have hS := ball_real_subset_logStrip s hv
  have h := Complex.re_le_norm (v - (s:ℂ))
  rw [Complex.sub_re,Complex.ofReal_re] at h
  rw [mem_ball_iff_norm] at hv
  have hre : v.re ≤ 0 := by linarith
  have hG : greenPotential d c (logRay χ c u v) ≤ 1 := by
    rw [logRay_green hd C hc hu hS]
    calc
      _ ≤ ‖Complex.exp v‖ := Complex.re_le_norm _
      _ ≤ 1 := by rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr hre
  exact mem_closedBall_zero_iff.mp
    (greenSet_subset_closedBall hd c (I := Iic 1) (t := 1) (fun _ hx => hx) hG)

/-- The derivative in real logarithmic coordinate tends to zero.
The omission is the actual filled Julia set, and no univalence
distortion result or local connectivity is used. -/
theorem logRay_deriv_small {u : ℂ} (hu : ‖u‖=1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℝ in atBot, ‖deriv (logRay χ c u) (s:ℂ)‖ < ε := by
  set B := Real.exp (1 + Real.log (1 + ‖c‖))
  set r := Real.pi/4
  set A := 4 * Real.sqrt (2*B) / r
  have hB : 0 < B := Real.exp_pos _
  have hr : 0 < r := by dsimp [r]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let η := (ε/(A+1))^2
  have hAp : 0 < A+1 := by positivity
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨τ,hτ,hnear⟩ := near_filledJulia hd (c:=c) hη
  have hK : (filledJuliaSet d c).Nonempty :=
    ⟨0,(mem_filledJuliaSet_iff_green hd).mpr (greenPotential_zero_of_mem hd hc)⟩
  filter_upwards [eventually_le_atBot (-r),eventually_lt_atBot (Real.log τ)] with s hs hs'
  have hvs : (s:ℂ) ∈ logStrip := ball_real_subset_logStrip s (mem_ball_self hr)
  have hGs : greenPotential d c (logRay χ c u s) < τ := by
    rw [logRay_green hd C hc hu hvs,← Complex.ofReal_exp,Complex.ofReal_re]
    exact (Real.exp_lt_exp.mpr hs').trans_le (Real.exp_log hτ).le
  have hdist := hnear _ hGs
  obtain ⟨a,ha,hclose⟩ := (infDist_lt_iff hK).mp hdist
  have hclose' : ‖logRay χ c u (s:ℂ) - a‖ < η := by
    simpa [dist_eq_norm] using hclose
  have haB : ‖a‖ ≤ B := by
    have h0 := greenPotential_zero_of_mem_filled hd ha
    exact mem_closedBall_zero_iff.mp (greenSet_subset_closedBall hd c (I := Iic 1)
      (t := 1) (fun _ hz => hz) (by change greenPotential d c a ≤ 1; rw [h0]; norm_num))
  have hbound : ∀ v ∈ ball (s:ℂ) r, ‖logRay χ c u v - a‖ ≤ 2*B := by
    intro v hv
    have hp := logRay_ball_bound hd C hc hu hs hv
    exact (norm_sub_le _ _).trans (by linarith)
  have homit : ∀ v ∈ ball (s:ℂ) r, logRay χ c u v ≠ a := by
    intro v hv he
    have hS := ball_real_subset_logStrip s hv
    have hpos : 0 < (Complex.exp v).re := by
      have h := exp_exp_norm_gt_one hS
      rwa [Complex.norm_exp,Real.one_lt_exp_iff] at h
    have hg := logRay_green hd C hc hu hS
    rw [he,greenPotential_zero_of_mem_filled hd ha] at hg
    linarith
  have hest := norm_deriv_le_sqrt_omitted hr
    ((logRay_differentiableOn hd C hc hu).mono (ball_real_subset_logStrip s)) hbound homit
  have hsq : Real.sqrt η = ε/(A+1) := Real.sqrt_sq (div_nonneg hε.le hAp.le)
  have hroot : Real.sqrt ‖logRay χ c u (s:ℂ) - a‖ ≤ ε/(A+1) := by
    rw [← hsq]; exact Real.sqrt_le_sqrt hclose'.le
  calc
    ‖deriv (logRay χ c u) (s:ℂ)‖ ≤ A * Real.sqrt ‖logRay χ c u (s:ℂ)-a‖ := hest
    _ ≤ A * (ε/(A+1)) := mul_le_mul_of_nonneg_left hroot hA
    _ < ε := by rw [← mul_div_assoc,div_lt_iff₀ hAp]; nlinarith


/-- Uniformly bounded translations of the real logarithmic coordinate
have image differences tending to zero. -/
theorem logRay_small_step {u : ℂ} (hu : ‖u‖=1) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun s : ℝ => ‖logRay χ c u ((s+L:ℝ):ℂ) - logRay χ c u (s:ℂ)‖)
      atBot (𝓝 0) := by
  let p := fun s : ℝ => logRay χ c u (s:ℂ)
  have hpDer (s : ℝ) : HasDerivAt p (deriv (logRay χ c u) (s:ℂ)) s := by
    have hs : (s:ℂ) ∈ logStrip :=
      ball_real_subset_logStrip s (mem_ball_self (by positivity : 0 < Real.pi/4))
    exact ((logRay_differentiableOn hd C hc hu).differentiableAt
      (isOpen_logStrip.mem_nhds hs)).hasDerivAt.comp_ofReal
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨S,hS⟩ := eventually_atBot.mp
    (logRay_deriv_small hd C hc hu (ε := ε/(2*L)) (by positivity))
  filter_upwards [eventually_le_atBot (S-L)] with s hs
  have hstep := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (s := Iic S) (f := p)
    (fun q _ => (hpDer q).differentiableAt)
    (fun q hq => by rw [(hpDer q).deriv]; exact (hS q hq).le)
    (convex_Iic S) (show s ∈ Iic S by change s ≤ S; linarith)
    (show s+L ∈ Iic S by change s+L ≤ S; linarith)
  rw [add_sub_cancel_left,Real.norm_of_nonneg hL.le] at hstep
  have he : ε/(2*L)*L = ε/2 := by field_simp
  rw [he] at hstep
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  exact hstep.trans_lt (by linarith)

/-- Real logarithmic parameter expresses the periodic dynamical return
as an exact translation, not an approximation. -/
theorem logRay_periodic_shift {u : ℂ} (hu : ‖u‖=1) {m : ℕ}
    (hper : u^(d^m)=u) (s : ℝ) :
    (criticalIter d c)^[m] (logRay χ c u s) =
      logRay χ c u ((s+Real.log ((d:ℝ)^m):ℝ):ℂ) := by
  rw [logRay_real,logRay_real,map_iterate_ray hd C hc hu (Real.exp_pos _) m,hper,
    Real.exp_add,Real.exp_log (pow_pos (by exact_mod_cast (show 0<d by omega)) _),mul_comm]

end Chart

/-- The degree of the genuine iterated polynomial, used to show that
periodic points of a positive iterate form a finite set. -/
theorem natDegree_iteratedPolynomial (d : ℕ) (c : ℂ) (m : ℕ) :
    (iteratedPolynomial d c m).natDegree = d^m := by
  induction m with
  | zero => simp [iteratedPolynomial]
  | succ m ih =>
    rw [iteratedPolynomial,Polynomial.natDegree_comp,Polynomial.natDegree_X_pow_add_C,ih,pow_succ']

theorem finite_fixed_iterate {d : ℕ} (hd : 2 ≤ d) (c : ℂ) {m : ℕ} (hm : 0 < m) :
    {z : ℂ | (criticalIter d c)^[m] z = z}.Finite := by
  let p := iteratedPolynomial d c m - X
  have hp : p ≠ 0 := by
    intro h
    have he : iteratedPolynomial d c m = X := sub_eq_zero.mp h
    have hn := congrArg Polynomial.natDegree he
    rw [natDegree_iteratedPolynomial,Polynomial.natDegree_X] at hn
    have : 1 < d^m := one_lt_pow₀ (by omega : 1 < d) hm.ne'
    omega
  have he : {z : ℂ | (criticalIter d c)^[m] z = z} = p.rootSet ℂ := by
    ext z
    rw [Polynomial.mem_rootSet_of_ne hp]
    change (criticalIter d c)^[m] z = z ↔ aeval z (iteratedPolynomial d c m - X) = 0
    rw [Polynomial.coe_aeval_eq_eval,Polynomial.eval_sub,Polynomial.eval_X,iteratedPolynomial_eval]
    exact sub_eq_zero.symm
  rw [he]
  exact Polynomial.rootSet_finite p ℂ

/-- A continuous real tail tending to a finite set must tend to a
single member. The tail cannot cross between disjoint neighborhoods. -/
theorem tendsto_of_finite {p : ℝ → ℂ} (hp : Continuous p) {Z : Set ℂ}
    (hZ : Z.Finite) (h : ∀ ε > 0, ∀ᶠ s in atBot, ∃ z ∈ Z, ‖p s - z‖ < ε) :
    ∃ z ∈ Z, Tendsto p atBot (𝓝 z) := by
  obtain ⟨ε, hε, hsep⟩ : ∃ ε > 0, ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → 2 * ε < ‖z - z'‖ := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → 2 * ε < ‖z - z'‖ := by
      refine (Filter.eventually_all_finite hZ).2 fun z _ => (Filter.eventually_all_finite hZ).2 fun z' _ => ?_
      by_cases hne : z = z'
      · exact Eventually.of_forall fun _ h => absurd hne h
      · have h2 : 0 < ‖z - z'‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
        filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (half_pos h2))] with ε h3 _; linarith
    obtain ⟨ε, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨ε, h3, h2⟩
  obtain ⟨S, hS⟩ := eventually_atBot.1 (h ε hε)
  obtain ⟨z, hz, h1⟩ := hS S le_rfl
  have hall : ∀ s ≤ S, ‖p s - z‖ < ε := by
    have h2 : p '' Iic S ⊆ ball z ε := by
      refine (isPreconnected_Iic.image _ hp.continuousOn).subset_left_of_subset_union (v := ⋃ z' ∈ Z \ {z}, ball z' ε) isOpen_ball (isOpen_biUnion fun _ _ => isOpen_ball) ?_ ?_ ⟨p S, ⟨S, self_mem_Iic, rfl⟩, mem_ball_iff_norm.2 h1⟩
      · refine disjoint_iUnion₂_right.2 fun z' hz' => ball_disjoint_ball ?_
        rw [dist_eq_norm]; linarith [hsep z hz z' hz'.1 (fun h => hz'.2 h.symm)]
      · rintro _ ⟨s, hs, rfl⟩
        obtain ⟨z', h3, h4⟩ := hS s hs
        by_cases h5 : z' = z
        · exact Or.inl (by rw [← h5]; exact mem_ball_iff_norm.2 h4)
        · exact Or.inr (mem_iUnion₂.2 ⟨z', ⟨h3, h5⟩, mem_ball_iff_norm.2 h4⟩)
    exact fun s hs => mem_ball_iff_norm.1 (h2 ⟨s, hs, rfl⟩)
  refine ⟨z, hz, Metric.tendsto_nhds.2 fun δ hδ => ?_⟩
  filter_upwards [h (min δ ε) (lt_min hδ hε), eventually_le_atBot S] with s h2 h3
  obtain ⟨z', h4, h5⟩ := h2
  have h6 : z = z' := by
    by_contra hne
    have h7 := hsep z hz z' h4 hne
    have h8 := norm_sub_le (p s - z') (p s - z)
    rw [sub_sub_sub_cancel_left] at h8
    linarith [hall s h3, h5.trans_le (min_le_right _ _)]
  rw [dist_eq_norm, h6]; exact h5.trans_le (min_le_left _ _)

section Landing
variable {d : ℕ} (hd : 2 ≤ d) {φ χ : ℂ × ℂ → ℂ} (C : GlobalChart d φ χ)
    {c : ℂ} (hc : c ∈ multibrotSet d)

include hd C hc

/-- Every periodic unit phase external ray lands at an actual fixed point
of its iterate, on the Julia boundary, for every degree d≥2 and every
connectedness parameter. No MLC or ray-landing assumption is made. -/
theorem periodic_ray_lands {u : ℂ} (hu : ‖u‖=1) {m : ℕ} (hm : 0<m)
    (hper : u^(d^m)=u) :
    ∃ x, (criticalIter d c)^[m] x = x ∧ x ∈ frontier (filledJuliaSet d c) ∧
      Tendsto (rayPt χ c u) (𝓝[>] 0) (𝓝 x) := by
  let Z := {z : ℂ | (criticalIter d c)^[m] z = z}
  have hZ : Z.Finite := finite_fixed_iterate hd c hm
  let L := Real.log ((d:ℝ)^m)
  have hL : 0 < L := Real.log_pos (one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hm.ne')
  have hf : Continuous (criticalIter d c) := by unfold criticalIter; fun_prop
  have hdisp : Continuous (fun z : ℂ => ‖(criticalIter d c)^[m] z-z‖) :=
    ((hf.iterate m).sub continuous_id).norm
  have hnear : ∀ ε>0, ∀ᶠ s : ℝ in atBot,
      ∃ z ∈ Z, ‖logRay χ c u (s:ℂ)-z‖ < ε := by
    intro ε hε
    let D := greenSet d c (Icc 0 1) ∩ {z : ℂ | ∀ y ∈ Z, ε ≤ ‖z-y‖}
    have hclosed : IsClosed {z : ℂ | ∀ y ∈ Z, ε ≤ ‖z-y‖} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)
    have hBase : IsCompact (greenSet d c (Icc 0 1)) :=
      isCompact_greenSet hd c (I := Icc 0 1) isCompact_Icc
    have hD : IsCompact D := hBase.inter_right hclosed
    obtain ⟨δ,hδ,hmin⟩ : ∃ δ>0, ∀ z ∈ D, δ ≤ ‖(criticalIter d c)^[m] z-z‖ := by
      rcases D.eq_empty_or_nonempty with he | hn
      · exact ⟨1,one_pos,fun z hz => (Set.notMem_empty z (he ▸ hz)).elim⟩
      · obtain ⟨z₀,hz₀,hmin⟩ := hD.exists_isMinOn hn hdisp.continuousOn
        refine ⟨_,norm_pos_iff.mpr ?_,hmin⟩
        intro he
        have hp : z₀ ∈ Z := sub_eq_zero.mp he
        have hh := hz₀.2 z₀ hp
        rw [sub_self,norm_zero] at hh
        linarith
    have hlim := logRay_small_step hd C hc hu hL
    filter_upwards [(Metric.tendsto_nhds.mp hlim) δ hδ,eventually_le_atBot (0:ℝ)] with s hs hs0
    by_contra! hn
    have hG : greenPotential d c (logRay χ c u (s:ℂ)) = Real.exp s := by
      rw [logRay_real,ray_green hd C hc hu (Real.exp_pos _)]
    have hz : logRay χ c u (s:ℂ) ∈ D :=
      ⟨⟨greenPotential_nonneg d hd c _,by change greenPotential d c _ ≤ 1; rw [hG]; exact Real.exp_le_one_iff.2 hs0⟩, hn⟩
    have hh := hmin _ hz
    rw [logRay_periodic_shift hd C hc hu hper] at hh
    have hh' : ‖logRay χ c u ((s+L:ℝ):ℂ)-logRay χ c u (s:ℂ)‖ < δ := by
      simpa [Real.dist_eq,abs_of_nonneg (norm_nonneg _)] using hs
    exact (not_le_of_gt hh') hh
  obtain ⟨x,hx,hlim⟩ := tendsto_of_finite (logRay_real_continuous hd C hc hu) hZ hnear
  have hland : Tendsto (rayPt χ c u) (𝓝[>] 0) (𝓝 x) := by
    apply (hlim.comp Real.tendsto_log_nhdsGT_zero).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    change logRay χ c u (Real.log t : ℝ) = rayPt χ c u t
    rw [logRay_real,Real.exp_log ht]
  exact ⟨x,hx,landing_mem_boundary hd C hc hu hland,hland⟩

end Landing

/-- Every root of unity phase is eventually periodic under any
positive-degree power iteration. The proof uses the finite set of
residues modulo its denominator and does not impose coprimality. -/
theorem root_of_unity_eventually_periodic (d : ℕ) {u : ℂ} {q : ℕ}
    (hq : 0 < q) (hu : u^q=1) :
    ∃ n m : ℕ, 0 < m ∧ (u^(d^n))^(d^m) = u^(d^n) := by
  let f : ℕ → Fin q := fun n => ⟨d^n % q,Nat.mod_lt _ hq⟩
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hr : d^i % q = d^j % q := congrArg Fin.val he
  have hmod (k : ℕ) : u^k = u^(k%q) := by
    calc
      u^k = u^(k%q+q*(k/q)) := congrArg (fun m : ℕ => u^m) (Nat.mod_add_div k q).symm
      _ = u^(k%q) := by rw [pow_add,pow_mul,hu,one_pow,mul_one]
  have heq : u^(d^i) = u^(d^j) := by rw [hmod (d^i),hmod (d^j),hr]
  obtain ⟨i,j,hlt,heq⟩ : ∃ i j : ℕ, i<j ∧ u^(d^i)=u^(d^j) := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i,j,h,heq⟩
    · exact ⟨j,i,h,heq.symm⟩
  refine ⟨i,j-i,by omega,?_⟩
  rw [← pow_mul,← pow_add,Nat.add_sub_of_le hlt.le]
  exact heq.symm

/-- Every root of unity external dynamical phase lands at a
preperiodic Julia point. This covers all rational angles, including
arbitrary preperiod and denominator factors in common with d. -/
theorem root_of_unity_ray_lands {d : ℕ} (hd : 2≤d)
    {φ χ : ℂ × ℂ → ℂ} (C : GlobalChart d φ χ) {c : ℂ} (hc : c ∈ multibrotSet d)
    {u : ℂ} {q : ℕ} (hq : 0<q) (hu : u^q=1) :
    ∃ x, x ∈ frontier (filledJuliaSet d c) ∧ Tendsto (rayPt χ c u) (𝓝[>] 0) (𝓝 x) ∧
      ∃ n m : ℕ, 0<m ∧ (criticalIter d c)^[m] ((criticalIter d c)^[n] x) =
        (criticalIter d c)^[n] x := by
  have hnorm : ‖u‖=1 := by
    have h := congrArg norm hu
    rw [norm_pow,norm_one] at h
    apply (pow_left_inj₀ (norm_nonneg _) (zero_le_one : (0:ℝ)≤1) hq.ne').mp
    simpa using h
  obtain ⟨n,m,hm,hper⟩ := root_of_unity_eventually_periodic d hq hu
  have hnorm' : ‖u^(d^n)‖=1 := by simp [norm_pow,hnorm]
  obtain ⟨y,hy,hyJ,hland⟩ := periodic_ray_lands hd C hc hnorm' hm hper
  obtain ⟨x,hx,hxJ,hxland⟩ :=
    RayPullbackLanding.ray_landing_pullback_iterate hd C hc hnorm n hland
  refine ⟨x,hxJ,hxland,n,m,hm,?_⟩
  rw [hx,hy]

/-- The actual rational angle a/q in the complex unit circle. -/
noncomputable def rationalPhase (a : ℤ) (q : ℕ) : ℂ :=
  Complex.exp ((a:ℂ)*(2*(Real.pi:ℂ)*Complex.I)/(q:ℂ))

theorem rationalPhase_pow {a : ℤ} {q : ℕ} (hq : 0<q) :
    rationalPhase a q ^ q = 1 := by
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold rationalPhase
  rw [← Complex.exp_nat_mul]
  have he : (q:ℂ) * ((a:ℂ)*(2*(Real.pi:ℂ)*Complex.I)/(q:ℂ)) =
       (a:ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by field_simp
  rw [he,Complex.exp_int_mul_two_pi_mul_I]

/-- Unconditional actual degree-d rational external dynamical ray
landing, with an actual preperiodic point on the Julia boundary. -/
theorem actual_rational_ray_lands (d : ℕ) (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) (a : ℤ) {q : ℕ} (hq : 0<q) :
    ∃ x, x ∈ frontier (filledJuliaSet d c) ∧
      Tendsto (rayPt (fun p => ActualDynamicalBoettcher.globalChi d hd p.1 p.2)
        c (rationalPhase a q)) (𝓝[>] 0) (𝓝 x) ∧
      ∃ n m : ℕ, 0<m ∧ (criticalIter d c)^[m] ((criticalIter d c)^[n] x) =
        (criticalIter d c)^[n] x :=
  root_of_unity_ray_lands hd (ActualDynamicalBoettcher.globalChart d hd) hc hq
    (rationalPhase_pow hq)

end GeneralMultibrot.RationalRayLanding
